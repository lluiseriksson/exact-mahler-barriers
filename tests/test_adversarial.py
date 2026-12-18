"""Independent checks. Only this test layer uses numerical approximations."""
import hashlib
import json
from itertools import product
from math import gcd
from pathlib import Path
import re

import mpmath as mp
import pytest
import sympy as sp

from scripts import verify_zero_float as v

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / 'certificates'
EXAMPLES = {r['id']: r for r in json.loads((CERT/'examples.json').read_text())}
PATHS = json.loads((CERT/'paths.json').read_text())
X = sp.Symbol('x')


def poly(p):
    return sp.Poly.from_list(p[::-1], X, domain=sp.ZZ)


def test_manifest():
    manifest = json.loads((ROOT/'MANIFEST.json').read_text())
    assert sorted(p.name for p in CERT.iterdir()) == sorted(manifest)
    for name, row in manifest.items():
        data = (CERT/name).read_bytes()
        assert len(json.loads(data)) == row['rows']
        assert hashlib.sha256(data).hexdigest() == row['sha256']


def test_audit():
    assert v.audit(Path(v.__file__).read_text()) == (0, 0, 0)


@pytest.mark.parametrize('bad', ['x=1.0', 'x=1j', 'x=1/3', 'x=float(3)', 'x=2**-1',
                                  'x=complex(1)', 'x=eval(s)'])
def test_catch_inexact(bad):
    assert any(v.audit(bad))


@pytest.mark.parametrize('bad', [[1, 2, 1, 1], [1, 2, 3], [0, 1, 0], [1, 0, -1]])
def test_bad_reduction(bad):
    with pytest.raises(ValueError):
        v.reduce_trace(bad)


@pytest.mark.parametrize('n', [2, 3, 5, 9, 15, 20])
def test_transform(n):
    q = [(-1)**i*(2*i-3) for i in range(n+1)]
    p = v.lift(q)
    assert v.reduce_trace(p) == q
    assert sp.cancel(X**n*poly(q).as_expr().subs(X, X+1/X) - poly(p).as_expr()) == 0
    p[n-1] += 1
    with pytest.raises(ValueError):
        v.reduce_trace(p)


def test_singleton_impossible():
    for k in range(11):
        p = v.bridge(0, 8)
        p[k] += 1
        assert sum(a != b for a,b in zip(p,p[::-1])) == (0 if k == 5 else 2)


@pytest.mark.parametrize('p,counts', [([-2, 1], [0, 1, 0]), ([2, 1], [1, 0, 0]),
                                        ([1, 0, 1], [0, 0, 0]), ([0, 0, 1], [0, 1, 0]),
                                        ([1, -3, 1], [0, 1, 1])])
def test_sturm_convention(p, counts):
    assert v.report(p, ['-inf', -2, 2, 'inf'])['counts'] == counts


def test_bad_division():
    with pytest.raises(ValueError):
        v.quotient([1, 0, 1], [1, 1])
    with pytest.raises(ValueError):
        v.quotient([1], [2])


def test_sylvester_row_swap():
    assert v.det([[0,1],[1,1]]) == -1
    assert v.det([[0,0],[0,1]]) == 0
    assert v.resultant([-1,1], [-2,1]) == -1


@pytest.mark.parametrize('label', list(EXAMPLES))
def test_example(label):
    r = EXAMPLES[label]
    P = poly(r['P'])
    assert int(P.discriminant()) == r['discP']
    assert int(P.resultant(poly(r['P'][::-1]))) == r['res']
    if 'Q' in r:
        Q = poly(r['Q'])
        assert Q.discriminant() == r['discQ']
        assert Q.count_roots(-2, 2) == r['sturm']['counts'][1]
    check_cell(r)
    # Independent product over all roots of the original polynomial.
    with mp.workdps(98):
        M = mp.mpf(1)
        for f, m in P.sqf_list()[1]:
            roots = mp.polyroots([int(c) for c in f.all_coeffs()], maxsteps=1000, extraprec=220)
            M *= mp.fprod(max(1, abs(z)) for z in roots)**m
        close(r, M)


def close(r, measure):
    lo, hi, d = (r['M'][k] for k in ['lo', 'hi', 'den'])
    assert abs(measure - mp.mpf(lo)/d) < mp.mpf('1e-60')
    if hi > lo:
        assert lo < measure*d < hi


def check_cell(r):
    m = r['M']
    if m['den'] == 1:
        assert m['lo'] == m['hi'] == 1 and r['core'] == [1]
        return
    assert m['hi']-m['lo'] == 1 and m['den'] == 10**72
    f = poly(m['poly'])
    assert f.eval(sp.Rational(m['lo'], m['den'])) < 0
    assert f.eval(sp.Rational(m['hi'], m['den'])) > 0
    assert m['V'][0] == m['V'][1]+1 and m['V'][2] == m['V'][1]
    assert list(map(v.variations, m['signs'])) == m['V'][:2]


def test_wrong_cell_rejected():
    r = EXAMPLES['G0_8']
    with pytest.raises(AssertionError):
        check_cell(dict(r, M=dict(r['M'], lo=r['M']['lo']+1, hi=r['M']['hi']+1)))


@pytest.mark.parametrize('n', range(3, 26))
def test_all_paths_independent(n):
    rows = [r for r in PATHS if r['N'] == n]
    assert len(rows) == 2*(n//2)
    for r in rows:
        a, j = r['a'], r['j']
        Q = poly(r['Q'])
        assert Q.discriminant() == r['discQ']
        assert Q.count_roots(-2,2) == r['sturm']['counts'][1]
        assert Q.is_irreducible == r['salem'] if r['outside'] else r['core'] == [1]
        assert r['salem'] == (bool(r['outside']) and bool(poly(r['P']).is_irreducible))
        assert max(map(abs, r['P'])) == a*j
        assert r['P'][-2] == -a
        assert r['P'] == v.path(n, n-j, a)
        check_cell(r)
        # Diagonalize the real path matrix independently of the trace recurrence.
        with mp.workdps(95):
            T = mp.matrix(n-1)
            for i in range(n-2):
                T[i,i+1] = T[i+1,i] = 1
            T[j-1,j-1] = a
            ev = mp.eigsy(T, eigvals_only=True)
            assert ev[0] > -2 and ev[n-3] < 2
            y = ev[n-2]
            close(r, (y+mp.sqrt(y*y-4))/2 if y > 2+mp.mpf('1e-80') else mp.mpf(1))


@pytest.mark.parametrize('n,j,a,index', [(7,2,1,3),(7,3,1,5),(8,2,1,4),
                                         (11,4,1,6),(13,2,1,10),(6,2,2,4)])
def test_resonance(n,j,a,index):
    p = v.path(n,j,a)
    assert not v.admissible(n,j,a)
    assert not poly(p).rem(sp.Poly(sp.cyclotomic_poly(index,X),X)).as_expr()


def test_resonance_not_shape():
    assert v.admissible(5,2)
    assert v.admissible(5,1,2)
    assert not v.admissible(7,2)
    assert v.value(v.path(7,2,1),1) < 0


@pytest.mark.parametrize('n,j,a', [(3,1,1),(4,2,1),(5,1,1),(25,1,1)])
def test_red_paths(n,j,a):
    assert v.remove_cyclo(v.path(n,j,a))[1] == [1]


@pytest.mark.parametrize('n', [6, 7, 8])
def test_lehmer_edge(n):
    g = v.bridge(0,n)
    assert v.value(g,1) == 7-n
    assert (v.remove_cyclo(g)[1] == [1]) == (n <= 7)


def test_exact_lehmer():
    assert v.bridge(0,8) == [1,1,0,-1,-1,-1,-1,-1,0,1,1]
    assert EXAMPLES['G0_8']['M']['hi'] < EXAMPLES['A0']['M']['lo']


def test_endpoint_zeros():
    assert v.remove_cyclo(v.jumps(2,{1:1}))[0] == [1,1]
    assert v.remove_cyclo(v.bridge(0,7))[0] == [1,1,2,3,5]
    assert v.disc(v.path(4,2,1)) == 0


def test_bridge_reversal_stress():
    p = v.bridge(0, 8)
    q = p[:]
    q[2] += 1
    defect = v.sub(q,q[::-1])
    assert [i for i,x in enumerate(defect) if x] == [2,8]
    # A nonzero defect can have a reciprocal gcd. Here it contains Phi_1 Phi_3.
    assert v.resultant(q,q[::-1]) == 0
    factors, core = v.remove_cyclo(q)
    assert factors == [1,3]
    assert v.resultant(core,core[::-1]) != 0
    q[2] += 2
    assert v.resultant(q,q[::-1]) == 30233088


@pytest.mark.parametrize('t', [0,1,2,3,7,23,101])
def test_dual(t):
    d = v.odd_dual(t)
    h, f = poly(d['h']), poly(d['modulus'])
    assert (poly(d['energy'])-poly(d['K'])*sp.Poly(X,X)).rem(f).is_zero
    assert (h*sp.Poly(X,X)+sp.Poly(t*X-1,X)).rem(f).is_zero
    assert not (poly(d['energy'])-poly(d['K'])*sp.Poly(X,X)+1).rem(f).is_zero
    A = poly(v.cubic(t))
    assert A.resultant(poly(v.cubic(t)[::-1])) == -(2*t+1)**3


def test_intervening_coefficient():
    p = v.mul([-1,0,-2,0,-1,0,1], [1,1,1])
    p[3] += 1
    assert v.sub(v.scale(p,-1), v.mul([1,0,3], p[::-1]))[3] != 0


def test_compression():
    for tup in product([1,-1], repeat=3):
        for support in ((1,2,3),(2,4,6),(1,3,5),(2,5,7)):
            W = [0]*15
            W[7] = 1
            for i,t in zip(support,tup):
                W[7-i] = W[7+i] = t
            q, g = [1], [1]
            for k in range(1,9):
                q = v.mul(q,W)
                g = v.mul(g,[1]*7)
                actual = q[k*7] if k*7 < len(q) else 0
                assert actual <= g[k*3]
                if support in ((1,2,3),(2,4,6)) and tup in ((1,1,1),(-1,1,-1)):
                    assert actual == g[k*3]


def test_pair_polynomial_repeated_products():
    P = v.mul([-1,1],v.mul([-2,1],[-3,1]))
    assert v.pair_products(P) == v.mul([-2,1],v.mul([-3,1],[-6,1]))
    assert v.pair_products([1,0,-2,0,1]) == [1,2,-1,-4,-1,2,1]


def test_jump_order():
    assert EXAMPLES['J4_12']['M']['hi'] < EXAMPLES['J4_13']['M']['lo']
    assert EXAMPLES['J4_13']['M']['hi'] < EXAMPLES['J4_23']['M']['lo']


def test_density_periods():
    for j,L,hits in json.loads((CERT/'densities.json').read_text()):
        def ok(n,i):
            return gcd(i,n) == gcd((i-1)*(2*i+1),2*n-1) == gcd((i+1)*(2*i-1),2*n+1) == 1
        assert hits == sum(next((i for i in range(2,j+1) if ok(n,i)),None)==j for n in range(L))


def test_lean_coverage():
    src = (ROOT/'lean/Barriers.lean').read_text()
    audit = (ROOT/'lean/AuditAxioms.lean').read_text()
    assert re.findall(r'^theorem (\w+)',src,re.M) == re.findall(r'^#print axioms Barriers\.(\w+)',audit,re.M)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|partial|csimp|grind)\b',src+audit)


@pytest.mark.parametrize('t,n', [(0,n) for n in (6,7,8,9,10,12,16,24)] +
                         [(1,n) for n in (3,4,6,8)] + [(3,2)])
def test_two_term_transition(t,n):
    r = next(r for r in json.loads((CERT/'transitions.json').read_text())
             if r['id']==f'F{t}_{n}')
    P = poly(r['P'])
    c = 2*t+1
    assert P.as_expr().expand() == sp.expand((X-1)*(X**n+1)*(X**3-t*X**2-(t+1)*X-1))
    assert P.discriminant() == r['discP']
    assert v.sub(r['P'],r['base']) == [0,c,0,-c]
    assert r['M'] == EXAMPLES[f'A{t}']['M']
    check_cell(r)
    with mp.workdps(98):
        for s in (-c-1,-c,c,c+1):
            f = poly(v.perturbation(t,n,s))
            M = mp.mpf(1)
            for factor, m in f.sqf_list()[1]:
                roots = mp.polyroots([int(u) for u in factor.all_coeffs()], maxsteps=1000, extraprec=220)
                M *= mp.fprod(max(1,abs(z)) for z in roots)**m
            if s == c:
                close(r,M)
            else:
                assert M*r['M']['den'] > r['M']['hi']


@pytest.mark.parametrize('t', [0,1,2,3,7,11])
def test_transition_at_integral_boundary(t):
    for n in range(1,12):
        G = v.bridge(t,n)
        assert v.value(G,1) == 7-n*(2*t+1)
        assert (v.remove_cyclo(G)[1] == [1]) == (n*(2*t+1)<=7)


@pytest.mark.parametrize('p', [[-1,-3,1],[1,-3,1],[-1,-1,0,1],[1,1,-1,0,1],
                               [1,1,0,0,0,1], [-1,1,0,-2,1],[-1,0,-1,0,1]])
def test_energy_inequality(p):
    with mp.workdps(100):
        M = mp.fprod(max(1,abs(z)) for z in mp.polyroots(p[::-1], extraprec=100))
        S, r, d = sum(k*k for k in p)/M**2, 1/M**2, len(p)-1
        left = abs(v.resultant(p,p[::-1]))*(1+(S-1-r**2)/(1+r)**2)/M**(2*d)
        right = (1-r**2)**d * 4*r/(1+r)**2
        if d == 2 and p[0] == -1:
            assert abs(left-right) < mp.mpf('1e-80')
        else:
            assert left < right


def test_table_fidelity():
    groups = {k:json.loads((CERT/(k+'.json')).read_text()) for k in ('examples','paths')}
    src = (ROOT/'paper/main.tex').read_text()
    assert all(t in src for t in v.table_lines(groups))
    assert not any(token in src for token in ('~','--','–','—','/srv/'))
    assert set(re.findall(r'\\entry\{(\w+)\}',src)) == {
        a for block in re.findall(r'\\refs\{(.*?)\}',src) for a in block.split(',')}


@pytest.mark.parametrize('i', [1,2])
def test_schur_cohn_inverse(i):
    r = json.loads((CERT/'controls.json').read_text())[i-1]
    check_cell(r)
    p = poly(r['P'])
    assert p.discriminant() == r['discP']
    assert r['cyclotomics'] == [1, i+1]
    sc = r['schur']
    mat = sp.Matrix(sc['matrix'])
    assert mat == mat.T
    assert mat.charpoly().all_coeffs() == sc['characteristic'][::-1]
    q = poly(r['inverse'])
    assert q.discriminant() == r['discInverse']
    assert int(q.resultant(poly(r['inverse'][::-1]))) == r['resInverse']
    Y = sp.Symbol('y')
    xvec = sp.Matrix([X**j for j in range(q.degree())])
    kernel = (xvec.T * mat * xvec.subs(X,Y))[0]
    rev = poly(r['inverse'][::-1]).as_expr()
    qexpr = q.as_expr()
    assert sp.expand((1-X*Y)*kernel-rev*rev.subs(X,Y)+qexpr*qexpr.subs(X,Y)) == 0
    with mp.workdps(98):
        roots = mp.polyroots(r['P'][::-1],maxsteps=500,extraprec=220)
        close(r,mp.fprod(max(1,abs(z)) for z in roots))
        assert sum(abs(z)<1-mp.mpf('1e-60') for z in roots) == sc['outside'] == i
