"""Rebuild the exact atlas. Polynomials are lists, constant coefficient first."""
import ast
import hashlib
import json
from fractions import Fraction as Rat
from functools import lru_cache
from math import comb, gcd, lcm, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT.joinpath("certificates")
SCALE = 10**72


def check(ok, msg="certificate mismatch"):
    if not ok:
        raise ValueError(msg)


def audit(source):
    nodes = list(ast.walk(ast.parse(source)))
    return (sum(isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)) for n in nodes),
            sum(isinstance(n, ast.Div) for n in nodes),
            sum((isinstance(n, ast.Name) and n.id in {"eval", "exec", "Decimal", "mpmath", "numpy"})
                or (isinstance(n, ast.Call) and getattr(n.func, "id", "") in {"float", "complex"})
                or (isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow)
                    and isinstance(n.right, ast.UnaryOp) and isinstance(n.right.op, ast.USub))
                for n in nodes))


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def add(p, q):
    a = [0] * max(len(p), len(q))
    for f in (p, q):
        for i, v in enumerate(f):
            a[i] += v
    return trim(a)


def scale(p, c):
    return trim([c*v for v in p])


def sub(p, q):
    return add(p, scale(q, -1))


def mul(p, q):
    a = [0]*(len(p)+len(q))
    for i, u in enumerate(p):
        for j, v in enumerate(q):
            a[i+j] += u*v
    return trim(a)


def shift(p, k):
    return trim([0]*k + p)


def value(p, x):
    r = 0
    for v in reversed(p):
        r = r*x+v
    return r


def scaled_value(p, a, b):
    check(b > 0)
    r, den = 0, 1
    for v in reversed(p):
        r = r*a + v*den
        den *= b
    return r


def divide(p, q):
    check(q and q[-1])
    p = trim(p)
    d = [0]*(len(p)-len(q)+1)
    while len(p) >= len(q):
        k = len(p)-len(q)
        d[k] = Rat(p[-1], q[-1])
        p = sub(p, shift(scale(q, d[k]), k))
    return trim(d), p


def quotient(p, q):
    d, r = divide(p, q)
    check(not r and all(x.denominator == 1 for x in d), "nonintegral quotient")
    return [int(x) for x in d]


def derivative(p):
    return trim([i*c for i, c in enumerate(p)][1:])


def primitive(p):
    if not p:
        return []
    d = lcm(*(x.denominator for x in p))
    a = [int(x*d) for x in p]
    h = gcd(*a)
    return [x//h for x in a]


def sturm(p):
    check(len(p) >= 2)
    s = [primitive(p), primitive(derivative(p))]
    while True:
        r = primitive(scale(divide(s[-2], s[-1])[1], -1))
        if not r:
            return s
        s.append(r)


def sign(x):
    return int(x > 0)-int(x < 0)


def signs(s, x):
    if x == "inf":
        return [sign(f[-1]) for f in s]
    if x == "-inf":
        return [sign(f[-1])*(-1)**(len(f)-1) for f in s]
    return [sign(value(f, x)) for f in s]


def variations(vec):
    v = [a for a in vec if a]
    return sum(a != b for a, b in zip(v, v[1:]))


def report(p, cuts):
    s = sturm(p)
    vectors = [signs(s, x) for x in cuts]
    vs = [variations(v) for v in vectors]
    return dict(chain=s, cuts=cuts, signs=vectors, V=vs,
                counts=[a-b for a, b in zip(vs, vs[1:])])


def det(a):
    a = [r[:] for r in a]
    n = len(a)
    check(all(len(r) == n for r in a))
    if not n:
        return 1
    parity = old = 1
    for k in range(n-1):
        if not a[k][k]:
            row = next((i for i in range(k+1, n) if a[i][k]), None)
            if row is None:
                return 0
            a[row], a[k] = a[k], a[row]
            parity = -parity
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                u = pivot*a[i][j]-a[i][k]*a[k][j]
                check(u % old == 0)
                a[i][j] = u//old
        old = pivot
    return parity*a[-1][-1]


def resultant(p, q):
    n, m = len(p)-1, len(q)-1
    check(n >= 0 and m >= 0)
    return det([[0]*i + f[::-1] + [0]*(j-i-1)
                for f, j in ((p, m), (q, n)) for i in range(j)])


def disc(p):
    n = len(p)-1
    h = resultant(p, derivative(p))*(-1)**(n*(n-1)//2)
    check(h % p[-1] == 0)
    return h//p[-1]


def lift(q):
    m = len(q)-1
    p = [0]*(2*m+1)
    for i, c in enumerate(q):
        for j in range(i+1):
            p[m-i+2*j] += c*comb(i, j)
    return p


def reduce_trace(p):
    check(len(p) % 2 == 1 and p == p[::-1] and p[-1])
    m = len(p)//2
    q, prev, cur = [p[m]], [2], [0, 1]
    for i in range(1, m+1):
        q = add(q, scale(cur, p[m+i]))
        prev, cur = cur, sub(shift(cur, 1), prev)
    check(lift(q) == p)
    return q


def U(n):
    v, w = [], [1]
    for _ in range(n):
        v, w = w, sub(shift(w, 1), v)
    return w


def path(n, j, a):
    check(1 <= j < n and a > 0)
    k = n-j
    q = sub(U(n-1), scale(mul(U(j-1), U(k-1)), a))
    p = [1, 0]*(n-1)+[1]
    for i in range(1, n):
        p[2*i-1] = -a*min(i, j, k, n-i)
    check(reduce_trace(p) == q)
    check(value(q, 2) == n-a*j*k and value(q, -2) == (-1)**(n-1)*(n+a*j*k))
    return p


def path_chain(n, j, a):
    s = [[1], [-a*int(j == 1), 1]]
    for i in range(2, n):
        s.append(sub(mul([-a*int(i == j), 1], s[-1]), s[-2]))
    return s[::-1]


def obstructions(n, j, a):
    g = [gcd(n, j)]
    if a == 1:
        g += [gcd(i-e, 2*(n-i)+e) for i in (j, n-j) for e in (1, -1)]
    return g


def admissible(n, j, a=1):
    return max(obstructions(n, j, a)) == 1


@lru_cache(None)
def phi(d):
    p = [-1]+[0]*(d-1)+[1]
    for h in range(1, d):
        if d % h == 0:
            p = quotient(p, phi(h))
    return p


@lru_cache(None)
def candidates(deg):
    # totient(l)^2 >= l/2 by prime powers
    bound = 2*deg*deg
    v = list(range(bound+1))
    for p in range(2, bound+1):
        if v[p] == p:
            for i in range(p, bound+1, p):
                v[i] -= v[i]//p
    return [i for i in range(1, bound+1) if v[i] <= deg]


def remove_cyclo(p):
    ids = []
    for h in candidates(len(p)-1):
        f = phi(h)
        while len(p) >= len(f):
            r = p[:]
            for i in range(len(r)-len(f), -1, -1):
                t = r[i+len(f)-1]
                if t:
                    for l, b in enumerate(f):
                        r[i+l] -= t*b
            if any(r):
                break
            ids.append(h)
            p = quotient(p, f)
    return ids, p


def cubic(t):
    return [-1, -t-1, -t, 1]


def bridge(t, n):
    f = cubic(t)
    return quotient(sub(shift(f, n), f[::-1]), [-1, 1])


def jumps(C, w):
    m = max(w)
    p = [0]*(2*m+1)
    p[m] = -C
    for i, v in w.items():
        p[m-i] = p[m+i] = v
    return p


def pair_products(p):
    """Polynomial on unordered pair products, by two Newton recurrences."""
    d = len(p)-1
    check(p[-1] == 1 and d >= 2)
    n = d*(d-1)//2
    s = [d]
    for i in range(1, 2*n+1):
        s.append(-sum(p[d-j]*s[i-j] for j in range(1, min(i, d+1)))
                 -(i*p[d-i] if i <= d else 0))
    c, h = [1], [n]
    for i in range(1, n+1):
        check((s[i]**2-s[2*i]) % 2 == 0)
        h.append((s[i]**2-s[2*i])//2)
        u = -sum(h[j]*c[i-j] for j in range(1, i+1))
        check(u % i == 0)
        c.append(u//i)
    return c[::-1]


def isolate(p):
    s = sturm(p)
    common = s[-1]
    if len(common) > 1:
        p = quotient(p, scale(common, sign(common[-1])))
        s = sturm(p)
    # The largest real root above one is simple after squarefree reduction.
    top = variations(signs(s, "inf"))
    def above(k):
        return variations([sign(scaled_value(f, k, SCALE)) for f in s])-top
    lo, hi = SCALE, SCALE*(2+max(map(abs, p)))
    check(above(lo) > 0 and above(hi) == 0)
    single = above(lo) == 1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if (scaled_value(p, mid, SCALE) < 0 if single else above(mid)):
            lo = mid
        else:
            hi = mid
    check(above(lo) == 1 and above(hi) == 0)
    check(scaled_value(p, lo, SCALE) < 0 < scaled_value(p, hi, SCALE))
    return dict(poly=p, lo=lo, hi=hi, den=SCALE, V=[top+1, top, top],
                signs=[[sign(scaled_value(f, u, SCALE)) for f in s] for u in (lo, hi)])


def exact_one():
    return dict(poly=[-1, 1], lo=1, hi=1, den=1, V=[0, 0, 0], signs=[[0, 1], [0, 1]])


def record(name, p, family):
    check(p[-1] == 1 and abs(p[0]) == 1)
    ids, core = remove_cyclo(p)
    d = len(p)-1
    obj = dict(id=name, P=p, family=family, cyclotomics=ids, core=core,
               norm2=sum(a*a for a in p), discP=disc(p),
               res=resultant(p, p[::-1]))
    if family in ("cubic", "quadratic"):
        s = report(p, ["-inf", -1, 0, 1, "inf"])
        check(s["counts"][0] == s["counts"][2] == 0 and s["counts"][3] == 1)
        check(s["counts"][1] in (0, d-1) and not ids and obj["res"])
        obj.update(sturm=s, M=isolate(p))
    else:
        check(p == p[::-1] and not obj["res"])
        even = quotient(p, [1, 1]) if d % 2 else p
        q = reduce_trace(even)
        m = len(q)-1
        s = report(q, ["-inf", -2, 2, "inf"])
        D = disc(q)
        check(D and value(q, -2) and disc(even) == D*D*value(q, 2)*value(q, -2))
        outside = m-s["counts"][1]
        check(0 <= outside <= 2)
        if outside == 0:
            check(core == [1])
            M = exact_one()
        elif outside == 1:
            check(s["counts"][0]+s["counts"][2] == 1 and len(core) > 1)
            M = isolate([b*(-1)**(i*s["counts"][0]) for i, b in enumerate(core)])
        else:
            check(family == "jumps")
            pol = pair_products(core)
            M = isolate([b*(-1)**((len(pol)-1-i)*s["counts"][0]) for i, b in enumerate(pol)])
        obj.update(Q=q, discQ=D, sturm=s, M=M, outside=outside)
    return obj


def atlas(limit):
    rows = []
    for n in range(3, limit+1):
        for a in (1, 2):
            last = 0
            for j in range(1, n//2+1):
                p = path(n, j, a)
                r = record(f"p{n}_{j}_{a}", p, "path")
                chain = path_chain(n, j, a)
                check(chain[0] == r["Q"])
                vs = [variations(signs(chain, x)) for x in [-2, 2]]
                out = int(a*j*(n-j) > n)
                check(vs == [n-1, out] and out == r["outside"])
                g = obstructions(n, j, a)
                if out:
                    check((not r["cyclotomics"]) == (max(g) == 1))
                    check(r["M"]["lo"] > last)
                    last = r["M"]["hi"]
                r.update(N=n, j=j, a=a, gcds=g, jacobiV=vs,
                         salem=bool(out and max(g) == 1))
                rows.append(r)
    return rows


def odd_dual(t):
    # Work in Z[b] modulo the reciprocal cubic. Entries are ascending.
    c, C = 2*t+1, (2*t+1)*(t+1)
    f = cubic(t)[::-1]
    b, h = [0, 1], [0, t+1, 1]
    l = add([c-2, 2], scale(h, 2))
    h2 = mul(h, h)
    K = add(add([C-1, 6, -1], h2), add(shift(scale(l, 2), 1), scale(h, 2*c)))
    # ||N_f||^2 + ||(1+w)N_g||^2 + l ||N_g||^2
    energy = add(add([3, -2, 3], h2), mul(l, [1, 0, 1]))
    check(not divide(sub(energy, mul(b, K)), f)[1])
    check(not divide(sub(add([0, t], shift(h, 1)), [1]), f)[1])
    return dict(c=c, C=C, modulus=f, h=h, weight=l, K=K, energy=energy)


def gap_records():
    rows = []
    for t in (0, 1, 2, 3, 4):
        p = cubic(t)
        c = 2*t+1
        r = record(f"A{t}", p, "cubic")
        check(sub(scale(p, -1), mul([1, c, c*(t+1)], p[::-1]))[:3] == [0]*3)
        check(r["res"] == -c**3)
        r["dual"] = odd_dual(t)
        rows.append(r)
    for t in (1, 2, 3):
        r = record(f"B{t}", [-1, -t, 1], "quadratic")
        check(r["res"] == -4*t*t)
        rows.append(r)
    for t, ns in ((0, (6, 7, 8, 9, 10, 12, 16, 24)), (1, (3, 4, 6, 8)), (3, (1, 2))):
        last = 0
        for n in ns:
            r = record(f"G{t}_{n}", bridge(t, n), "bridge")
            check(r["outside"] == int((2*t+1)*n > 7))
            if r["outside"]:
                check(last < r["M"]["lo"] and r["M"]["hi"] < rows[t]["M"]["lo"])
                last = r["M"]["hi"]
            rows.append(r)
    for C, w in [(4, {1: 1, 2: 1}), (4, {1: 1, 3: 1}),
                 (4, {2: 1, 3: 1}), (6, {1: 2, 2: 1}), (6, {1: 1, 2: 1, 3: 1}),
                 (5, {1: 1, 2: 1}), (2, {1: 1})]:
        rows.append(record(f"J{C}_" + "".join(map(str, w)), jumps(C, w), "jumps"))
    return rows


def perturbation(t, n, s):
    G = bridge(t, n)
    return sub(mul([1, -2, 1], G), [0, -s, 0, s])


def transition_rows(rows):
    out = []
    for row in rows:
        if row["family"] != "bridge":
            continue
        t, n = map(int, row["id"][1:].split("_"))
        if n < 2:
            continue
        a, c = cubic(t), 2*t+1
        g = row["P"]
        p = perturbation(t, n, c)
        h = mul([-1, 1], add([1], shift([1], n)))
        check(p == mul(h, a))
        for s in (-c-1, -c, -1, 0, 1, c, c+1):
            f = perturbation(t, n, s)
            check(f == add(p, [0, s-c, 0, c-s]))
            check(not any(sub(f, mul([1, s, s*(t+1)], f[::-1]))[:3]))
        ids, core = remove_cyclo(p)
        check(core == a and resultant(p, p[::-1]) == 0)
        base = mul([1,-2,1], g)
        even = quotient(base, [1,1]) if (len(base)-1) % 2 else base
        check(reduce_trace(even) == mul([-2,1],row["Q"]))
        check(disc(base) == 0 and not resultant(base,base[::-1]))
        D = disc(p)
        check(D == disc(a)*disc(h)*resultant(a,h)**2)
        out.append(dict(id=f"F{t}_{n}", family="transition", P=p, base=base, core=core,
                        cyclotomics=ids, norm2=sum(x*x for x in p), discP=D, res=0,
                        sturm=report(p, ["-inf",-1,0,1,"inf"]), M=isolate(a)))
    return out


def schur_cohn(p):
    d = len(p)-1
    check(resultant(p,p[::-1]) != 0 and disc(p))
    B = [[0]*d for _ in range(d)]
    for i in range(d):
        for j in range(d):
            B[i][j] = p[d-i]*p[d-j] - p[i]*p[j]
            if i*j:
                B[i][j] += B[i-1][j-1]
    # Matrix power traces and Newton give the characteristic polynomial.
    prev = [[int(i == j) for j in range(d)] for i in range(d)]
    traces, coeff = [d], [1]
    for k in range(1,d+1):
        prev = [[sum(prev[i][h]*B[h][j] for h in range(d)) for j in range(d)] for i in range(d)]
        traces.append(sum(prev[i][i] for i in range(d)))
        u = -sum(coeff[k-h]*traces[h] for h in range(1,k+1))
        check(u % k == 0)
        coeff.append(u//k)
    check(abs(coeff[-1]) == abs(det(B)) == abs(resultant(p,p[::-1])))
    inside = variations([sign(b) for b in coeff])
    outside = variations([sign(b)*(-1)**i for i,b in enumerate(coeff)])
    check(inside+outside == d)
    return dict(matrix=B, characteristic=coeff[::-1], inside=inside, outside=outside)


def controls():
    out = []
    for k in (1,2):
        p = add(bridge(0,8),shift([1],k))
        ids, q = remove_cyclo(p)
        check(ids == [1,k+1] and resultant(p,p[::-1]) == 0)
        # Work with inverses, so the exterior product has length at most two.
        inv = scale(q[::-1], q[0])
        sc = schur_cohn(inv)
        check(sc["outside"] == k)
        s = report(inv,["-inf",-1,1,"inf"])
        check(s["counts"][0] == 2-k and s["counts"][2] == 0)
        f = [b*(-1)**i for i,b in enumerate(inv)] if k == 1 else pair_products(inv)
        out.append(dict(id=f"Lplus{k}",family="control",P=p,core=q,cyclotomics=ids,
                        norm2=sum(x*x for x in p),res=0,discP=disc(p),schur=sc,
                        inverse=inv,discInverse=disc(inv),resInverse=resultant(inv,inv[::-1]),
                        sturm=s,M=isolate(f)))
    return out


def densities():
    out = []
    for j in range(2, 8):
        period = prod(p for p in range(2, 2*j+2)
                      if all(p % i for i in range(2, p)))
        hits = sum(all(not admissible(n, i) for i in range(2, j)) and admissible(n, j)
                   for n in range(period))
        out.append([j, period, hits])
    return out


def table_lines(groups):
    examples, paths = groups["examples"], groups["paths"]
    def cell(r):
        m = r["M"]
        if m["den"] == 1:
            return "$=1$"
        z = m["lo"]*10**9//m["den"]
        f = m["poly"]
        check(scaled_value(f, z, 10**9) < 0 < scaled_value(f, z+1, 10**9))
        # Verify the exact shorter bracket independently of the 72-place cell.
        s = sturm(f)
        cuts = [variations([sign(scaled_value(p, k, 10**9)) for p in s]) for k in (z, z+1)]
        check(cuts == m["V"][:2])
        return str(z)
    for r in groups.get("controls", []):
        u = cell(r)
        check("("+u+","+str(r["M"]["V"][-1])+")" in ROOT.joinpath("paper","main.tex").read_text())
    def row(items):
        return " & ".join(map(str, items)) + r" \\"
    output = []
    for r in examples:
        name = r["id"]
        fam = r["family"]
        parts = name[1:].split("_")
        if fam == "jumps":
            p = r["P"]
            parts[1] = "".join(str(abs(x)) for x in p[:len(p)//2][::-1])
        title = "$" + name[0]+"_{"+",".join(parts)+"}$"
        counts = ",".join(map(str, r["sturm"]["V"]))
        cy = ",".join(map(str, r["cyclotomics"])) or r"\cdot"
        output.append(row([title, "$"+counts+"$", r.get("discQ",r["discP"]),
                           "$"+cy+"$", cell(r), r["M"]["V"][-1]]))
    atlas_rows = []
    for n in range(3,26):
        subrows = [r for r in paths if r["N"] == n and r["salem"]]
        passing = [r["j"] for r in subrows if r["a"] == 1]
        r = min(subrows, key=lambda a: a["M"]["lo"])
        check(r["j"] == (passing or [1])[0])
        atlas_rows.append(row([n, "$"+(",".join(map(str,passing)) or r"\varnothing")+"$",
                               cell(r), r["M"]["V"][-1], r["discQ"]]))
    return ["\n".join(output), "\n".join(atlas_rows)]


def audit_formulas(groups, paper):
    ex = {r["id"]:r for r in groups["examples"]}
    lehmer = ex["G0_8"]
    check(lehmer["P"] == [1,1,0,-1,-1,-1,-1,-1,0,1,1])
    check(add(lehmer["P"], [0,0,1]) == mul(mul(phi(1),phi(3)),[-1,-1,-1,0,0,0,1,1]))
    for i, (f, signs_i) in enumerate(zip(lehmer["sturm"]["chain"], zip(*lehmer["sturm"]["signs"]))):
        line = str(i)+"&("+",".join(map(str,f))+")&"+"&".join({-1:"-",1:"+"}[k] for k in signs_i)
        check(line in paper, "Lehmer signs")
    for r in groups["controls"]:
        check(",".join(map(str, r["schur"]["characteristic"])) in paper)
        check(",".join(map(str, r["sturm"]["V"])) in paper)
    for j,L,hits in groups["densities"]:
        check(f"{hits}/{L}" in paper)
    for t in range(5):
        check(ex[f"A{t}"]["sturm"]["chain"][2] == primitive([9+t*(t+1),2*(t*t+3*t+3)]))
    for k in ("examples","paths","transitions"):
        for r in groups[k]:
            if r["res"] == 0:
                continue
            d = len(r["P"])-1
            lhs = abs(r["res"])*(r["norm2"]+2)
            if d == 2:
                # At the exterior root, x - 1/x = t.
                t = -r["P"][1]
                check(lhs == 4*t*t*(t*t+4))
            else:
                u, v = r["M"]["lo"], r["M"]["den"]
                check(lhs*(u*u*v*v)**d < 4*(u**4-v**4)**d)
    for r in groups["paths"]:
        n,j,a = r["N"], r["j"], r["a"]
        D = path_chain(n,j,a)[::-1]
        for i, f in enumerate(D):
            delta = a*j*max(0,i-j+1)
            check(value(f,2) == i+1-delta and value(f,-2) == (-1)**i*(i+1+delta))


def dump(path, obj):
    data = (json.dumps(obj, sort_keys=True, separators=(",", ":"))+"\n").encode()
    path.write_bytes(data)
    return hashlib.sha256(data).hexdigest()


def main():
    stats = audit(Path(__file__).read_text())
    check(stats == (0, 0, 0), "AST")
    print("AST_AUDIT=" + str(stats).replace(" ", ""), flush=True)
    CERT.mkdir(exist_ok=True)
    groups = {"examples": gap_records(), "paths": atlas(25), "densities": densities()}
    groups["controls"] = controls()
    groups["transitions"] = transition_rows(groups["examples"])
    paper = ROOT.joinpath("paper", "main.tex").read_text()
    audit_formulas(groups, paper)
    for block in table_lines(groups):
        check(block in paper, "printed certificate block disagrees")
    manifest = {}
    for key, rows in groups.items():
        name = key+".json"
        manifest[name] = dict(rows=len(rows), sha256=dump(CERT.joinpath(name), rows))
    dump(ROOT.joinpath("MANIFEST.json"), manifest)
    print(manifest)


if __name__ == "__main__":
    main()
