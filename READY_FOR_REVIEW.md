# Exact Mahler barriers for reciprocal and perturbed polynomials

**Lluis Eriksson**

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Statement concordance](STATEMENT_CONCORDANCE.md) · [Bibliographic checks](REFERENCES.md)

## Review status

This is a research manuscript for independent review. The proposed refinements have mathematical proofs in the text. Originality, referee scores and external acceptance remain unverified. Lehmer's conjecture in general remains outside the results.

| Pages | Result | Essential restriction |
|---|---|---|
| 2 to 3 | Compression with all minimizers, an integer deficit and a coefficient cap | Central coefficient at least the sum of the side magnitudes |
| 3 to 4 | Exact first and second levels and signed comparison with a torus limit | Two distinct frequencies, fixed ordered weights and central dominance |
| 5 to 8 | Sharp odd mismatch bound, equality classification and distinct ratio gap | Normalized Taylor data in (6). For a single pair at indices 1 and d minus 1 the arithmetic condition follows automatically. |
| 9 to 11 | Five gcd tests, degree and height minima and a limiting position law | The explicit path polynomials (11) |
| 12 to 13 | Resultant and coefficient norm inequality, sharp on quadratics | Real monic polynomials with unit constant in modulus and measure above one |

A short entry point is page 8. The minimum over nonzero integer s of the measure of
`(x-1)^2 L - s x(x^2-1)` is the plastic number. It occurs precisely at s equal to 1.
The choice of this perturbation keeps the unperturbed measure equal to Lehmer's example. A single nonzero coefficient in a reversal difference is impossible.

## Reproduction

Run in the package root with Python 3.12, the test dependencies in `requirements-test.txt`, Lean and Lake 4.36.0, pdfLaTeX, pdfinfo and pdftotext. The verifier uses the Python standard library. The paper uses Latin Modern, AMS packages, geometry, microtype, booktabs, fancyhdr and xcolor. The clean build was checked with TeX Live 2023 on Debian.

```sh
sha256sum -c SHA256SUMS
bash scripts/check_all.sh
```

The script regenerates the JSON and PDF. Check distribution hashes before rebuilding, since different TeX installations can change PDF bytes. The commands for the first three layers can also be run separately.

```sh
python scripts/verify_zero_float.py
pytest -v -W error
(cd lean && lake clean && lake build --wfail)
```

## Verification record

[Build and test output](VERIFICATION.txt) records the successful run with machine-specific paths omitted.

- The exact verifier reports `AST_AUDIT=(0,0,0)`. The counters cover floating or complex literals, true division, and selected conversions or constructs that could bypass integer arithmetic. This source scan supplements the arithmetic implementation.
- There are 354 polynomial records plus six periodic density counts. All nontrivial measure brackets use adjacent grid points of denominator 10 to the power 72. Unit values are exact. Printed brackets use the coarser grid of denominator one billion.
- All 139 tests passed with warnings treated as errors. The independent checks use SymPy and mpmath with at least 95 working decimal digits and a 60 digit comparison. All path matrices are diagonalized independently. Other checks multiply roots of the input polynomials. Floating calculations stay in the test layer.
- All 24 Lean theorems are audited. The most inclusive dependency list is `propext`, `Quot.sound` and `Classical.choice`. The discrete proof coverage is listed explicitly in the concordance. The analytic proofs and the finite programs have separate scopes.
- The paper has 18 A4 pages. The build checks the author and page count and rejects warnings and bad boxes in all three passes.

## Reading the evidence

[MANIFEST.json](MANIFEST.json) records the row counts and SHA256 digests of the five certificate files. Coefficient lists start with the constant term. Signed Sturm chains use primitive representatives with positive scaling. The variation drop counts roots on the left open, right closed interval. For an odd degree reciprocal polynomial the trace reduction first removes one factor x plus 1.

| File in certificates | Contents |
|---|---|
| examples.json | 29 base polynomials including cubic, quadratic, reciprocal and signed frequency examples |
| paths.json | All 310 choices with N from 3 to 25, j from 1 to the integer part of N divided by 2, and charge 1 or 2 |
| transitions.json | 13 sharp perturbations with exact factorizations and reversal checks |
| controls.json | Two one coefficient changes to L, with Schur matrices of the reversed cyclotomic free factors |
| densities.json | Position, squarefree period and first passing residue count |

The value in `norm2` is the squared coefficient norm. The `M` object records the polynomial whose largest real root gives the measure, the bracket numerators and denominator, variations and endpoint signs. The path atlas includes 140 full degree Salem rows and 24 measure one rows. Positive escape can coexist with cyclotomic factors. The paper gives the recurrence and all minimizing choices, with expanded machine certificates supplied here.

The original request's odd coefficient citation needs the degree correction and the cyclotomic exclusion printed on page 17. The source ledger documents the 2009 online date and the unresolved separate shorthand reference. The package checksums cover all distributed files except the checksum list itself. Workspace inputs, caches and temporary build products are excluded.
