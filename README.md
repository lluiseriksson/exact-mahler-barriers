# Exact Mahler barriers for reciprocal and perturbed polynomials

**Author:** Lluis Eriksson

[![CI](https://github.com/lluiseriksson/exact-mahler-barriers/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/exact-mahler-barriers/actions/workflows/ci.yml)

This repository contains the manuscript, exact arithmetic certificates, a Lean 4 formalization of the discrete steps, and an adversarial test suite.

## Abstract

Which placement of signed coefficients minimizes Mahler measure? For a dominant middle term we prove compression to consecutive frequencies, with all equalities. For two frequencies a parity test orders the measures about their torus limit. On the nonreciprocal side an odd first mismatch of size 2t+1 can force the exact cubic threshold given by x^3 - t x^2 - (t+1) x - 1. We specify the second coefficient required, give a sum of squares certificate and quantify isolation. For a path with one diagonal entry we determine the least Salem measure at each degree and height cap by congruences, and compute the limiting law of the minimizing position. Finally we give a sharp resultant inequality with a coefficient norm correction.

## Contents

| Path | Description |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | Manuscript (18 A4 pages) |
| `STATEMENT_CONCORDANCE.md` | Mapping between paper statements, certificates, tests and Lean theorems, with the scope boundary |
| `REFERENCES.md` | Checks against the cited literature |
| `READY_FOR_REVIEW.md` | Package overview as submitted for review |
| `VERIFICATION.txt` | Recorded output of a full local run |
| `certificates/`, `MANIFEST.json` | Five JSON certificates with row counts and SHA-256 digests |
| `scripts/verify_zero_float.py` | Exact integer and rational generator and checker (standard library only) |
| `scripts/check_all.sh` | Full local reproduction driver, including the LaTeX rebuild |
| `tests/test_adversarial.py` | Adversarial pytest suite (SymPy and mpmath) |
| `lean/` | Lean 4.36.0 project (`Barriers.lean`, `AuditAxioms.lean`) |

## Scope

The Lean development checks discrete identities and inequalities used in the proofs: 24 audited theorems, core `Init` imports only, no forbidden tokens, and axiom dependencies contained in `propext`, `Quot.sound` and `Classical.choice`. The analytic arguments (Mahler measure comparisons, the inner function construction, the density limit and the resultant inequality) rest on the written proofs in the manuscript and are not machine checked. Minimality statements for the charged path polynomials refer to that family only. Lehmer's problem in general is not addressed. See `STATEMENT_CONCORDANCE.md`.

## Reproduction

Requirements: Python 3.12 with the packages in `requirements-test.txt`, Lean 4.36.0 via elan, and optionally pdfTeX (TeX Live 2023) and Poppler for the paper check.

```sh
sha256sum -c SHA256SUMS
python scripts/verify_zero_float.py
pytest -v -W error
(cd lean && lake clean && lake build --wfail)
```

`bash scripts/check_all.sh` runs all of the above plus the axiom audit and a three pass LaTeX rebuild. The rebuilt PDF bytes can depend on the TeX distribution.

Continuous integration runs the checksum check, the exact certificate verifier (requiring `AST_AUDIT=(0,0,0)` and byte identical regenerated certificates), the test suite with warnings as errors, a scan for forbidden Lean tokens, a clean Lean build with warnings as errors, and an axiom audit of every theorem.

## License

MIT. See `LICENSE`.
