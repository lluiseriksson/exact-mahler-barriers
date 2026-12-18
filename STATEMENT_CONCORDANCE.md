# Statement concordance

## Scope Boundary Ledger

The manuscript proves five statements in ordinary mathematics. The Lean package formalizes discrete steps and integer identities in those proofs. It contains no definition of Mahler measure, analytic integration, an ordered real field, a general root counting algorithm or a formal equivalence between the Python verifier and Lean. The only import in `Barriers.lean` is `Init`. The library namespace is `Barriers`.

| Manuscript | Lean declaration | Exact scope |
|---|---|---|
| Theorem 2, formula (4) | `unimodalStep` | Strict decrease of adjacent natural entries satisfying the binomial row recurrence when the earlier one is positive |
| Theorem 2, formula (4) | `strictProduct` | Strict product comparison when one factor decreases strictly and the other stays positive |
| Theorem 3, introduction | `mirrorDefect` | Nonzero coefficient of a difference from reversal forces a distinct opposite coefficient |
| Theorem 3, formula (6) | `oddOrientation` | Of the two multiples of an odd mismatch related by inversion, one reaches the rounded threshold |
| Theorem 3, formula (9) | `dualCancellation` | Cancellation of both unknown inner function coefficients in the weighted linear functional |
| Theorem 3, formulas (7) and (9) | `dualBarrier` | Order and zero error at equality in the scalar comparison |
| Theorem 3, formula (8) | `dualGap` | Combines a squared coefficient bound with an energy bound, with constants absorbed in the weights |
| Two changed coefficients, page 8 | `perturbFactor` | Factorization for arbitrary exponent, argument and two integer parameters, with the factor from (10) cleared |
| Theorem 4, formula (11) | `liftStep`, `liftGeometric` | The homogeneous recurrence at the variable b corresponding to x squared gives the geometric sum and its cleared form |
| Theorem 4, path | `continuantAdd` | Addition formula for the monic second kind sequence |
| Theorem 4, path | `chargeStep` | Uncharged recurrence beyond the modified diagonal |
| Theorem 4, boundary | `endpoint`, `parity` | Positive endpoint and sign under reflection in the trace variable |
| Theorem 4, boundary | `chargeEndpoint` | Value of the modified characteristic polynomial at 2 |
| Theorem 4, boundary | `chargedHeight` | Equivalent integer escape test, including the zero product guard for truncated subtraction |
| Theorem 4, Sturm chain | `sturmPivot` | Strict opposite signs for neighbors at an interior zero when the previous term is nonzero |
| Theorem 4, ordering | `moveCharge` | Exact change after one inward shift, including the continuant determinant used to obtain it |
| Theorem 4, ordering | `exteriorGrowth` | Growth and positivity of the uncharged recurrence for integer arguments at least 2 |
| Theorem 5, formula (16) | `crossPenalty`, `strictCross` | Denominator cleared identity and strict inequality for the rational product comparison |
| Theorem 5, Schur reduction | `schurEnergy`, `schurNorm` | Exact paired deficit and inequality with a common nonnegative denominator |
| Theorem 5, formula (15) | `normBarrier` | Scalar combination of the coefficient estimate and the determinant estimate |

In `charge y a i j`, the two indices equal the two arm parameters of the manuscript minus one. In `dualCancellation`, the formal variables x, f, g, F and G stand for a and the first and second selected coefficients. Integer identities are used as coefficient calculations. Their application to analytic functions and inequalities over the reals is justified separately in the manuscript.

## Evidence outside Lean

- Theorem 1 rests on the chain decomposition, return counts, sign rigidity and strict concavity. Its proof is entirely on paper. Finite tests exercise the moments.
- Theorem 2 uses an absolutely summable Fourier series. The limit argument and the strict comparison of infinite sums are on paper.
- Theorem 3 uses Jensen's formula, finite inner functions, Parseval, integrality and root location. The square identity is checked modulo the reciprocal cubic on five examples. The uniform isolation statement excludes the identical ratio. An extra reciprocal factor can be invisible to the ratio.
- Theorem 4 uses real symmetric interlacing, cyclotomic conjugacy and a density argument. The finite atlas independently checks the classification, both endpoint recurrences and the displayed density counts. A trace signature alone does not certify irreducibility.
- Theorem 5 uses reflection, resultant identities, the Cauchy determinant and continuity. The exact examples cover zero resultants, strict inequalities and quadratic equality.

`AuditAxioms.lean` lists all 24 declarations. The build script checks the reported dependencies and rejects any outside the stated three element set. No test result is imported into a Lean proof.
