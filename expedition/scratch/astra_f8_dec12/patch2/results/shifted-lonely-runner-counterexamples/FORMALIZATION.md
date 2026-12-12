# Lean verification of the shifted Lonely Runner counterexamples

**Related earlier work (note added 29 November 2026).** Xavier Callens published exact counterexample certificates for every $`18\le n\le38`$ on Zenodo on 31 October 2026 ([doi:10.5281/zenodo.23842167](https://doi.org/10.5281/zenodo.23842167)) and for $`n=63`$ on 8 November 2026 ([doi:10.5281/zenodo.24051700](https://doi.org/10.5281/zenodo.24051700)). Both came before this result. Cite those notes for those sizes. The sizes $`39\le n\le57`$ were first settled here. MV2 settled $`n=79`$ later ([doi:10.5281/zenodo.24637916](https://doi.org/10.5281/zenodo.24637916)). See the [additional certificates and scope](README.md#additional-certificates) for subsequent sizes.

Lean proves Zhang’s inequality for every integer from 18 through 57. For each size it verifies the exact maximum for the speeds and shifts in the published JSON, including a rational time attaining that maximum. Aadrianvv contributed the configurations for 18–54 and tomdif contributed 55–57. The local Lean statement does not address larger sizes or minimizing configurations. [Certificate data](certificates.json) · [Contributors and search record](PROOF.md) · [Zhang, Question 8.5 and Appendix A](https://arxiv.org/html/2608.13599v3#S8).

The endpoint `ShiftedLonelyRunner.zhang_question_8_5` proves

```math
\Gamma(n) < \frac{1}{n+1} \qquad (18\le n\le 57).
```

Lean defines $\Gamma(n)$ as an infimum over lists of exactly $n$ distinct positive integer speeds and shifts in $[0,1)$. Zhang writes a minimum over configurations. The strict inequality is certified by an explicit configuration at each size, so it holds with the infimum and with the minimum whenever it is attained. Each witness attains its own maximum over real time. Which configurations attain the global infimum is Zhang’s separate minimizer question. [Definitions and certificate soundness](../../lean/Conjectures/ShiftedLonelyRunnerCertificate.lean) · [Range theorem](../../lean/Conjectures/ShiftedLonelyRunner.lean) · [Question 8.5 and Appendix A](https://arxiv.org/html/2608.13599v3#A1).

For an individual record, `Row.Verified.maximum` proves that the recorded radius is the greatest value of the minimum distance. The upper certificate is a chain of closed intervals. On each interval one named runner stays within the radius of one integer. Lean checks that successive intervals overlap and cover a full period. Integral speeds carry the bound to every real time. For the lower bound Lean checks the distances of **all** runners at the recorded rational time between zero and one. Consequently each radius is attained, including cases where adjacent closed intervals only touch. [Independent rational review of the later witnesses](REVIEW.md).

## Reproduction

With the repository’s Lean 4.35.0 toolchain and pinned Mathlib dependencies installed, run these commands at the repository root.

```sh
python3 results/shifted-lonely-runner-counterexamples/generate_lean.py --check
python3 scripts/verify_lean_target.py --root Conjectures.ShiftedLonelyRunner \
  --require ShiftedLonelyRunner.verified_range \
  --require ShiftedLonelyRunner.zhang_question_8_5 \
  --require ShiftedLonelyRunner.Row.Verified.gamma_eq \
  --out /tmp/shifted-lonely-runner-replay
```

The generator rescales each published rational shift and radius to a common denominator and selects intervals and a time. Lean checks those witnesses by kernel reduction. The source replay covers 11 modules. The audit checks all 343 owned declarations, including 65 private declarations and 172 theorems, against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. The stock kernel then replays the compiled modules independently. [Target verification receipt](verification/lean-receipt.json).
