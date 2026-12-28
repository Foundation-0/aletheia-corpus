# Contextuality, qutrit Wigner negativity and distillation thresholds

Exact finite mathematics for four linked topics in quantum computation, formalised in Lean 4.37.1 with the `Init` prelude only and recomputed by an independent Python program that uses integers and fractions.

`FINDINGS.md` lists the results, the corrected formulas and the limits of the study.

## What is proved

| Topic | Main statement | Lean module |
| --- | --- | --- |
| Parity contextuality | A binary parity system is unsolvable exactly when a dual witness exists | `Contextuality` |
| CHSH operators | `S² + T² = 8` in every ring, and `S² = 8` forces `8 = 0` | `ChshRing` |
| Tsirelson bound | `⟨ψ,Sψ⟩² ≤ 8‖ψ‖⁴`, strict over the rationals, with a dense rational family | `ChshRep`, `Planar`, `PellFamily` |
| Qutrit phase space | Forward Hudson theorem and Clifford covariance over `Q[ω]` | `QutritWigner`, `StabiliserStates`, `QutritClifford` |
| Magic-state noise | The noisy Strange state is a stabiliser mixture exactly when `t ≥ 3/4` | `MagicStates` |
| Transversal gates | Weight divisibility gives transversal `T` on the 15-qubit code and excludes it on the Steane code | `TriorthogonalCodes` |
| Distillation maps | Both error maps derived from their stabiliser groups, with brackets and crossover | `MacWilliams`, `MagicDistillation`, `Irrationality` |
| Certificates | One Boolean checker with a soundness theorem and rejection theorems | `Certificates` |

## Reproduction

Run these commands from this directory.

```sh
lake build --wfail
lake env leanchecker --fresh -v ContextualityWignerMagic < /dev/null
python3 -I -B audit_axioms.py
python3 -I -B verify_independent.py
python3 -I -O -B verify_independent.py
python3 -I -B -W error verify_independent.py
sha256sum -c SHA256SUMS
```

The build has no external dependency. The three Python runs write the same bytes to `verifier_receipt.json`. The axiom audit rewrites `AxiomAudit.lean` and `lean_axioms_receipt.txt`.

## How the parts connect

The parity duality theorem has two uses. It produces the witness behind each contextuality proof, and it shows that every undetected odd-weight error on the 15-qubit code is a logical fault.

The weight tables of the 15-qubit code then enter the distillation map through a MacWilliams identity proved for any binary check matrix and any rational error rate.

Clifford covariance and convexity of the Wigner function give the obstruction used for the magic states. One negative value excludes a state from every rational mixture of stabiliser states.

## Verification design

Lean proves general statements by algebra and uses kernel evaluation for finite tables. The Python program reaches the same numbers by other routes:

- the ring identity in the integral group algebra of two commuting pairs of involutions;
- code distances and weight counts from all `2^15` binary vectors;
- the five-qubit map from dense `32 × 32` matrices at six points, which fixes polynomials of degree five;
- uniqueness of the threshold and of the crossover from Sturm sequences;
- 25 altered inputs, each of which must be refused.

## Scope

The study covers finite algebra. It models noise as independent phase flips for the 15-to-1 routine and as an axis-aligned Bloch vector for the 5-to-1 routine. It makes no statement about circuit-level noise or hardware.
