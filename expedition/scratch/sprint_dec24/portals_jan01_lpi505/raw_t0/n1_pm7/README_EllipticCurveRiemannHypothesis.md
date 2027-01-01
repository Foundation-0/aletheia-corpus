# EllipticCurveRiemannHypothesis — Independent Verification Archive

Curated standalone Lean 4.34.1 closure (**3,449** transitive `OAI/*.lean` modules + `ComparatorChallenges/EllipticCurveRiemannHypothesis`) and independent Rust kernel (`nanoda_bin`) verification dossier for `OAI.NumberTheory.EllipticCurve.LSeries.CriticalLine.riemann_hypothesis` from [`openai/math`](https://github.com/openai/math) @ `0364b3e06d1c3b91010358658966a9ae79491f15`.

- **Local Build, Verification & Compute:** **Nicholas Charles Mynhardt** (**Stratum Research Group**)
- **Upstream Source:** `openai/math` (`0364b3e06d`, Apache-2.0; original `LICENSE` preserved)
- **Pinned Mathlib:** `leanprover-community/mathlib4` @ `d13f23b723` (`v4.34.1`)

## Verification Summary

| Check | Result |
|---|---|
| `lake build OAI.NumberTheory.EllipticCurve.LSeries.CriticalLine` | **12,372 jobs, exit 0** |
| `lake build ComparatorChallenges.EllipticCurveRiemannHypothesis` | **8,924 jobs, exit 0** |
| `#print axioms OAI.NumberTheory.EllipticCurve.LSeries.riemann_hypothesis` | `[propext, Classical.choice, Quot.sound]` |
| Statement AST & 69/69 constant-origin audit | Alpha-identical; all 69 constants resolve to `Init.*` or unmodified `Mathlib.*` |
| `lean4export` (`v4.34.0`) + `nanoda_bin` (`ammkrn/nanoda_lib` @ `41832029`) | **`Checked 276460 declarations with no errors` (exit 0)** |

See [`VERIFICATION.log`](VERIFICATION.log) and [`ANALYSIS.md`](ANALYSIS.md) for full details, SHA-256 hashes, and open-problem status.
