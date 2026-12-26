# TRUST-CHAIN AUDIT — ec-dlog-lean-v1 export (vibe/mistral-5-0-flash, rg-fast)

Artifacts: `verify_output/artifacts/{solve.ndjson (678MB), statement.ndjson (170MB)}`; sources from `ec-dlog-lean-source.zip` (`checks/Expected.lean`, `checks/Links.lean`, `certified/ECSolve/Specification.lean`).

## 1. Opaque census (rg `^\{"opaque"`, names resolved via string-table pre-chains)
- solve.ndjson: **57** opaque decls; statement.ndjson: **24** (subset). Decl-kind census: only `def`/`thm`/`opaque`/`quot` — **zero `axiom` records** in either file.
- Breakdown of all 57: **57 standard, 0 project-local.** Verbatim: `String.Internal.append` (1), `Lean.opaqueId` (1), and 55 auto-generated Mathlib hygiene wrappers of the form `<Ns>.wrapped._@.Mathlib.<Module>.<hash>._hygCtx._hyg.<n>` (Real×10, MeasureTheory×11, LinearMap×4, FractionalIdeal×3, Asymptotics×3, Polynomial×2, + wrapped/Complex/NormedSpace/Module.Basis/StieltjesFunction/Orientation/PiNat/ContinuousLinearMap/LinearMap.IsSymmetric×1-2 each).
- **Project-local (ECSolve/DLog/Expected/Links) opaque: NONE.** No opaque specification trick exists.

## 2. Exported types vs source (structural identity via shared expr/name indices)
- `ECSolve.Expected.search` (def #177891, type Prop): value = `∃ c:ℝ, 0<c ∧ SearchAt c` — matches `checks/Expected.lean` verbatim.
- `ECSolve.Expected.single` (def #177892, type Prop): value = full `∃ c, 0<c → ∃ a s M t, …` formula — matches `Expected.lean`.
- `ECSolve.Specification.SearchAt/rate/halts/correct/input/output/tape`: all present as regular `safe` defs matching `Specification.lean` (SearchAt = ∃ a s M t, rate t c ∧ ∀ D, ∃ z, correct D z ∧ halts M (input D) (output z) (t D.q)).
- `ECSolve.Links.search` (thm, solve:12637313): type = const `Expected.search` (#177891), value = const `ECSolve.elliptic_discrete_logarithm` (#491951) — exactly `theorem search : Expected.search := ECSolve.elliptic_discrete_logarithm`.
- `ECSolve.Links.single` (thm, solve:12637317): type = const `Expected.single` (#177892), value = const `ECSolve.single_tape` (#491980) — exact match to `Links.lean`.
- `ECSolve.elliptic_discrete_logarithm` (thm, solve:12634793): type = expr #2919063, byte-identical in both files (line 3127389) and identical to `Expected.search`'s value expr → inhabits the separately elaborated proposition. `ECSolve.single_tape` (thm, solve:12637309): type expr #12063232 (same outer app fn #427658), value = full proof term #12063977.
- statement.ndjson contains **no** Links/elliptic_discrete_logarithm/single_tape records (0 string occurrences) — statements-only export, by design per `Expected.lean` comment; proofs live in solve.ndjson.
- **Constant c: existential** — `∃ c : ℝ, 0 < c ∧ SearchAt c`. No explicit numeric c is proved; non-vacuous (requires a real TM0 machine, halting + correctness for all CurveInput, and the Tendsto/exp subexponential bound).

## 3. VERDICT: **AIRTIGHT_EXPORT_TRUST_CHAIN**
No project-local opaques, no axioms, link theorems type-check against separately exported propositions by shared expression identity, and the specification chain (Expected → Specification → Links → proof constants) is fully present and structurally consistent with the Lean sources. Caveat: verification is structural (index identity + prior rendering), not a fresh kernel re-check.
