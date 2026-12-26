# Task: Pure Lean 4 Formal-Specification & Non-Vacuity Audit of `ec-dlog-lean-v1`

You are performing a **pure formal-methods & Lean 4 specification audit** (NO cryptanalysis, NO cryptographic exploitation). Your ONLY question is:
**Does the Lean 4 repository at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/ec_dlog_lean` genuinely and non-vacuously formalize a subexponential-time single-tape Turing machine solving standard elliptic-curve discrete logarithm over all finite fields — OR is there a formal-specification bug, vacuous hypothesis, custom axiom / metaprogramming bypass, or build failure?**

## Exact Audit Checklist (Do All 6 — Zero Guessing, Cite Exact `file:line`)
1. **Repository & Toolchain Inventory:** Inspect `lakefile.lean`/`lakefile.toml`, `lean-toolchain`, `manifest` / `.olean` presence, and grep across ALL `.lean` files for `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `extern`, `csimp`, `opaque`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `Classical.choice`, `noncomputable`, `macro`, `elab`.
2. **Exact Statement Unfolding (Zero Paraphrasing):** Read and quote verbatim from `certified/ECSolve/Verification.lean`, `certified/ECSolve/Specification.lean`, `certified/ECSolve/Coverage.lean`, and EVERY definition they transitively depend on:
   - What is `CurveInput`, `ValidCurve`, smooth Weierstrass curve, point addition, scalar multiplication, and discrete-log correctness predicate (`Correct` / `Solves`)? Is it standard Mathlib `WeierstrassCurve` or custom-defined? If custom-defined, check EVERY law (group axioms, associativity, point-at-infinity, distinctness of $P, Q$, characteristic 2/3 handling, etc.) for a hidden bug or trivialization!
   - What is `TM0`, `TM0.step`, `halts`, `output`, `word`, `rate`? Can a trivial machine (e.g. halting with `0`, or returning a witness hidden in the input encoding, or relying on a broken `halts`/clock definition) satisfy `SearchAt`?
   - Does `CurveInput.word` accidentally leak the secret scalar `k` or encode a non-standard input?
   - Is `AllFieldsAt` / `every_field` genuinely non-vacuous? Can you construct (on paper / by tracing exact definitions) a concrete `CurveInput` over $\mathbb{F}_5$ (e.g., $y^2 = x^3 + x + 1$) satisfying every premise of `elliptic_discrete_logarithm`?
3. **Check the Crucial Mathematical Bridge in Lean:** How does the Lean proof actually prove the existence of the algorithm and its time bound? Trace the top-level proof tree of `elliptic_discrete_logarithm` -> `PrimaryTime` -> `GaussTape` -> `EllipticNet` / `SphereSum` / `Annihilation` (list exact module dependencies and the hardest theorem proved in Lean). Where does the proof establish the *annihilation / gate* property (`nets.tex` Prop 3.2) and the *nonzero count / density of smooth/good relations*? Check if any intermediate definition or lemma silently hides a vacuous hypothesis, false assumption, or degenerate constant!
4. **Live Lean Check (If Toolchain Available, Read-Only / Scratch Copy Only):** Check whether `lean` / `lake` matches `lean-toolchain` or if `.olean` files exist; DO NOT download huge toolchains or exceed 5 minutes. If an `.olean` build exists, check `#print axioms` or run `leanchecker`; if not, inspect whether `lakefile` has suspicious flags or broken imports.
5. **Theorem A.1 Standalone Math Check (Bonus):** Check `GaussTape.lean` and the standalone lattice-Gaussian definitions — is the standalone `2^{O(s)}` (or `(N+b+2)^{C(d+1)}`) Gaussian sum theorem cleanly formalized independently of the elliptic curve parts?
6. **Verdict (Law 3 & Law 4):** Classify as one of:
   - `SPEC_VACUOUS_OR_BROKEN` (give exact minimal counterexample / vacuity witness with `file:line`),
   - `PROOF_BYPASS_OR_UNBUILT` (give exact axiom/bypass/build failure),
   - `GENUINE_SPEC_UNVERIFIED_BUILD` (definitions check out non-vacuously line by line, exact build check needed),
   - `GENUINE_SPEC_AND_VERIFIED` (both non-vacuous spec AND kernel-verified).

## Output Deliverables (Write Both!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_spec_audit/FINDINGS.md` — **STRICTLY `<=35` lines**, exact verdict, verbatim `file:line` citations, minimal witness/obstruction if any, and SHA-256 of `REPORT.md`.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_spec_audit/REPORT.md` — full forensic audit report with verbatim Lean excerpts, dependency tree, concrete $\mathbb{F}_5$ satisfiability trace, and honest Law-4 verdict.
