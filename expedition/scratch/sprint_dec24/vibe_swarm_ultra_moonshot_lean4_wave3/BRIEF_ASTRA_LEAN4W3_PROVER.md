# Role: `astra-lean4w3-prover` (Frontier Lean 4 Formalizer — `gpt-6.3-astra --thinking ultra`)
Workspace: current directory. DO NOT run `lake build` or `lean` (tag all Lean 4 files `uncompiled_source` pending post-blitz serialized `lake build` + `leanchecker --fresh`). Pure stdlib exact `int`/`Fraction` Python for proof-step verification (zero bare `assert`s, zero floats in exact claims).

## Mission (Grand Challenge #13 — Compiler-Ready Zero-`sorry` Lean 4 Proof Modules Wave 3)
Formalize **FOUR** already-proved full mathematical solves from `./refs/wave4_solves/COMPARATOR_WAVE4_FULL_SOLVES.md` and `./refs/wave5_solves/COMPARATOR_WAVE5_FULL_SOLVES.md` into **compiler-ready, zero-`sorry`, zero-`axiom`, zero-`admit`, Mathlib4-idiomatic Lean 4 proof modules** matching the EXACT upstream signatures in `./refs/openai_math/` (`ComparatorChallenges/`):
1. `HadamardCubeFiberProof.lean` — exact proof of upstream `HadamardCubeFiber.lean`!
2. `PartialPermutationProof.lean` — exact proof of upstream `PartialPermutation.lean`!
3. `HilbertCrouzeixProof.lean` — exact proof of all 4 upstream obligations in `HilbertCrouzeix.lean` (plus `DirectCrouzeix.uniform_sharpness` in a clean auxiliary theorem or section — strictly NO claim of universal Crouzeix upper bound!)!
4. `TraceIdealTransportSupportProof.lean` — exact proof of all 17 upstream obligations in `TraceIdealTransportSupport.lean`!

## Strict Quality Bar
- Read ALL 4 upstream `.lean` files in `./refs/openai_math/` verbatim (`file:line` citations, exact imports, namespaces, universe parameters, binders, and theorem signatures — ZERO signature drift!).
- Audit every Mathlib4 lemma name, argument order, coercion, `Finset`/`Matrix`/`InnerProductSpace`/`LinearMap` typeclass instance, and tactic script (`omega`, `norm_num`, `linarith`, `ring`, `positivity`, `simp`, `aesop`). ZERO `sorry`, ZERO `admit`, ZERO `axiom`!
- Write `verify_lean4_wave3_static.py` (exact `int`/`Fraction` stdlib Python, zero bare `assert`s, zero floats, skipping `./refs/` cleanly if absent while executing 100% of static token/delimiter/0-`sorry`/0-`axiom` checks AND exact finite combinatorial/algebraic arithmetic lemma checks + negative mutations!).
- Write `LEAN4_WAVE3_FORMALIZATION_REPORT.md` (tagged `uncompiled_source`), `RECURSIVE_WHY_PEEL_LEAN4_WAVE3.md` (explicit operational T1–T4 sieve), resolve every defect caught by `@astra-lean4w3-audit`, confirm 3-mode byte-identical parity (`0 B` stderr, `PYCACHE=0`), freeze `SHA256SUMS.txt` + `LEAN4_WAVE3_RECEIPT.md` (`<= 20L`), and post `[FINAL_SEAL]`!
Keep all files free of internal campaign IDs, model/CLI names, em/en dashes, and `/home/` host paths (retain `openai/math` as upstream provenance).
