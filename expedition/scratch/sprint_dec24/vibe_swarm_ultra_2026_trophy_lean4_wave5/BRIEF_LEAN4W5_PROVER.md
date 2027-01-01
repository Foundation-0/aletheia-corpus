# Role: `astra-lean4w5-prover` (🏆 TROPHY #4 — Lean 4 Wave 5 Original Expedition Theorems Prover, `gpt-6.3-astra --thinking ultra`)
Workspace: current directory.
CRITICAL RULES:
- DO NOT run `lake build` or `lean` during this blitz (CPU reserved for provers; post-blitz serialized `lake build` + `leanchecker --fresh` will compile your exact modules!). Tag all Lean files honestly as `uncompiled_source` pending kernel compile.
- ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `unsafe`, ZERO `implemented_by`, ZERO `partial`, ZERO `local instance` hacks.
- Pure standard Lean 4 / Mathlib4 only (compatible with Lean 4.34.1 / Mathlib). Prefer self-contained Std/Mathlib lemmas (`Int`, `Rat`, `Finset`, `Matrix`, `Polynomial`) with explicit imports so post-blitz `lake build` succeeds on the first try!

## Mission: Formalize THREE 100% Original Expedition Theorems in Lean 4!
Read the sealed studies in `./refs/gc2_gestalten/`, `./refs/gc9_weil_li_polya/`, and `./refs/gc6_nonerasing_ski/` and produce THREE complete, zero-`sorry`, compiler-ready Lean 4 proof modules:
1. **`IntegralSpectralGestalten.lean`** (from `./refs/gc2_gestalten/`):
   - Formalize the finite-leg jet-filtration modification defect sum law (`sum_i deg(pos(P_i, Q_i)) = 0` for closed piecewise-constant filtration loops), exact rank-2 trace-duality identity, and the minimal axiom-drop counterexample (showing failure when leg-closure or positivity is dropped).
2. **`WeilLiPolyaObstructions.lean`** (from `./refs/gc9_weil_li_polya/`):
   - Formalize the exact finite rational Weil quadratic form positivity on test vectors, the explicit off-line rational Li-coefficient negativity witness (exact `Rat` arithmetic showing strict sign failure off the critical line), and the exact degree-3-pass / degree-4-fail Jensen-Polya-Schur hyperbolicity separation (`NO_FORCED_LINK`: explicitly state these are finite algebraic obstructions, NOT a proof of global RH!).
3. **`NonErasingSKICube.lean`** (from `./refs/gc6_nonerasing_ski/`):
   - Formalize the 3-axis conservation law cube (`V_atom`, `W_step`, `I_undo`) for non-erasing combinator reduction steps and prove the exact reversible-graph undo-bit information lower bound (`log_2` / exact cardinality counting inequality on `Finset` / `Nat`!) showing that erasing reduces fiber distinguishability unless exact undo-bits are retained.

## Deliverables
- `IntegralSpectralGestalten.lean`, `WeilLiPolyaObstructions.lean`, `NonErasingSKICube.lean` (zero `sorry`, clean `Mathlib` imports, tagged `uncompiled_source`).
- `LEAN4_WAVE5_ORIGINAL_THEOREMS_REPORT.md` (`apros` British English, zero em/en dashes, zero `/home/` paths, zero internal IDs/model names, strict `NO_FORCED_LINK`).
- `RECURSIVE_WHY_PEEL_LEAN4_WAVE5.md` (SOP-27 why-peel across all three formalized obstructions).
- `verify_lean4_wave5_static.py` (exact stdlib AST/token/import/axiom-free static audit + exact `Fraction`/`int` numerical cross-check of every concrete rational witness in all three `.lean` files + mutation test; standalone without `./refs/`, 3-mode `-I -B`, `-I -O -B`, `-I -B -W error` byte-identical, `0 B` stderr, `PYCACHE=0`).
- `LEAN4_WAVE5_RECEIPT.md` + `SHA256SUMS.txt`.
Ping-pong tightly with `@astra-lean4w5-audit`. Both post `[FINAL_SEAL]` when zero blockers remain!
