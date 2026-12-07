# Brief: `@g0-e3-polymer-lean` — Formalize `Q129-Arm3-E / E3` Pure-`Init` Lean 4.36.0 Polymer Theorem Pack

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `AGENTS.md` Rules 3, 5, 11, 20).

## Mission & Blueprint
- Read the `E3` Lean specification from `$HOME/Projects/expedition/scratch/SIMPLEX_POLYMERIZATION_BLUEPRINT.md` (`<=120L` slices around `E3` / `NonergodicBeliefSimplex` / `AffineBiasCollapse` / `PrefixAttentionBypass` / `PeriodicHarmonicQuantizationWarp`).
- Build a clean, standalone Pure-`Init` Lean 4.36.0 package (`0` Mathlib, `packages = []`, Apache-2.0 / MIT clean headers) inside:
  `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean/`
- **CRITICAL SEALED-ANCHOR GUARD:** NEVER touch `../PREREG_Q129.md` (`6bde60c6`), `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b`), or `arm1..arm4_gl_gauge_theory/`!

## Required 4 Pure-`Init` Lean 4.36.0 Modules (Zero Overlap with `Arm 4` `GLGaugeTheory`!)
1. **`NonergodicBeliefSimplex.lean`**: Exact rational probability simplex & stochastic transition operators (`RatQ` or exact `Int`/`Rat` pairs — zero `Float`), non-ergodic invariant simplex faces/components, exact coordinate-to-forecast linear reparametrization `r = w - c` / mixture variance shift identity (`Var_total = Var_between + Var_within` showing exact variance redistribution under regrouping `c -> r`!).
2. **`AffineBiasCollapse.lean`**: Exact algebraic obstruction of ReLU/TopK sparse-autoencoder `b_dec` centering + thresholding on continuous/curved manifolds (exact dead-zone threshold theorem: non-zero curved points mapped to `0` under affine bias shift + non-canonical bimodal chart splitting vs exact unbiased projection preservation).
3. **`PrefixAttentionBypass.lean`**: Exact formalization of the autoregressive prefix-KV non-Markovian patching wall! Model a two-token/multi-token causal attention block with cached `(K_{1:t-1}, V_{1:t-1})` vs last-token residual `h_t`, proving:
   - Single-token patching (`h_t -> h_t'` with unpatched `K_{1:t-1}, V_{1:t-1}`) strictly fails to match the target state whenever unpatched prefix attention weight is nonzero (conflict residual lower bound > 0!),
   - Full-Prefix / `rd_all` intervention (`(h_t, K_{1:t-1}, V_{1:t-1}) -> (h_t', K'_{1:t-1}, V'_{1:t-1})`) achieves exact `0`-conflict equivalence!
4. **`PeriodicHarmonicQuantizationWarp.lean`**: Exact discrete periodic `P=8/4/2` harmonic basis (`Z_8` / `Z_4` / `Z_2` exact rational/integer characters, Parseval identity) and exact quantization warp bounds: uniform grid quantization preserves exact symmetry on dyadic lattices while non-aligned scale/zero-point rounding introduces exact non-zero cross-harmonic leakage (`P=8 -> P=4/2` distortion witness + exact upper/lower error bounds).

## Hard Verifier & Lean 4.36.0 Engineering Gates (Bake In ALL Lessons from `Arm 4` R3 & `S263` R2!)
- Lean 4.36.0 (`packages = []`, `0` Mathlib, `lake build` RC=0 with `0` warnings, `VerifyAxioms.lean` RC=0 covering 100% of public declarations + live `/tmp` `CoreM`/`Lean.collectAxioms` full-env audit `0` forbidden: `<= [propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`native_decide`/`ofReduceBool`/`trustCompiler`).
- Build `verify_polymer_lean.py` (exact `int`/`Fraction` 0-float!) with:
  - `--standalone` AND `--expedition` `anchor_mode` (`--require-expedition-anchors` fail-closed, `--static-lean --check` RC=1, `--check` exits nonzero on `overall_pass=false`).
  - Full AST ban (`eval`/`exec`/`sys.modules`/`ast.Div`/`math`/etc.), full Lean lexer (`interp_stack` `s!"{...}"`, nested comments, bans `open`/`partial`/`scoped`/`local`/`mutual`/`variable`/`include`/`Classical`/unlisted `instance`/`#check`), `O_NOFOLLOW` + `fstat` + `try/finally` `dirfd` close, strict JSON (`pass is True`, no `NaN`/`bool`-as-`int`), and `>=20` R5 scientific + negative/tamper controls!
  - Isolated `/tmp` standalone copy test (`--standalone --check --test` RC=0, `0` internal IDs in standalone files!).
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check --test` bit-identical PASS!
- Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean --scripts verify_polymer_lean.py --lean-audit --allow-project-import PolymerLean --strict-ancestors --safety-scan --include-host-hygiene` -> MUST PASS (`0` findings).
- Zero `.lake`/`__pycache__`/ELF/`/tmp` leftovers; append `verification/AUDIT_LOG.md`; close via `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with decl count, module SHAs, `3x -I` hash, standalone PASS, `audit-check PASS`) + `swarm_wait`.
