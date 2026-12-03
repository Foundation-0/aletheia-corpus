# Brief: `@fix-e3-polymer` — Close R1 `P1-1` (1) & `P2-1..8` (8) in `Q129-Arm3-E PolymerLean` (`arm4b_polymer_lean/`)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `AGENTS.md` Rules 3, 11, 20).

## Target & R1 Audit Report
- Target directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean/`
- Blinded R1 Report (`NEEDS-FIX`, `P0=0 | P1=1 | P2=8`): `$HOME/Projects/expedition/verification/reports/AUDIT_S261_E3_POLYMER_R1.md` (`sha256:941aebd7f4985b6fc3ea512f9d2b1ae81a4a6e1b8d853a38d5e58ec1462008ad`).
- **SEALED ANCHORS:** NEVER touch `../PREREG_Q129.md` (`6bde60c6`) or `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b`)!

## Required Remediations (Read `AUDIT_S261_E3_POLYMER_R1.md` in `<=120L` slices and close ALL 9 findings!)
1. **`P1-1` (Blocking — `PrefixAttentionBypass.lean:262-283`, witness L356-359/408, pin L226-236, oracle L2032):**
   - Eliminate the `F.sub_self` (`X - X = 0`) tautology in the `FP` conjunct of `full_mask_or_full_prefix_zero_conflict`!
   - Instead, model a **genuine non-tautological Full-Prefix (`FP`) intervention** cleanly via an explicit multi-token KV-cache / masked-prefix substitution operator (e.g., patching a prefix mask/subset `S ⊆ {1..t-1}` where `S = ∅` is `LT` single-token, `∅ ⊂ S ⊂ {1..t-1}` is partial prefix, and `S = {1..t-1}` is Full-Prefix `FP`, with the output computed as an explicit sum over prefix indices `i ∈ {1..t-1}` + self term, OR an explicit cross-model linear/affine bridge `W` acting on each prefix token `(h_i, K_i, V_i)` whose residual error vanishes **iff** BOTH the bridge matches on the prefix AND all active prefix tokens `S` with nonzero attention weight are patched!). Prove the non-trivial algebraic cancellation theorem (zero `X - X = 0` / `rfl` tautology!) + update witness, live kernel-pinned milestone type, Python oracle, and docs (`STAGE1_REPORT.md` / `README.md`) so `rd_all` and `FP` are both genuinely non-trivial and honestly described!
2. **All `8` `P2` Findings (`P2-1`..`P2-8`):**
   - Close EVERY single `P2` from `AUDIT_S261_E3_POLYMER_R1.md`:
     - Remove inert expedition literals in verifier (keep standalone copy 100% free of expedition strings/IDs!).
     - Add `float` / `Pow` bans in AST auditor (+ R5 tests).
     - Broaden syntactic vacuity checker scope (+ R5 test).
     - Close Lean lexer string/`/-` edge case (+ R5 test).
     - Fix `LICENSE` template placeholder (fill real copyright year/holder `2026 Moissanite Labs` or `Foundation-0` matching Apache-2.0 SPDX headers cleanly!).
     - Clarify standalone `STAGE1_*` regeneration note in `README.md`.
     - Replace the `0 == 0` symmetric regrouping oracle with a genuine non-trivial exact rational identity test (comparing independently computed left-hand vs right-hand nonzero rational variances!).
     - Close any remaining P2 item listed in `AUDIT_S261_E3_POLYMER_R1.md`!

## Hard Verification Gates (CPU-ONLY — ZERO GPU, ZERO `.lake`/`__pycache__`/ELF leftovers!)
1. Confirm `../PREREG_Q129.md` (`6bde60c6`) and `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b`) UNCHANGED.
2. Live `/tmp` Lean 4.36.0 `lake build` RC=0 (0 warnings, `packages=[]`), `VerifyAxioms.lean` RC=0 (100% of public decls `<= [propext, Quot.sound]`, `0` forbidden), full-env `collectAxioms` `0` forbidden/unaudited, ALL live kernel-pinned milestone types PASS.
3. `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check --test` bit-identical PASS + isolated `/tmp` standalone copy run (`--standalone --generate/--check --test` RC=0, `0` internal IDs, `--require-expedition-anchors` RC=2, `--static-lean --check` RC=1, `audit-check` PASS).
4. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean --scripts verify_polymer_lean.py --lean-audit --allow-project-import PolymerLean --strict-ancestors --safety-scan --include-host-hygiene` -> MUST PASS (`0` findings).
5. Clean `/tmp` dirs; update `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, append `AUDIT_LOG.md`.
6. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with decl count, all `9/9` R1 findings closed, `3x -I` hash, standalone PASS, `audit-check PASS`, SHAs) + `swarm_wait` in the same final turn.
