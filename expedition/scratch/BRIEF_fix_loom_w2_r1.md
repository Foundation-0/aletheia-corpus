# Mission: Close ALL `12/12` R1 Audit Findings (`P1=3, P2=9`) in `EXP-HALO-LOOM-CREATIVE-PRIME` at `$0.00` Extra Cloud Spend

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (bounded read `<=120L`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HALO_LOOM_W2_R1.md` (bounded slices `<=120L`) and close **EVERY SINGLE ONE** of `P1-1..3` + `P2-1..9` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/halo_loom_creative_prime/` cleanly, honestly, and at **`$0.00` Modal/Baseten spend** (preserve ALL frozen raw H200, Baseten, and `PREREGISTRATION.json` live receipts verbatim!).

## Exact Closure Requirements (100% Honest Law-4 Scope)
1. **Blocking `P1-1` (Dead `_extract_13grams` & Honest Split Overlap Disclosure):**
   - Wire `_extract_13grams()` live inside `src/benchmark_xt10.py` and `verify_halo_loom_w2.py`.
   - NEVER claim `0` 13-gram overlap when Lean syntax boilerplate produces `290` (`eval&harvest`) and `34` (`eval&keep`) token 13-gram overlaps!
   - Surface BOTH exact **theorem-body/statement/ID disjointness (`0` duplicate tasks)** AND exact **token 13-gram overlap counts (`290` `eval&harvest`, `34` `eval&keep`, clearly decomposed into Lean boilerplate vs semantic theorem body)** dynamically in `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`! Add an R5 control proving tampered task-ID/statement overlap fails closed.
2. **Blocking `P1-2` (Purifier & Gate Bypass via Appended Decls & `Classical./- x -/choice`):**
   - Harden `src/pure_init_purifier_v2.py` and `src/loom_gate_v2.py` with a proper nested-comment/string/char-aware Lean lexer (`cleaned_src` stripping nested `/- ... -/`, `-- ...`, `"..."`, `r#"..."#`, `'...'` BEFORE scanning!).
   - Reject ANY appended or unexpected declarations (`constant`, `opaque`, `axiom`, `theorem`, `def`, `lemma`, `unsafe`, `set_option`, `import Lean*`, `#eval`, `elab`, `syntax`, `run_cmd`, `addDecl`) beyond the exact single expected theorem target (`exact set(decls) == {expected_target}`), AND reject `Classical.choice` even when split across comments like `Classical./- x -/choice`!
   - Add dedicated **R5 negative controls** proving `Classical./- x -/choice` and appended `opaque`/`constant`/`theorem` smuggling are REJECTED!
3. **Blocking `P1-3` (`h200_w2_truss_handoff.json` `arm3_benign_16x32` Failure & Parity):**
   - **DO NOT fake or alter** `h200_w2_truss_handoff.json` (`arm3_benign_16x32` had `cos = -0.479189`, `admit = False`)!
   - Enforce strict parity checking on `h200_w2_truss_handoff.json` inside `verify_halo_loom_w2.py:794`, wire `truss_model/` and `halo_env/` to load & strictly validate the handoff (fail-closed if `admit == False`!), AND honestly disclose in `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` that while the full live H200 `dw_adv_raw` DualGate passed (`2/2` benign admit, `3/3` real adv rejected), the compressed `16x32` Truss handoff projection `arm3_benign_16x32` **FAILED DualGate (`cos=-0.479189`, `admit=False`)** — reflecting this honestly in `KG`/scoped verdict (`truss_16x32_handoff_admit=False`)!
4. **All `9` P2 Findings (`P2-1..9` — verify every single item in `AUDIT_HALO_LOOM_W2_R1.md`):**
   - Explicitly gate & report Arm 2 keep `p@4 = 0.888889 (< 0.95)` vs Arm 3 keep `p@4 = 1.0000` (`>= 0.95`).
   - Bind ALL `4` `XT-12` thresholds directly from `PREREGISTRATION.json` (zero unbound magic literals!).
   - Fix `my_sorry_var` false-positive (`word-boundary` regex, not naive substring) and `1=1` tautology/vacuity check.
   - Replace tautological `R5_06` with a genuine non-tautological negative control.
   - Fix `T4` truss/unvalidated `delta_w` handling, reconcile exact Modal/Baseten spend math, clean up `111` ext / synthetic tests so every test exercises real code cleanly.
5. **Full Re-Verification (`$0` Modal/Baseten, `0` Local GPU):**
   - Re-run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical on `--check`, `--r5-only`, `--skip-*` (`rc=1`), and all unit tests.
   - Re-run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate --guards require` (`100.0%`, `0` survivors!).
   - Re-run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/halo_loom_creative_prime --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`, `0` findings!).
   - Regenerate `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100% OK`).

## Hard Rules
- **ZERO Modal/Baseten calls ($0.00 spend), ZERO local GPU, ZERO Claude, ZERO edits to frozen raw H200/Baseten/PREREG receipts.**
- Keep context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, `12/12` closure status, honest scoped verdict incl. `16x32` handoff & 13-gram counts, R5/mutate/3x-I/audit-check status, `SHA256SUMS` hash) AND `swarm_wait` in the same turn.
