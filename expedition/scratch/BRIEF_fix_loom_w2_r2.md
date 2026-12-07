# Mission: Close ALL `8/8` R2 Audit Findings (`P1=1, P2=7`) in `EXP-HALO-LOOM-CREATIVE-PRIME` at `$0.00` Extra Cloud Spend

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (bounded read `<=120L`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HALO_LOOM_W2_R2.md` (bounded slices `<=120L`) and close **EVERY SINGLE ONE** of `P1-1` + `P2-1..7` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/halo_loom_creative_prime/` cleanly, honestly, and at **`$0.00` Modal/Baseten spend** (preserve ALL `9/9` frozen raw H200/Baseten/PREREG receipts verbatim!).

## Exact Closure Requirements
1. **Blocking `P1-1` (Per-Layer `L20` vs 4-Layer Mean `XT-12` Gate Honesty):**
   - Inspect `verify_halo_loom_w2.py:605-650` and the raw live 4L H200 `XT-12` receipts.
   - NEVER label `live_h200_4layer_verdict` unconditionally `PASS` based solely on 4-layer means when individual benign Layer 20 (`L20`) fails `signed_cone_cos` (`-0.086874 / -0.099344 < 0.15`) and `alpha_sub2` (`0.264231 / 0.331512 < 0.40`)!
   - Compute and expose BOTH metrics explicitly in `verify_halo_loom_w2.py`, `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md`:
     - `live_h200_4layer_mean_admit`: `2/2` benign admit, `3/3` real adv rejected (`mean_4layer_verdict="PASS_MEAN_AGGREGATE_ONLY"`),
     - `live_h200_4layer_per_layer_all_admit`: `False` (explicitly naming benign `L20` `signed_cone_cos=-0.086874/-0.099344 < 0.15` and `alpha_sub2=0.264231/0.331512 < 0.40`!),
     - Update `STAGE1_REPORT.md` so the `16x32` handoff failure is NOT framed as compression-only (explicitly noting that benign `L20` already showed negative `signed_cone_cos` pre-compression!).
   - Add an R5 negative control proving that per-layer failure cannot silently flip `per_layer_all_admit` to `True`!
2. **All `7` P2 Findings (`P2-1..7` — verify every single item in `AUDIT_HALO_LOOM_W2_R2.md`):**
   - Track `⦃⦄` double-curly binder brackets cleanly in `loom_gate_v2.py:622` depth counter.
   - Check unrounded `GL(16)` drift honestly (do NOT dilute `1e-10` tolerance via `round(..., 6)` mean aggregation — explicitly state frozen-receipt rounding precision if raw receipt is rounded to 6 decimals, and check exact unrounded offline oracle separately!).
   - Explicitly document `tau_edge` unused & `z_r42` omitted in frozen live H200 receipts.
   - Fix `hash(mode)` salted-seed nondeterminism in `modal_creative_prime_h200.py:1291` (`hashlib.sha256` deterministic seed for future runs, noting frozen run seed provenance honestly).
   - Enforce strict JSON (`object_pairs_hook` dup-key reject + `allow_nan=False`) AND ancestor `O_DIRECTORY|O_NOFOLLOW` walk in `halo_env/` & `truss_model/`.
   - Remove hardcoded `5.0` SLA / NVML pad assumptions, dead code, and clarify/fix `even_sq_mod_1` naming note cleanly.
3. **Full Re-Verification (`$0` Cloud, `0` Local GPU):**
   - Re-run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical on `--check`, `--r5-only`, `--skip-baseten` (`rc=1`), and all unit tests.
   - Re-run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate --guards require` (`100.0%`, `0` survivors!).
   - Re-run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/halo_loom_creative_prime --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`, `0` findings!).
   - Regenerate `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100% OK`).

## Hard Rules
- **ZERO Modal/Baseten calls ($0.00 spend), ZERO local GPU, ZERO Claude, ZERO edits to frozen raw H200/Baseten/PREREG receipts.**
- Keep context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, `8/8` closure status, `per_layer_all_admit` vs `mean_4layer` status, R5/mutate/3x-I/audit-check status, `SHA256SUMS` hash) AND `swarm_wait` in the same turn.
