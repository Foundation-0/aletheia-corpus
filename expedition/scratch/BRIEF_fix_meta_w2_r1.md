# Mission: Close ALL `12/12` R1 Audit Findings (`P1=1, P2=11`) in `EXP-META-SAM31-FIREWALL-SCALE` at `$0.00` Extra API Spend

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (bounded read `<=120L`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_META_FIREWALL_SCALE_R1.md` (`96L`, single bounded read) and close **EVERY SINGLE ONE** of `P1-1` + `P2-1..11` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/meta_sam31_firewall_scale/` cleanly, honestly, and at **`$0.00` additional Meta API calls** (preserve ALL `32` live API shards & `3,194` live call receipts verbatim!).

## Exact Closure Requirements
1. **Blocking `P1-1` (`w04` Descartes `png_sha256` Content Leakage Across `train`/`eval`):**
   - **DO NOT touch, delete, or re-run** the frozen `32` live API shards (`$5.67422155` exact!).
   - Fix the `ft-meta` split assignment deterministically by **grouping scenes by `png_sha256`** before splitting `train`/`eval`, so all `4` colliding `w04` Descartes PNGs (`sha256:115732d9...`) reside strictly in ONE split (`train`), guaranteeing **`0` `scene_id` overlap AND `0` `png_sha256` content overlap** across ALL SFT/DPO/GRPO `train`/`eval` splits!
   - Harden `verify_split_disjointness()` inside `verify_meta_firewall_scale.py` to verify BOTH `scene_id` AND `png_sha256` AND canonical `(prompt, target)` disjointness dynamically (never hardcode `overlap=0`!), and add an R5 negative control proving that a colliding `png_sha256` across `train`/`eval` FAILS verification!
   - Fix `_render_w04_descartes_packing()` so future renders actually incorporate `bends` cleanly (producing distinct circles/hashes for distinct curvature tuples, with a unit test!), while **honestly documenting** in `STAGE1_REPORT.md` that the frozen `604`-scene live shard contained `600` unique PNGs (`4` W04 Descartes scenes rendered with `fold_n=6` only, now grouped strictly into `train` so `eval` has `0` content leakage!).
2. **All `11` P2 Findings (`P2-1..11` — check exact lines in `AUDIT_META_FIREWALL_SCALE_R1.md`):**
   - Full parent-dir `O_DIRECTORY|O_NOFOLLOW` walk + `fstat` (not leaf-only `O_NOFOLLOW`).
   - Scope/document or harden SYM-2P hash & Warp HMAC key handling cleanly (zero hardcoded secret claim; explicit domain separation / env-or-session key parameter with clear public-test-fixture boundary).
   - Remove bogus `else=0.0` fallback in `exact_q` helper (fail closed on invalid input!).
   - Harden `R5_12` so it exercises real failure without silent fallback.
   - Harden scorer against Unicode NFKC / homoglyph / substring-boundary traps.
   - Fix `fold_compatible` edge-case check, export docstring count (`436/54` vs `438/52` — match exact post-fix split counts!), explicitly disclose the `450` incomplete live responses kept verbatim in `STAGE1_REPORT.md`, remove literal `overlap=0`, and use strict JSON parsing (`object_pairs_hook` + `allow_nan=False`) in the HALO `EnvironmentBase` harness.
3. **Full Re-Verification (`$0` API, `0` GPU):**
   - Re-run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_meta_firewall_scale.py` and `test_*.py` (bit-identical output!).
   - Re-run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate --guards require` on BOTH `firewall_core.py` and `verify_meta_firewall_scale.py` (`100.0%`, `0` survivors!).
   - Re-run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/meta_sam31_firewall_scale --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`, `0` findings!).
   - Regenerate `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100% OK`).

## Hard Rules
- **ZERO Meta API calls ($0.00 additional spend), ZERO GPU, ZERO Claude, ZERO edits to raw live API shards.**
- Keep context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, `12/12` closure status, new exact train/eval counts + `0` `png_sha256` overlap, `3x -I` + mutate + `audit-check` status, `SHA256SUMS` hash) AND `swarm_wait` in the same turn.
