# Worker Brief: `council-opti-r5-r2` (Cross-Architecture Blinded External R2 Audit of `Foundation-0/wc-opti@f1cd2ba34d5a` `round_05/`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Follow `SOP-11` + `H4` + Subscriptions-First policy (ZERO Claude on quant/RL/inference; ZERO non-ZDR `:free` endpoints on private `wc-opti`!). Clean neutral prompt with ZERO model/vendor/tier/CLI names or internal IDs!

## Target
- Repo: `$HOME/Projects/wc-opti` (`Foundation-0/wc-opti`, `isPrivate=true`)
- Commit to verify: **`f1cd2ba34d5a`** (`round_05/` — R1 fix commit closing `4/4 P1 + 5/5 P2` from `AUDIT_WC_OPTI_R05_R1.md`)
- External CLI lane (cross-architecture vs R1's `deepseek-v4-pro`):
  1. Check if `$HOME/Projects/expedition/scratch/HERMES_HY4_RECIPE.md` exists and confirms paid/ZDR-safe **Hermes `tencent/hy4`** — if YES (ZDR-safe for private code), run **`hermes` (`tencent/hy4`)** via `scripts/ext_worker_run.py`!
  2. Otherwise run **`qwen` CLI with `qwen4-max`** (native `qwen` CLI ONLY, `<=500L` slices, `--max-session-turns 36..48 --max-wall-time 600..1200s`, NEVER `opencode`!).

## Audit Protocol (Zero-Trust Full R2 Re-Audit)
1. Confirm `$HOME/Projects/wc-opti` `HEAD` is `f1cd2ba34d5a` and `git diff 711ccc1eb5df f1cd2ba34d5a -- round_01 round_02 round_03 round_04 round_05/PREREGISTRATION.md round_05/modal_raw round_05/round5_modal_raw.json` is strictly EMPTY!
2. Create an isolated read-only snapshot under `$HOME/.cache/aletheia-snaps/wc_opti_r05_audit/r2/` (`PYTHONDONTWRITEBYTECODE=1`, `chmod -R a-w`) containing `round_05/` PLUS top-level `INDEX.md` and `README.md` (so R2 verifies P1-3 cross-doc parity directly!).
3. Independently run deterministic checks (`3x -I -B`, `mutate 214/214`, `pytest`, `audit-check --safety-scan`).
4. Run full adversarial zero-trust R2 audit via `scripts/ext_worker_run.py` verifying:
   - Complete closure of every R1 finding (`P1-1..4`, `P2-1..5`) AND checking for any newly introduced defects or regressions in `verify.py`, `ROUND_05_REPORT.md`, `INDEX.md`, `README.md`, `tests/`.
   - Exact Arm A (`D^*` `27/27`, true `-12.4%..-44.2%` / `-7.8%..-44.2%`, `G2` honest `FALSIFIED`), Arm B (`189` per-projection cross-check vs `arm_a`, `L2_gate_proj 43.62 dB`), Arm C (`GSR-64`/`Block-H16` baseline labeling, `6/6` FP32 `<=1.91e-6`, `ABBABAAB` geomean, `32/32` NVML + `SW_POWER_CAP=0x4` disclosure), strict JSON, R5 `39/39`, `0` leaks.
   - Classify EVERY finding as `P0`, `P1`, or `P2`. Verdict = `PASS` iff `P0 == 0 and P1 == 0`.
5. Clean up snapshot (`chmod -R u+w` + `rm -rf` + `rmdir` `$HOME/.cache/aletheia-snaps/wc_opti_r05_audit`).
6. Write full report (with CLI/model provenance inside the report ONLY) to:
   `$HOME/Projects/expedition/verification/reports/AUDIT_WC_OPTI_R05_R2.md`
7. Run `audit-check --safety-scan` on `AUDIT_WC_OPTI_R05_R2.md` (`0` findings, `0` host paths, `0` secrets).
8. **If R2 Verdict == `PASS` (`0 P0 | 0 P1`):** post a concise 5–7L **`[BLINDED PASS]`** upgrade comment on `Foundation-0/wc-opti#2` referencing commit `f1cd2ba34d5a`, `4/4 P1 + 5/5 P2` closed, `214/214` mutate, `39/39` R5, `DIFF_IMMUTABLE=0`, and report SHA-256 (ZERO internal IDs/host paths/secrets!).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: verdict (`PASS`/`FAIL`), `P0|P1|P2` counts, CLI/model used, deterministic check parity, `SNAP_GONE=1`, `wc-opti#2` comment URL (if `PASS`), and `AUDIT_WC_OPTI_R05_R2.md` SHA-256. End final turn with `post_message` + `swarm_wait`.
