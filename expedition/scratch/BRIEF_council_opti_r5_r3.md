# Worker Brief: `council-opti-r5-r3` (3rd-Architecture Blinded External R3 Audit of `Foundation-0/wc-opti@7d388dc28e32` `round_05/`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Follow `SOP-11` + `H4` (ZERO Claude!). Note PI explicit clearance (`2026-12-03 14:44 CST`): `wc-opti` is private for competition only (zero secrets/privacy risk once scrubbed) — **CLEARED for `hermes` `tencent/hy4`**! Clean neutral prompt with ZERO model/vendor/tier/CLI names or internal IDs!

## Target
- Repo: `$HOME/Projects/wc-opti` (`Foundation-0/wc-opti`)
- Commit to verify: **`7d388dc28e32639b7cc6850ea420f6f829b9086b`** (`round_05/` + `README.md` + `experiments/INDEX.md` — closes `R2 P1-1` + `P2-1/2/3/4/6/8/10`)
- External CLI lane (3rd distinct model family after R1 `deepseek-v4-pro` and R2 `qwen4-max`!):
  - Read `$HOME/Projects/expedition/scratch/HERMES_HY4_RECIPE.md` and run **`hermes` (`tencent/hy4`)** via `scripts/ext_worker_run.py` (`--safe-mode`, timeout `900s`, `$0` cloud credits; fallback `commandcode/deepseek-v4-pro` ONLY if `hermes` errors!).

## Audit Protocol (Zero-Trust Full R3 Verification)
1. Confirm `$HOME/Projects/wc-opti` `HEAD` is `7d388dc28e32639b7cc6850ea420f6f829b9086b` and `git diff 711ccc1eb5df 7d388dc28e32639b7cc6850ea420f6f829b9086b -- round_01 round_02 round_03 round_04 round_05/PREREGISTRATION.md round_05/round5_modal_raw.json` is strictly EMPTY (`DIFF_IMMUTABLE=0`)!
2. Create an isolated read-only snapshot under `$HOME/.cache/aletheia-snaps/wc_opti_r05_audit/r3/` (`PYTHONDONTWRITEBYTECODE=1`, `chmod -R a-w`) containing `round_05/`, `README.md`, and `experiments/INDEX.md`.
3. Independently verify deterministic gates: `3x -I -B` bit-identical, `235/235` `aletheia mutate` (`100%`), `50/50` R5, `pytest`, `audit-check` `0`.
4. Run adversarial zero-trust R3 audit via `scripts/ext_worker_run.py` (`hermes` `tencent/hy4`) verifying complete closure of `R2 P1-1` (`README.md:41` & `experiments/INDEX.md:5` `-7.8%..-44.2% all-27; D^*+U_64 -12.4%..-44.2%` + tamper enforcement in `verify.py` & `test_round5.py`) + `P2` closures + zero regressions across Arm A/B/C/JSON/docs.
   - Classify EVERY finding strictly as `P0`, `P1`, or `P2`. Verdict = `PASS` iff `P0 == 0 and P1 == 0`.
5. Clean up snapshot (`chmod -R u+w` + `rm -rf` + `rmdir` `$HOME/.cache/aletheia-snaps/wc_opti_r05_audit`).
6. Write full report (with CLI/model provenance inside report ONLY) to:
   `$HOME/Projects/expedition/verification/reports/AUDIT_WC_OPTI_R05_R3.md`
7. Run `audit-check --safety-scan` on `AUDIT_WC_OPTI_R05_R3.md` (`0` findings, `0` host paths, `0` secrets).
8. **If R3 Verdict == `PASS` (`0 P0 | 0 P1`):** post a concise 5–7L **`[BLINDED PASS]`** upgrade comment on `Foundation-0/wc-opti#2` referencing commit `7d388dc28e32`, `3`-architecture convergence (R1/R2/R3), `235/235` mutate, `50/50` R5, `DIFF_IMMUTABLE=0`, and report SHA-256 (ZERO internal IDs/host paths/secrets!).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: verdict (`PASS`/`FAIL`), `P0|P1|P2` counts, CLI/model used, deterministic parity, `SNAP_GONE=1`, `wc-opti#2` comment URL (if `PASS`), and `AUDIT_WC_OPTI_R05_R3.md` SHA-256. End final turn with `post_message` + `swarm_wait`.
