# Worker Brief: `u1-sgq4-v2c-modal` — PI-Greenlit Live Modal H200 Execution of `U-1` (`EXP-SGQ4-V2C`)

## Profile & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`.
- **STRICT `H4` (`0` Claude):** RLVR / `Dr.GRPO` / `MOPD` — ZERO Claude CLIs/models.
- **CONCURRENT MODAL WORKERS:** Sibling workers (`halo-modal-v2-run`, `u3-gemma12b-modal`) are running separate Modal apps concurrently! Use ONLY your own unique Modal app name (`sgq4-v2c-dec08`) and NEVER stop or kill other workers' Modal apps — ONLY verify `sgq4-v2c-dec08` terminates cleanly when done!
- **HARD SPEND CAP:** **`$8.00`** strictly enforced (`--max-budget-usd 8.0`, est `$4.17` GPU / `$6.34` all-in). Abort cleanly before exceeding `$8.00`!
- **LOCAL RAM GUARD:** Lightweight Modal launcher only (`< 500 MiB` local RAM, `0` local GPU/model loads, `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__`).

## Mission (`U-1`, `#1` Queue Item, Preregistered `609ceffff10f`)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sgq4_v2c/` (`PREREG_SGQ4_V2C.json` `4ba681bb0283`, `prereg_bundle_sha256: 609ceffff10f`, `SHA256SUMS` `7/7 OK`) and `scratch/FINDINGS_U1_AND_PR_DRAIN_DEC08.md`.
2. Verify `SHA256SUMS` before launch, then execute the live Modal H200 `EXP-SGQ4-V2C` run (`Asymmetric-Clip Dr.GRPO` $A_{\mathrm{safe}}=\min(0, r-\bar{r})$ for $r\le 0$ + `10%/5%` epoch anchor filter + Cascade-2 dense specialist MOPD + `DetReduce-TSD`), capturing:
   - Exact `Pass@8`, `Pass@1`, `8/8` count out of `200`, `distinct` solved count, `tampered` count (`<= 15`), `1-mode` collapse rate, zero-pass advantage inversion count (`0`), exact comparison vs `B4` (`Pass@8 = 61.0%`) and `V2B-2`.
   - Real NVML power/energy telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_wh_run`) and exact Modal wall time + USD spend.
   - Lean verification (`leanchecker --fresh RC=0`) on generated/held-out theorems if part of the eval pipeline!
3. Evaluate strictly against preregistered kill gates (`Pass@8 >= 63.0%` `> B4 61.0%`, `8/8 >= 48/200`, `tampered <= 15`, `leanchecker --fresh RC=0`):
   - Report **honest Law-4 verdict** (`PROMOTE_V2C` vs `PARTIAL` vs `FALSIFIED / FAIL_CLOSED` + minimal diagnosis if any gate fails — zero fudging!).
   - Persist exact JSON receipt under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sgq4_v2c/RESULTS_SGQ4_V2C_MODAL_DEC08.json` (`0` weights in `expedition/`! Checkpoints stay on Modal volume / `$HOME/hf-releases/` only!).
4. Verify `sgq4-v2c-dec08` stopped cleanly, run `aletheia audit-check` PASS (`0` secrets/host paths/pycache).
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_U1_SGQ4_V2C_MODAL_DEC08.md` (`<=30L`: exact metrics vs `B4`/`V2B-2`, kill-gate table, NVML & Modal USD cost, verdict, `sha256`), post `[done]` (`<=8L`, `<=1,500 B`) + `swarm_wait` in the same final turn.
