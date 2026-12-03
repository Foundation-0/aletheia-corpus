# Brief: fix-wc-opti-r4-r1 (Close ALL 3/3 P1 + 6/6 P2 in `Foundation-0/wc-opti` Round 04)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## Scope & Target
Read `$HOME/Projects/expedition/verification/reports/AUDIT_WC_OPTI_R04_R1.md` (`<=120L` slices via `rg -n`) and close **EVERY SINGLE FINDING** (**ALL `3/3` P1 and ALL `6/6` P2**) in `$HOME/Projects/wc-opti/experiments/round_04_h4had16_bw16_nvfp4/` (plus `experiments/INDEX.md` / `README.md` if any numbers/notes sync) with ZERO edits to `PREREGISTRATION.md`, `modal_raw.json` raw H200 measurements, or `experiments/round_01..03/`! Verify `isPrivate == true` on `Foundation-0/wc-opti`.

Specifically ensure:
- **P1-1 (`G3` exact preregistered `<= 1e-5` enforcement & honest disclosure):** Restore exact `<= 1e-5` FP32 check in `verify.py` (and `modal_round4_h200.py` + `test_round4.py`) matching `PREREGISTRATION.md`, honestly disclose in `REPORT.md` & `results.json` that `G3` failed on BOTH `0.870x` speedup AND `max_abs_err = 0.015526 > 1e-5` (exact Triton BF16-accumulator vs FP32 cuBLAS discrepancy), and add R5 negative control verifying `verify.py` rejects `> 1e-5`!
- **P1-2 (Arm B `paired_z` & `Q_16` rederivation):** Re-derive `paired_z`, `Q_16` rel-err, and broken-fraction checks from `modal_raw.json` / summary sufficient statistics inside `verify_arm_b` (and if per-block raw arrays are outside `modal_raw.json`, rederive from stored `sum`/`sum_sq`/`n` or explicitly verify every derivable identity + add R5 negative controls & honest scope disclosure matching `AUDIT_WC_OPTI_R04_R1.md`!).
- **P1-3 (Complete `verify_report_parity`):** Extend `verify_report_parity` in `verify.py` to check ALL columns in Tables `0..6` (including `G1` cov, `G5` `|ΔSQNR|`/`|Δrel|`, and prose numbers!) and fix the `-0.047..-0.093` vs `-0.042..-0.108 dB` prose mismatch!
- **ALL `6/6` P2s:** Close every single P2 in `AUDIT_WC_OPTI_R04_R1.md` (`NVFP4_g16` prose, `700.6` vs `32 MiB` teardown wording, Arm C `2048/1024` & Arm A RT clarity, `4B/2B` `GB/s` formula note, `-0.0` + standalone `rederive_kill_gates`, `REPORT:164` `[:8]` SHA formatting).

## Re-Verification Gates (All Mandatory!)
1. Verify `0` diff lines on `PREREGISTRATION.md`, `modal_raw.json`, and `experiments/round_01..03/`.
2. `3x -I -B` bit-identical on `verify.py` & `test_round4.py` (`r4=2/2`, single-thread BLAS, RSS/wall to `stderr`, `0` bare `assert`s, strict JSON `type(x) is int`) + `--cpu-selftest` + `22` repo pytest PASS.
3. `aletheia mutate --max-mutants 0` **`100.0%` kill rate** on `verify.py`.
4. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-opti/experiments/round_04_h4had16_bw16_nvfp4" --safety-scan --include-host-hygiene --prereg-check` **`PASS (0 findings)`**, `WEIGHTS=0`.
5. Commit & push `Foundation-0/wc-opti` (`git -C "$HOME/Projects/wc-opti" push origin main` standalone per SOP-20), write receipt `$HOME/Projects/expedition/scratch/FIX_WC_OPTI_R04_RECEIPT.md` + SHA-256.

## Done Contract
Zero local GPU, bounded RAM (`nice -n 10`). Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, commit SHA, `3/3 P1 + 6/6 P2` closure map, `mutate --max-mutants 0` + `3x -I` + `audit-check` receipts, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
