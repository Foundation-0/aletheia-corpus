# ASTRA-38-GPU Final Packaging, Audit & Report Completion Pass

You are resuming in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra38_gpu_precast_pareto_64k/` immediately after the prior run hit its 45-minute wall-clock timeout right after finishing all GPU runs (`serving_*`, `profileops_all`, `sensitivity_all`, etc. already captured in `raw/` with clean teardown).

## Goal (Finish Quickly — Target < 10 Minutes, Do NOT Re-Run Already Completed GPU Experiments!)
1. Inspect what is already completed in `raw/` and the workspace (`publication.py`, `chart.py`, `run_r4.py`, `verify_astra38_gpu.py`, `mutate_astra38_gpu.py`, `seal.py`, `REPRODUCE.md`).
2. Run ONLY any missing final GPU worker (if any single one is missing — otherwise keep GPU idle `CUDA_VISIBLE_DEVICES=""`!).
3. Run `publication.py` / `chart.py` (generating all CSVs/JSONs, `SERVING_AND_64K_SCALING.svg`, and `ASTRA38_GPU_REPORT.md`), making sure EVERY scientific finding — including the exact BF16-compute vs FP32-compute parity nuance discovered in `sensitivity_all`, the exact `2x3` single-factor `val`-selected `NL5-cal2` Pareto results (with zero test peeking!), the fair pre-cast BF16 serving arena (`B=1..128` against BOTH standard `A` and `A-precast`), and the `16K / 32K / 64K` streaming results — is reported with ruthless honesty and complete tables.
4. Run `run_r4.py` / 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `verify_astra38_gpu.py` and `mutate_astra38_gpu.py` (confirming byte-identical stdout digests, `0` stderr, `0` bare `assert`s, `100%` mutation kill rate, `0` survivors).
5. Seal with `seal.py` -> `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK) and confirm `ASTRA38_GPU_REPORT.md` is complete, accurate, and cleanly sealed.
