# `LPI-328a` Flagship Track A — `ahrazzle/SchurDiff-0.5B-Coder` Stage-1 RTX 3080 Kill-Gate Proof

Execute the EXACT **Track A (`ahrazzle/SchurDiff-0.5B-Coder`) Stage-1 RTX 3080 Kill-Gate** specified in your own master synthesis:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/LPI328_MASTER_SYNTHESIS_ASTRA.md`

Working directory (create cleanly):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/schurdiff_stage1/`

Deliverables:
1. Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/schurdiff_stage1/SCHURDIFF_STAGE1_REPORT.md`
2. Compact receipt (`<= 25L`, 0 em/en dashes): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_LPI328A_SCHURDIFF_S1.md`
3. Reproducible 3-mode CPU verification script `verify_schurdiff_s1.sh` + `replay_schurdiff_s1.json` (verifying exact rational Woodbury-Schur algebra, statistical paired Holm tests, planted fault detection, and byte-identical 3-mode `-I -B` / `-I -O -B` / `-I -B -W error` stdout with `0` bare `assert`s).

---

## Non-Negotiable Rules & Locked Kill Gates (Do NOT Relax!)
1. **Follow Track A in `LPI328_MASTER_SYNTHESIS_ASTRA.md` verbatim:**
   - Local offline `open-dcoder-0.5B` weights (ZERO downloads, `HF_HUB_OFFLINE=1`, `$0` cloud spend).
   - Implement ALL GPU paths cleanly before timing:
     - Exact Layer-0 pre-attention cache (`0.0` drift verification),
     - Learned / calibrated commit-interference Gram + `65x65` sequential Woodbury-Schur joint-commit selector (`D4 + D7` certified),
     - Asymmetric K-frozen / low-rank `Delta-V` refresh (exploiting `Delta V = 3.25x Delta K` & rank-8 concentration),
     - Matched baselines on the exact same `256` local Python files (strict train/test split with ZERO test leakage!):
       (a) `open-dcoder` positional spacing (`pact_sites()`),
       (b) Shuffled-Gram null control,
       (c) Confidence-only baseline,
       (d) 10-round dense baseline vs 8-round `SchurDiff`.
2. **Locked Quantitative Kill Gates (from `LPI328_MASTER_SYNTHESIS_ASTRA.md`):**
   - Beat positional spacing, shuffled Gram, AND confidence baseline by **`>= +2.0` points** on the `256` held-out Python files,
   - Match 10-round baseline accuracy in **8 rounds** at **`>= 15%` faster wall-clock time**,
   - Exact paired statistical tests with **Holm-adjusted `p < 0.01`**,
   - Complete GPU runtime **`<= 840 s`** (`14 min`) wrapped via:
     `python3 -I -B ~/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- <cmd>`
   - `CUDA_VISIBLE_DEVICES=0`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
   - `0` sampled NVML/Xid faults (`0xc8` mask), `memory_allocated() == 0` on exit, post-exit `nvidia-smi < 50 MiB`.
   - `verify_schurdiff_s1.sh` catches `100%` of planted faults (`>= 20` faults), `0` bare `assert`s, `3/3` isolated modes byte-identical.
3. **Honest Verdict Rule:**
   - If ALL locked gates pass -> verdict **`STAGE1_PASS -> READY_FOR_HF_H200_STAGE2 ($16.50 ceiling)`**.
   - If ANY gate fails -> verdict **`STAGE1_FAIL`** with exact layer/component breakdown (separating selector accuracy vs L0 cache speedup vs `Delta-V` refresh drift/speed) so SOP-27 Why-Peeling can isolate the exact obstruction!
   - Remember: `$0` cloud spend! Local RTX 3080 only!
