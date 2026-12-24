# Task: GPU Strike 2 (HF Jobs Cloud L4) — Act 5 Confound Control + Gauge-Safe L2 + Act 6 `PY-Gauge` (`Moissanite-Labs/weft`)

## Hardware & Cloud Execution Rules (STRICT — ZERO LOCAL GPU USE!)
- **DO NOT touch local `cuda:0`!** Local RTX 3080 is busy with Strike 1. Set `CUDA_VISIBLE_DEVICES=""` for any local CPU prep.
- **Run ALL GPU training/eval remotely on Hugging Face Jobs (`--flavor l4x1`, NVIDIA L4 24 GB, `$0.80/hr`, `--timeout 45m`, max cost `~$0.60` from remaining `~$35` WhiteCircle HF grant)!**
- **MANDATORY PRE-READ:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md` first for exact `hf jobs run` / `hf jobs logs` / `hf jobs inspect` syntax, AND read:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/SOP27_WHY_PEEL_ACT5_WEFT527.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike20_horizon_audit_gpu/SUMMARY_STRIKE20_GPU.md` (and inspect its training script so exact model size `1.51M` params, vocab `2048`/`8192`, seeds, and evaluation protocol match!).
- **0 Claude** (H4 compliant). **WEIGHTS=0** (save NO `.pt`/`.bin`/`.safetensors` checkpoints; save ONLY scripts + JSON receipts + markdown summary).

## Four Mandatory Act 5 Confound + Act 6 `PY-Gauge` Kill Gates (3 seeds `17, 29, 43`, matched `1.51M` params!)
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike2_act6_pygauge/` and run on **HF Jobs `l4x1`** (use self-contained scripts; for CPython source inside the container you can extract directly from the container's own Python stdlib `/usr/lib/python3.*` or `/opt/conda/lib/python3.*` deterministically sorted, AND for WikiText-2 English load via `datasets` or download public WikiText-2 raw inside the HF Jobs container — log exact corpus byte counts & SHA-256s so everything is reproducible!):

1. **Gate 1 — Act 5 Confound Audit (`85.41%` Padding Confound + Astra R2 Unrelated-Cache Swap + Byte-Distance Control):**
   - Measure `Static_8192` on **FULL non-padded `256`-token sliding windows** (fixing the `160B` `85.41%` padding confound caught in `SOP27_WHY_PEEL_ACT5_WEFT527.md`!) vs `DocScope_MTF_L2` on `> 2 KB` documents past the sliding window.
   - Run **Astra's R2 Unrelated-Cache Swap control** (replace the document's prefix cache $C_{<t}$ with a cache from a different random document of identical length & measure exact $L_0 - L_C$ vs $L_{\text{unrelated}} - L_C$!) AND **byte-distance stratification** (within-window vs beyond-window hits!).
   - **Kill Gate:** Retain **`>= +0.12 BPB`** genuine beyond-window gain on `> 2 KB` docs past full non-padded 256-token sliding `Static_8192` AND unrelated-cache swap collapses the gain cleanly!

2. **Gate 2 — Gauge-Safe `L2` BPE Fix (CPython Sign-Flip Resolution):**
   - In `weft#527`, CPython `Delta_L2` flipped to `-0.0619` (`-0.0341` doc-scope) due to `DCG-2` bracket-splitting + `4.5x` higher `HOT` density fusing syntax delimiters with mutable `HOT_k` ranks.
   - Implement **Gauge-Safe `L2`**: explicitly ban any L2 BPE merge that crosses or fuses mutable `HOT_k` / dynamic-rank tokens or structural syntax delimiters (`( ) [ ] { } : , . \n`), while keeping static lexical merges intact.
   - **Kill Gate:** CPython `Delta_L2` flips from `-0.0619` to **`>= 0.0`** (non-negative / positive!) while English retains **`>= +0.05 BPB`** from L2 merges!

3. **Gate 3 — Act 6 `PY-Gauge` Cold-Start & Parameter Efficiency:**
   - Implement **`PY-Gauge`**: compact lexical backbone (`V = 2,048` or rank-32 factorized `8,192`, strictly **`<= 20%`** of total params in embedding tables — eliminating `Static_8192`'s `69.46%` bloat!) + explicit `O(1)` Pitman-Yor recency-and-count cache mixture:
     $$P(w \mid h_t, C_{<t}) = (1 - g_t) P_{\text{base}}(w \mid h_t) + g_t \sum_{r=1}^{M} \alpha(r \mid h_t, c_r)\,\mathbf{1}[w = C_{<t}[r]]$$
     (including per-entry occurrence count $c_r$ to resolve `(3,1)` vs `(1,3)` multiplicity per Astra R2, plus explicit cache-read FLOP/byte accounting!).
   - Verify 100% prefix-mutation causality (`0` future leakage) + `>= 6` planted-fault tests!
   - **Kill Gate:** Under strict chunk-reset cold start, `PY-Gauge` achieves **`<= 2.7236` BPB** (English) and **`<= 2.4565` BPB** (CPython) — matching/beating `Static_8192` cold-start while keeping embedding params **`<= 20%`**!

4. **Gate 4 — Act 6 `PY-Gauge` Doc-Scope Frontier Win:**
   - Evaluate `PY-Gauge` in full document scope across all 3 seeds (`17, 29, 43`) vs both `Static_8192` (non-padded sliding!) and `DocScope_MTF_L2`.
   - **Kill Gate:** Beats BOTH `Static_8192` and `DocScope_MTF_L2` (`<= 2.373` Eng, `<= 1.971` CPy, paired `p < 0.001`), reporting real NVIDIA L4 throughput, VRAM, power, and exact cost (`<= $0.80`).

## Deliverables
- Save HF Jobs job IDs, full parsed logs, JSON receipts (`STAGE1_VERDICT.json`, `gate1_confound.json`, `gate2_gauge_safe_l2.json`, `gate3_4_pygauge.json`, `SHA256SUMS`), and exact scripts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike2_act6_pygauge/`.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike2_act6_pygauge/SUMMARY_STRIKE2_ACT6_PYGAUGE.md` (`<= 40 lines`, exact numbers, honest PASS/FAIL per kill gate, HF Job ID + cost, zero em dashes).
