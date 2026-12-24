# Brief: Strike 1b — T1-Repaired Multi-Scale NoPE Chunk-Boundary Ridge on HF Jobs Cloud L4 (`Moissanite-Labs/weft` Follow-Up)

**Engine:** `codex / gpt-6.3-astra` (Zero Claude — H4 compliant)
**Compute:** **HF Jobs Cloud GPU (`l4x1`, NVIDIA L4 24 GB, `$0.80/hr`, `--timeout 30m`)** — ZERO local GPU usage (`CUDA_VISIBLE_DEVICES=""` locally; use `hf jobs run --flavor l4x1 --timeout 30m` just like Strike 3 `6b2d22dab24e6835cb641bfd`!).
**Output Dir:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1b_ridge_repair/`
**Reference Files (READ FIRST):**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1_ridge_rls/SOP27_WHY_PEEL_STRIKE1_RIDGE_RLS.md` (Section 3.2 exact Stage-1b specification!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1_ridge_rls/ops.py`, `models.py`, `language.py`, `recall.py`, `bench.py`, `corpus.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/submit.py` (exact working `hf jobs run` submission pattern on this host — ZERO guessing!)

## 1. Scientific Goal
Strike 1's SOP-27 Why-Peel proved that Strike 1's `3.171 / 2.418 vs 2.312 BPB` CPython loss and `6.49x` Flash latency wall were **~70% T1 prototype flaws**:
1. `gamma=0.98` per 64-byte chunk gave a `2,196`-token half-life -> new local-byte Kalman gain collapsed to `4.0%`.
2. `models.py:48` applied RoPE BEFORE `ridge()`, scrambling `65.6%–75.0%` of key pairs at `dt=512..1536`.
3. `window-ridge-window` paid a flat `+0.105 BPB` 3-layer depth tax AND erased `20.31%` cross-tile repeats at `L=2048`.
4. `innovations()` burned `63.6%` (`4.505 ms`) of solve time across 7 un-fused cuSOLVER calls, even though inside a parallel hybrid `Window-512` already handles all intra-chunk local tokens!

## 2. Exact Preregistered Stage-1b Protocol (Seeds `17, 29, 43`, Matched `1.58M` Params, FP32 Ridge / BF16 Flash, ZERO Weights Saved)
Implement and run all 4 gates in a single clean HF Jobs `l4x1` job (`~5–10 min` runtime, `~$0.08–$0.13`!):
1. **Repairs Applied:**
   - **Multi-scale per-head decay:** `gamma_h = (0.25, 0.70, 0.96)` per chunk (head-wise half-lives `~32 / 124 / 1,087` tokens).
   - **NoPE on `Ridge` `(q, k)`:** remove RoPE before `ridge()` while keeping RoPE on `Window-512`!
   - **Parallel Chunk-Boundary Hybrid (`out = window_512(x) + gate * ridge_boundary(x)`, `C = 128`, zero-init per-head scalar `gate`)** across all 3 layers (FFN width trimmed cleanly to match `Window-512`'s exact `1,579,968` param budget within `<1%`, and **delete `innovations()` completely** for `ridge_boundary`: strictly causal `y_c = Q_c W_{c-1}` using only chunks `< c`!).
   - Verify exact strict prefix causality (`>= 100` checks) and `>= 4` planted faults caught!
2. **All 4 Preregistered Stage-1b Gates (Required on EVERY Seed `17, 29, 43`):**
   - **Gate G1b-1 (T1 Root-Cause Ablation on `L = 2,048` CPython):** Pure `Ridge` with `gamma_h=(0.25, 0.70, 0.96)` + NoPE vs Strike 1's pure `Ridge` (`3.171 BPB`). **PASS if `>= +0.40 BPB` improvement (`<= 2.77 BPB`)** on every seed! (Also log isolated ablation: `+gamma_h` alone vs `+NoPE` alone vs both if time allows, ~60s extra.)
   - **Gate G1b-2 (Long-Context `L = 4,096` Doc-Continuous CPython LM):** Param-matched `Window-512` vs `Parallel Chunk-Boundary NoPE Hybrid (C=128)` vs `DeltaNet` (same held-out CPython corpus, `L = 4,096` doc-continuous tiles preserving cross-`2048` repeats, matched updates). **PASS if Parallel Hybrid beats `Window-512` overall AND by `>= +0.05 BPB` beyond position `512`** on every seed! (Report exact BPB in slices `[0, 512)`, `[512, 2048)`, `[2048, 4096)`!)
   - **Gate G1b-3 (Cross-Window Correlated Identifier Recall at `L = 4,096`):** 48 correlated key-value definitions written in `0..511`, `1,536` bytes of distractor code/tokens, queries at `2,048..4,096` (strictly outside `Window-512`'s receptive field!). Compare `Window-512` vs `DeltaNet` vs `Parallel Chunk-Boundary NoPE Hybrid`. **PASS if Parallel Hybrid `>= 90%` while `Window-512 < 5%` and `DeltaNet < 25%`!**
   - **Gate G1b-4 (Chunk-Boundary `C = 128` Latency on NVIDIA L4 at `L = 4,096` AND `L = 8,192`):** Measure forward+backward synchronized median ms/step for `Flash (BF16)`, `Window-512`, `DeltaNet (FP32)`, `Ridge C=64 w/ innovations (FP32)`, and `Chunk-Boundary Ridge C=128 no-innovations (FP32)` (AND test `BF16` GEMMs + `FP32` Cholesky if clean!). **PASS if `Chunk-Boundary Ridge C=128 <= 2.5x Flash` at `L = 4,096` AND `<= 1.35x Flash` at `L = 8,192`!**

## 3. Verification & Output Hygiene
- Zero local GPU usage (`CUDA_VISIBLE_DEVICES=""` locally; confirm local GPU remains untouched).
- `WEIGHTS=0`, `SHA256SUMS` verified, `>= 4` planted faults caught, exact HF Job URL & runtime/prorated cost logged.
- Write crisp `<=40L` summary receipt to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1b_ridge_repair/SUMMARY_STRIKE1B_RIDGE_REPAIR.md`
  plus `STAGE1B_VERDICT.json`.
