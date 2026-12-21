# Task W16-A2: Finish Peel 8 (`W16-A`) — Fix Exact CPU Determinism, Certify 3x R4 Byte-Identical Parity & Finalize Report

You are running in `$HOME/Projects/expedition`. Do NOT write anything to `/tmp`.
All PyTorch runs MUST run CPU-only (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` wrapped in `scripts/host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 420 -- ...` (do NOT pass `--require-gpu-idle`).

## Existing Work Already On Disk (Reuse Everything!)
- Script: `scratch/lpi206_ml_campaign/scripts/probe_w16a_superadditive_synergy_peel8.py`
- Prior runs: `scratch/lpi206_ml_campaign/w16a_work/A.json` (`229878be8a2a...`) and `B.json` (`ddd2b92ba026...`), plus `w16a_work/write_report.py` and `w16a_work/verify.py`.
- Prior `W14-A` deterministic reference script: `scratch/lpi206_ml_campaign/scripts/probe_w14a_unembed_scalpel_and_q_inversion.py` (which passed `3/3` byte-identical R4 parity in ~220s/run!).

## Step-by-Step Plan (Fast & Surgical)
1. **Diagnose `A.json` vs `B.json` diff immediately:**
   - Run a short helper script to inspect the exact keys/values where `A.json` and `B.json` differ (check max abs float diff AND whether any discrete flip count changed, AND check how `probe_w14a_unembed_scalpel_and_q_inversion.py` configured CPU threading/determinism to pass `3/3` byte-identical R4!).
   - **Rule:** Do NOT hide nondeterminism by rounding away real differences! Fix the root cause of CPU BLAS non-determinism (e.g., match `probe_w14a`'s exact `OMP_NUM_THREADS`, `MKL_NUM_THREADS`, `OPENBLAS_NUM_THREADS`, `torch.set_num_threads`, `torch.set_num_interop_threads(1)`, `torch.use_deterministic_algorithms(True)`, and ensure no wall-clock timestamps are written into the hashed JSON).
   - Check runtime of ONE run first so 3 runs finish comfortably inside `<=600s` total (`~150-200s` per run!).
2. **Execute all 3 R4 modes cleanly:**
   - Run 1: `python3 -I -B` -> `w16a_work/r4_norm.json`
   - Run 2: `python3 -I -O -B` -> `w16a_work/r4_opt.json`
   - Run 3: `python3 -I -B -W error` -> `w16a_work/r4_werr.json`
   - Confirm `sha256sum` is **100% byte-identical** across all 3 runs, copy to `scratch/lpi206_ml_campaign/w16a_results.json`, and confirm `0` bare `assert`s via `ast.parse` on `probe_w16a_superadditive_synergy_peel8.py`.
   - Confirm zero stray python processes remain before exiting!
3. **Generate the final Peel 8 SOP-25 x SOP-27 report & receipt:**
   - Inspect/update `w16a_work/write_report.py` (or write cleanly directly from `w16a_results.json`) to produce:
     1. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W16A_SUPERADDITIVE_SYNERGY_PEEL8.md` — full technical causal autopsy of `E1` (`alpha`-scaling & random-complement norm/threshold controls), `E2` (layer-by-layer `L24..L27` logit-lens & off-diagonal `perp -> par` Jacobian transport), `E3` (Attn vs MLP vs SwiGLU Gate vs Value freeze & cross-channel split!), `E4` (interaction residual SVD rank), and full `T1-T4` false-bedrock certificate ledger!
     2. `scratch/lpi206_ml_campaign/RECEIPT_W16A_PEEL8.md` (strictly `<=20` lines: exact `B` and `I` flip counts for `E1..E4`, exact interaction nats, which mechanism won vs collapsed as `FALSE_BEDROCK_SUSPECT`, `3/3` R4 byte-identical SHA-256, `0` bare asserts, and `T4` verdicts).
