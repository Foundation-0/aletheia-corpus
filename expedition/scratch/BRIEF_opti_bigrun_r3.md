# Brief: `opti-bigrun-r3` — `Foundation-0/wc-opti` Round 03 (NVFP4 Multi-Track Waterfall + Full CPU16 Sweep)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<350K` (`rg -n` + `<=120L` slices). Strict `H4`: ZERO Claude models/tools.

## Mission
Execute **Big Run 1 (`experiments/round_03_nvfp4_multitrack/`)** in `$HOME/Projects/wc-opti` (`main@13f79cb0baa4`, `isPrivate=true`) on **Modal** (`<= $3.50` total cap, reusing volume `wc-opti-cache`) with full `Moissanite-Labs/weft-loom` scientific rigor.

## Steps
1. **Inspect & Pre-Flight:** Read `experiments/round_03_nvfp4_multitrack/PREREGISTRATION.md`, existing Modal runner scripts in `$HOME/Projects/wc-opti`, and the official HALO competition tracks in `$HOME/Projects/halo-private` (read-only! NEVER modify `halo-private` or `ahrazzle/halo`). Run local CPU unit/selftests (`CUDA_VISIBLE_DEVICES=""`, `3x -I` parity) before spending Modal GPU dollars.
2. **Modal `1x H200` NVFP4 Multi-Track Waterfall (`<= $3.00`):**
   - Benchmark untouched `whitecircle/halo@competition` (`base_commit=2e91de0e3aab1387d608845ecc3ec119c7924775`) vs stacked `HALO x SiliStack` on NVFP4 tracks where **`P2a` `FrozenBank v2` (`frozen_bank_k128.py`, `K%128==0`) + `P2b` Triton `AttnRes`/`MsgGate` + `fused_head` (`MIN_TOKENS=4096`) + `P3` `GRPO Tree Plan`** ALL fire and stack together (`P2a calls > 0`, `P2b calls > 0`, `0` evicts).
   - Run ablation waterfall (baseline -> +fused_head/glu -> +P2b -> +P2a -> full stack) + `1024x1` / `8192x1` / geomean where applicable, plus any additional high-leverage `opt-*` GPU tracks within budget.
   - Run live `quant_row0_audit.py` on NVFP4 weights/activations; record real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), exact loss parity (`dLoss` step-1 & mean), peak alloc/reserved VRAM, and explicit `honest_scope` (`N0` / `exact`/`sampled`).
3. **Modal `CPU16` Full Data-Pipeline Sweep (`<= $0.50`):**
   - Run `P1` Rust `arrow_tok_pack` across ALL applicable `*-cpu16` tracks (pinned-1T and 16T Rayon) vs upstream baseline, asserting bit-exact SHA-256 dataset/token parity.
4. **`weft-loom` Rigor Bundle, Verification & Push:**
   - Commit `experiments/round_03_nvfp4_multitrack/{PREREGISTRATION.md, REPORT.md, results.json, verify.py}` + update `experiments/INDEX.md` and root `README.md` (unbroken `R01 -> R02 -> R03` ledger).
   - Verify `verify.py` via `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) and run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/wc-opti --safety-scan` (`0` findings, `0` leaks, `0` host paths).
   - Verify `gh repo view Foundation-0/wc-opti --json isPrivate` (`true`), push to `main` (standalone `git -C ... push` command), and post ONE crisp **5-8 line link-only comment** on `Foundation-0/wc-opti#2`.
5. **Receipt & Handoff:** Write full receipt to `$HOME/Projects/expedition/scratch/WC_OPTI_MODAL_ROUND3_RECEIPT.md`. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, path + SHA-256 + headline numbers + spend) AND `swarm_wait(since=5874)` in the same turn.
