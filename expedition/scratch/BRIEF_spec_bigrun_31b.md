# Brief: `spec-bigrun-31b` — Big Run 2: `Foundation-0/wc-spec` Round 03 (`google/gemma-4-31B-it` Stage-3 SFT + OfflineGRPO + Live Lean `K=2`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<350K` (`rg -n` + `<=120L` slices). Strict `H4`: ZERO Claude models/tools. Run all GPU training/eval remotely on **Modal `1x H200`** (`CUDA_VISIBLE_DEVICES=""` locally).

## Mission
Execute **Big Run 2 (`EXP-HALO-STAGE3-31B`, `experiments/round_03_gemma31b_stage3/`)** in `$HOME/Projects/wc-spec` (`main@da10ac90b46d`, `isPrivate=true`) on **Modal `1x H200`** (`<= $8.00` Modal cap) with full `Moissanite-Labs/weft-loom` rigor, reusing persistent Modal Volume **`wc-spec-scale-cache`** (which already holds `google/gemma-4-31B-it` at `$0` re-download AND `/corpus_stage3/` verified `8,460` SFT + `298` OfflineGRPO groups!).

## Inputs
- Locked preregistration: `$HOME/Projects/wc-spec/experiments/round_03_gemma31b_stage3/PREREGISTRATION.md` (`32cc8646c6a0743d`)
- Corpus manifest receipt: `$HOME/Projects/expedition/scratch/CORPUS_6K_NEBIUS_RECEIPT.md` (`manifest.json` `sha256:938ba7a16eb4a838...`)
- Round 02b anchor (`google/gemma-4-31B-it` zero-shot): `pass@1=7/120 (5.8%)`, `pass@4=15/120 (12.5%)`, `Riccati K=2=20/120 (16.7%)` (`T1=2, T2=6, T3=9, T4=3`, seeds `8/7/5`).

## Steps
1. **Local Pre-Flight (`CUDA_VISIBLE_DEVICES=""`):**
   - Inspect `PREREGISTRATION.md`, `CORPUS_6K_NEBIUS_RECEIPT.md`, and existing Round-02/02b Modal scripts in `$HOME/Projects/wc-spec`.
   - Confirm `35/35` existing tests pass locally and smoke-test all data-loading/prompting/scoring helpers cleanly before launching Modal H200.
2. **Modal `1x H200` Stage-3 Training & Live Lean 4.36.0 Evaluation (`<= $8.00`):**
   - Mount **`wc-spec-scale-cache`** (`HF_HUB_OFFLINE=1` for `google/gemma-4-31B-it`; read `/corpus_stage3/`; write checkpoints ONLY to `/stage3_runs/round_03_gemma31b/` — never modify `/hf_cache` or `/corpus_stage3/`!).
   - Verify `/corpus_stage3/manifest.json` SHA-256 and `0` AST/13-gram overlap vs `120` held-out eval (`fp=5cf85359603e9b0c...`).
   - **Stage 3A (SFT):** Train BF16 `google/gemma-4-31B-it` LoRA using **`GaugeWhitenedActGRA`** (`actgra_lora.py`) + **`rstation_p40`** prompts over `/corpus_stage3/` (mixing the `504` Gold `T2-T4` + `200` `K=2` repair traces with the `7,756` base Pure-`Init` corpus; tune batch/steps to fit cleanly inside the `$8.00` H200 budget with time for Stage 3B + full `120`-theorem eval!). Log VRAM peak, loss curve, `GaugeWhitenedActGRA` QR/Weft orthogonality error, and NVML telemetry.
   - **Stage 3B (`OfflineGRPO` + `R_lex`):** Run server-free `OfflineGRPO` over the `298` verified groups (`827` rollouts) from `/corpus_stage3/` with `GaugeWhitenedActGRA` + `AntiGoodhartGate`.
   - **Stage 3C (Full Held-Out `120`-Theorem Live Lean 4.36.0 Eval):**
     - Evaluate the trained `31B` adapter on ALL `120` held-out theorems (`T1-T4`, 3 seeds) measuring **`pass@1`**, **`pass@4`**, and **`Riccati K=2` REPL repair** with **`P382` `graph_init_guard` + live Lean 4.36.0 goal/error extraction**, **`P390` anti-doom guard**, **zero-copy `P3` prefix cache**, and `1536`-tok `T3-T4` budget (`3072` Riccati). (If budget/time permits, also run a quick SFT-only checkpoint diagnostic to separate SFT vs OfflineGRPO gain!)
     - Audit **100%** of passing proofs through hardened **`P385` `AntiGoodhartGate`** (zero `sorryAx`, zero `Classical.choice`, zero `implemented_by`/`extern`/`opaque`, live Lean 4.36.0 `RC=0`!).
     - Record real NVML energy (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), per-tier (`T1-T4`) and per-seed breakdown, error taxonomy, and honest evaluation of ALL preregistered kill gates (`G1-G10`, `Law 4: N0`).
   - Keep trained LoRA adapter on Modal Volume `/stage3_runs/round_03_gemma31b/` (`WEIGHTS=0` in git!).
3. **`weft-loom` Rigor Bundle, Verification & Push:**
   - Commit `experiments/round_03_gemma31b_stage3/{PREREGISTRATION.md, REPORT.md, results.json, verify.py}` + update `experiments/INDEX.md` and root `README.md` (unbroken `R01 -> R02 -> R02b -> R03`).
   - Verify `verify.py` + test suite via `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/wc-spec --safety-scan` (`0` findings, `0` leaks, `0` host paths).
   - Verify `gh repo view Foundation-0/wc-spec --json isPrivate` (`true`), push to `main` (standalone `git -C ... push`), and post ONE crisp **5-8 line link-only comment** on `Foundation-0/wc-spec#1`.
4. **Receipt & Handoff:** Write full receipt to `$HOME/Projects/expedition/scratch/WC_SPEC_STAGE3_31B_RECEIPT.md`. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, `pass@1`/`pass@4`/`K=2` by tier, spend, commit SHA, receipt SHA-256) AND `swarm_wait(since=5888)` in the same turn.
