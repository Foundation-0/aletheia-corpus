# Task: W19-MACBOOK-QUANT-PR — Publish Complete Apple Silicon M1 Max Flagship Handoff to `Moissanite-Labs/quant`

Our PI approved the dual-target consumer flagship roadmap (skipping Gemma-4 E2B, focusing on **Gemma-4 E4B** only, plus Mistral 5 Nano `N64`/`N32`, Inkling 2 Mini, Muse Glimmer 1.5, Qwen4-35B-A3B, and Gemma-4 26B-A4B/31B) and ordered us to post the complete **MacBook (Apple Silicon M1 Max 32 GB / 64 GB)** engineering handoff directly to **`Moissanite-Labs/quant`** so the MacBook team can start executing immediately WITHOUT redoing any research, sizing, competitor census, or operator derivation we already completed.

## 1. Mandatory Primary Inputs (Read Directly — Zero Guessing!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18_HF_ROADMAP_V2_3080_M1MAX.md` (FULL exact numbers, verified HF base IDs, exact parameter counts, licenses, competitor census for Mistral 5 Nano / Gemma 4 / Inkling 2 Mini / Glimmer 1.5 / Qwen4, memory tables at 4K/32K, quantization recipes, build steps, and eval criteria).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_S1S2_QUANT_PR.md` (`Moissanite-Labs/quant#207` — `TANG_KRON` full-$\Sigma_a$ × tangential-Fisher 2-bit `L27 W_down` clipping, exact `345` rational operator checks).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_QUANT_FIX.md` (`Moissanite-Labs/quant#205` — Value-Brake & 4:1 $S_1 > 4 S_2$ exchange criterion).
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_hf_consumer_gate.py` (exact 10 consumer release rules `R1..R10` + 3-tier `flagship` / `research-iteration` / `archived-research` contract so the MacBook team passes release gating on the first try!).
5. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (MANDATORY: clean-writing v1.9.2 + Raz's voice; ZERO em dashes `—`/`---`, ZERO spaced en dashes ` – `, ZERO AI clichés!).

## 2. Exact Repo & Branch Setup (`Moissanite-Labs/quant`)
- Inspect existing local clone or clone fresh into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w19_macbook_quant` (NEVER `/tmp`!).
- Check `origin/main` layout of `Moissanite-Labs/quant` first (directory naming conventions, `README.md`, CI workflows, any hygiene tests).
- Create branch `docs/apple-silicon-m1-max-flagship-handoff` from `origin/main`.
- **DO NOT touch** unrelated files or weights (`WEIGHTS=0`).

## 3. Deliverables to Add in `Moissanite-Labs/quant`
Create a crisp, immediately actionable, self-contained engineering handoff directory (e.g. `apple-silicon-handoff/` or under the repo's canonical docs/roadmaps structure — match existing `Moissanite-Labs/quant` directory conventions!):
1. **`README.md` (Executive Start-Here Handoff for the MacBook Team):**
   - Exact approved model roster & build priority (explicitly noting **Gemma-4 E2B is skipped; Gemma-4 E4B is the small Gemma 4 target**):
     1. **Mistral 5 Nano (`mistralai/NemoChonk-Nano-95B-A7B-Preview`, 95.2B total / 6.7B active, MXFP4, 58.98 GiB) — Apple Silicon M1 Max ONLY:**
        - **`N64` (`~4.0 bpw`, `41.2–41.5 GiB` target)** beating `ggml-org` Q2_K (`41.19 GiB`, 465k+ downloads) and `botdevhq` MLX-64GB (`41.50 GiB`, custom `mlx-serve`) on quality using **stock `llama.cpp` GGUF Metal** (zero custom loader!).
        - **`N32` (`2.0 bpw` mixed, `22.73 GiB` peak @4K / `23.35 GiB` @32K Q4 KV)** — first stock `llama.cpp` 32 GB Mac fit!
        - Include exact verified fact that `mlx-lm` currently has NO `nemochonk` module, so stock `llama.cpp` GGUF Metal is the verified drop-in path (with exact competitor table: `ggml-org`, `antirez`, `botdevhq`, `LookAtMyQuant`, sizes, formats, download counts, and known KL/runtime caveats!).
     2. **Gemma-4 E4B (`7.996B`, Apache-2.0)** — M1 Max high-precision stock GGUF + MLX companion (skipping E2B!).
     3. **Inkling 2 Mini (`26.39B`, 128 experts top-8, loop 6..18x3, Apache-2.0)** — M1 Max `32 GB` (`<=7.7 bpw`) and `64 GB` (`<=15.5 bpw`) targets.
     4. **Muse Glimmer 1.5 (`29.78B`)** — M1 Max `32 GB` (`<=6.8 bpw`) and `64 GB` (`<=13.7 bpw`) targets (note: drop-in stock format only, replacing the archived oversized custom build!).
     5. **Qwen4-35B-A3B (`56.82B` live parameter count!)** — M1 Max `32 GB` (`<=3.6 bpw`) and `64 GB` (`<=7.2 bpw`) targets.
     6. **Gemma-4 26B-A4B (`25.81B`, 128 experts) & Gemma-4 31B (`31.27B`, Apache-2.0)** — M1 Max `32 GB` (`7.7 / 6.1 bpw`) and `64 GB` (`12.7 bpw` on 31B) targets.
   - **Exact Zero-Rework Quantization Math & Calibration Playbook** (everything already derived & verified — ready to plug straight into `llama.cpp` / imatrix / Metal builds):
     - **PC-WSC full-$\Sigma_a$ Kronecker imatrix** (explicitly warning WHY diagonal $\Sigma_a$ fails — proven ranking reversal in `quant#207`!).
     - **Tangential–Kronecker (`TANG_KRON`) `W_down` clipping (`c in [0.35, 1.00]`)** linking directly to `Moissanite-Labs/quant#207` (and `Moissanite-Labs/quant#205`), explaining the exact operator $J_x = \rho^{-1}(I_d + xx^\top/(d\varepsilon))^{-1}$, why input-only `KRON_SIGMA` degrades KL whereas coupled $\Sigma_a \otimes F_{\text{tang}}$ cuts 2-bit `L27 W_down` KL by `-5.58% / -5.71%` (`5.30× / 5.38×` vs RTN) and recovers exact FP32 arithmetic (`140/142`, `141/142`) with zero custom loader!
     - **4:1 bit-exchange Pareto allocation ($S_1 > 4 S_2$, `17/8` barrier)** — exact tier assignments (`Q5–Q6` embed/head, `Q8` attention + indexer, `Q8`/`Q4` KV cache, mixed expert/FFN bits).
   - **Exact Apple Silicon M1 Max Verification, Benchmark & Release Gate Protocol:**
     - Memory measurement protocol (separate download size vs measured Metal peak RAM at 4K and 32K context, real `tok/s` prompt + gen on M1 Max, exact perplexity + held-out KL + arithmetic/sanity eval vs nearest community baseline at matched footprint!).
     - Exact Hugging Face release naming convention (`<OriginalBaseName>-<QuantTag>-mlabs` under `ahrazzle/`, stock drop-in GGUF/MLX only — zero custom loaders unless beating stock cleanly and clearly labeled) + exact 10 consumer release rules (`R1..R10`) so every upload passes `verify_hf_consumer_gate.py` on pass 1!
2. **`TARGETS_AND_BUDGETS.json`** (machine-readable manifest of every approved M1 Max target: base HF repo, exact parameter count, license, stock runtime path, 32 GB / 64 GB exact max uniform bpw at 4K/32K, target mixed bpw, competitor baseline footprint/downloads, and promotion kill gates!).
3. **`MISTRAL_5_NANO_PLAYBOOK.md`** (dedicated deep-dive runbook for the flagship Apple-Silicon-only `Mistral-5-Nano-95B-A7B` `N64` & `N32` builds: exact `mistralai/NemoChonk-Nano-95B-A7B-Preview` quirks, exact `llama.cpp` conversion/imatrix/quantization flags, tensor-type regex bit allocation plan for `N64` and `N32`, competitor comparison table, and exact falsification/promotion gates against `ggml-org` Q2_K and `botdevhq` MLX!).
4. **`verify_handoff_manifest.py`** (pure stdlib zero-bare-assert verification script validating `TARGETS_AND_BUDGETS.json` consistency, positive memory headroom on 32 GB / 64 GB Metal budgets, and schema completeness — run `3×` across `-I -B`, `-I -O -B`, `-I -B -W error` confirming byte-identical stdout!).

## 4. Mandatory Quality & Hygiene Gates (ALL MUST PASS BEFORE PUSH!)
1. Run fail-closed `verify_apros_gate.py --dupes` on EVERY `.md` file you add AND on your PR description text:
   ```bash
   PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes <all added .md files>
   ```
   MUST EXIT `0` (`0` em dashes, `0` spaced en dashes, `0` AI clichés, `0` internal campaign IDs like `W18`/`LPI-`/`SOP-`/`EXP-Q`/`A5C`/`BRIDGE1`/`GAP1`, `0` `/home/` paths)!
2. `3×` multi-flag byte-identical check on `verify_handoff_manifest.py` (`0` bare `assert`s).
3. Author/Committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
4. Push branch `docs/apple-silicon-m1-max-flagship-handoff` and open a clean PR on `Moissanite-Labs/quant` via `gh pr create` (PR body written cleanly in `apros` prose and checked by `verify_apros_gate.py`!).

## 5. Receipt
Write a `<=18L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_MACBOOK_QUANT_PR.md` with PR URL, commit SHA, files added, `verify_apros_gate.py --dupes` exit 0 confirmation, and `3×` manifest verification SHA-256.
