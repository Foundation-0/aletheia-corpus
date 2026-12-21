We are launching a new Hugging Face **Diffusion Models** collection under `ahrazzle` and preparing our first wave of high-value diffusion artifacts (POCs, full-stack custom bare-metal models, compatible versions, and quantizations), following SOP-13 (`aletheia-hf-publish`), `hf-cli`, and `apros`.

Read these skills first and follow them strictly:
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`

### Step 1: Audit Existing `ahrazzle` HF Collections & Local Diffusion Work
1. Using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `huggingface_hub.HfApi`) or the `hf` CLI, list all existing collections and public models under namespace `ahrazzle` so our new Diffusion collection title, description, and repo names follow the exact existing `-mlabs` naming convention (no fluff `sili-` prefixes; original/clear model name + tag + `-mlabs` suffix!).
2. Inspect what verified diffusion work & trained weights ALREADY exist locally in:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/` (specifically Stage-1 & Stage-2 C++20 DSSC neural diffusion code, weights, benchmarks, receipts, Paper 3 v1)
   - `[REDACTED_SECRET:unix_home_path]/Projects/diffusion-paper-v1/` (and open PRs #2, #3, #4 on `Moissanite-Labs/diffusion`)
   - `[REDACTED_SECRET:unix_home_path]/hf-releases/` (staging structure and existing publish script `publish_hf_artifact.sh`)
3. Check available compute & credits in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/COMPUTE_CREDITS.md` (read-only summary: what free/local CPU vs paid GPU compute options exist — do NOT spend any money or submit any paid cloud jobs!).

### Step 2: Create the New Public Hugging Face Diffusion Collection (`ahrazzle`)
- Check if a diffusion collection already exists under `ahrazzle`. If NOT, create a clean public HF collection under `ahrazzle` using `HfApi().create_collection(...)` (or `hf` CLI):
  - Clean title (matching Raz's existing collection style, e.g. `Diffusion Models` or `Moissanite Labs — Diffusion Models` -> NO em dashes! Use e.g. `Diffusion Models (Moissanite Labs)` or match existing `ahrazzle` collection titles verbatim!).
  - Clean concise `apros`-checked description (ZERO em dashes, ZERO internal IDs, ZERO `/home/` paths; verify with `verify_apros_gate.py --dupes`!).
  - Record the exact collection URL & slug!

### Step 3: Scout the Highest-Value Open-Weight Diffusion Targets on Hugging Face Right Now (Dec 2026!)
Search Hugging Face Hub (via `HfApi().list_models(...)` / `hf` CLI) for the top real, permissive-licensed open-weight diffusion models that consumers actively download and run on 8 GiB NVIDIA GPUs (RTX 3080) and Apple Silicon (M1 Max), across:
1. **Open-weight Text Diffusion / Diffusion Language Models (dLLMs):** search queries like `llada`, `dream`, `diffucoder`, `sdar`, `mercury`, `fast-dllm`, `dLLM`, `diffusion-llm`, `mdlm`, `sedd`, `block-diffusion` (sorted by downloads / likes / recency!). Check exact parameter counts, licenses, architecture, safetensors size, and whether GGUF / MLX / 4-bit consumer quantizations or DSSC scan-cycle samplers exist yet!
2. **Compact Flow-Matching / Image / Audio Diffusion Models:** search compact high-value open-weight models (`<= 4B-8B` params, Apache-2.0 / MIT) where our **4-operator relaminarisation ODE/velocity solver** (`M3` min-jerk + curl/shear damping) + **quantization** yields a directly runnable consumer improvement (fewer NFE steps or lower VRAM on 8 GiB 3080 / M1 Max!).
3. **Our Immediate Publishable Wave-1 Candidate (Stage-2 Bare-Metal C++20 DSSC POC):**
   - Check every file we already have for a standalone, zero-dependency, genuinely runnable C++20 bare-metal diffusion POC repo (`dssc-baremetal-diffusion-poc-mlabs` or similar clean `-mlabs` name): exact binary/safetensors weights (`N1` 73K-param masked discrete diffusion + `N2` 61K-param 4D continuous relaminarised diffusion), portable C++20 source + Makefile/build script, Python compatibility wrapper, exact verification receipts, honest limitations (including N1-2 churn and N2 arc-turn caveats), Paper 3 v1 link, and `Moissanite-Labs/diffusion` link.
   - Do **NOT** publish any model repo to HF yet in this scout step (ONLY create the HF Collection and stage/design the exact ranked launch slate — we will verify & stage Wave-1 immediately once we confirm the exact artifacts and check if we can also build a compatible real open-weight dLLM artifact right away!).

### Output Report
Write a crisp report (`<= 60` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_DIFFUSION_SCOUT.md`
containing:
1. Existing `ahrazzle` HF collections (to verify naming parity) + **newly created Diffusion collection URL & slug**.
2. Exact inventory of ready-to-stage local bare-metal DSSC POC weights/code (`Stage-1` & `Stage-2`).
3. Ranked Top-6 Open-Weight Diffusion Models on HF (exact repo ID, downloads/likes, param count, license, consumer gap, and exact Moissanite-Labs innovation we bring: DSSC scan-cycle, relaminarisation, PC-WSC/GGUF/MLX quantization, or bare-metal C++20).
4. Recommended immediate Wave-1 / Wave-2 publish plan (what runs locally on CPU right now vs what needs MacBook M1 Max or cloud GPU).
