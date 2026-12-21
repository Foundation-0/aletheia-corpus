You are building, verifying, staging, and publishing **Wave 1A** of our new public Hugging Face **Diffusion Models** collection (`https://huggingface.co/collections/ahrazzle/diffusion-models-6b28ca47b00bd45ef8a7a49f`):

- **Target HF Model Repo:** `ahrazzle/dssc-baremetal-diffusion-poc-mlabs`
- **Canonical Staging Directory:** `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/dssc-baremetal-diffusion-poc-mlabs/`
- **CRITICAL INVARIANT:** `WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`! Put ALL `.safetensors`, `.bin`, compiled binaries, and release staging files strictly inside `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/dssc-baremetal-diffusion-poc-mlabs/`!

### Read Mandatory Skills & Ground-Truth Receipts First
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_DIFFUSION_SCOUT.md`
4. Inspect existing Stage-2 C++20 source and receipts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/dssc_stage2_neural_cpp20/` (and `Moissanite-Labs/diffusion` PR #3 checkout if helpful).

### Exact Engineering & Packaging Tasks
1. **Export All 15 Reproducible Stage-2 Neural Checkpoints (5 `N1` + 5 `N2-vanilla` + 5 `N2-laminar`):**
   - Extend a clean copy of the Stage-2 trainer inside `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/dssc-baremetal-diffusion-poc-mlabs/src/` (leaving the original `expedition/` files untouched!) so running it deterministically trains and exports ALL 15 exact FP32 checkpoints (`N1` 73,312 params x 5 seeds; `N2` vanilla 61,392 params x 5 seeds; `N2` laminar 61,392 params x 5 seeds = 3,921,920 bytes total) to BOTH:
     - `weights/dssc_stage2_weights.safetensors` (standard Hugging Face Safetensors format with clean tensor names like `n1.seed0.w1`, `n2.laminar.seed0.w1`, etc. and metadata header), AND
     - `weights/dssc_stage2_weights.bin` (compact raw binary header+payload for zero-dependency bare-metal C++20 loading).
   - **Bit-for-bit Fingerprint Verification:** Confirm the exported trained networks match the verified Stage-2 science JSON (`bc13eb1c1d1c53a39f287db863d442d44cca78a1469541d0a9f6bd43eabea82f`) and split manifest (`5333b5e1c1c2ccf1daf37e0f04af24f197603a58ac53c479b7d347cb2fd133d9`) weight fingerprints AND metrics (`N1` violations `-51.80%`, `40.94%` skip, `15,775` vs `3,009` flips; `N2` NFE=8 MSE `-29.84%`, `sliced_w2 0.0957 -> 0.0805`)!
2. **Portable Zero-Dependency C++20 Inference CLI + Python Loader:**
   - Build `src/dssc_infer.cpp` + `Makefile` with automatic `#if defined(__AVX512F__)` / portable C++20 scalar fallback (works cleanly on x86_64 without AVX-512 AND Apple Silicon ARM64 with zero external libraries!).
   - Compile & test BOTH:
     - `make` (native `-march=native -O3 -fopenmp`) AND
     - `make PORTABLE=1` (pure scalar `-O3`, no AVX-512, no OpenMP required!)
   - Verify BOTH binaries reload `weights/dssc_stage2_weights.bin` from disk (inference-only, no retraining!) and reproduce the exact frozen-weight evaluation metrics (`0` parity diff between native and portable builds!).
   - Build `inference.py` (uses standard library + `numpy`/`safetensors` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, zero PyTorch/CUDA required!) that loads `weights/dssc_stage2_weights.safetensors` and matches the C++20 CLI predictions to `< 1e-6` max abs diff!
   - Do NOT upload compiled ELF binaries to Hugging Face (upload portable source + `Makefile` + `.safetensors` + `.bin` + `inference.py` + `config.json` + `eval_receipt.json` + `LICENSE` (MIT) + `SHA256SUMS` + `README.md`) so the repo is clean, cross-platform, and auditable!
3. **Model Card (`README.md`) & SOP-13 Gates (MANDATORY):**
   - Write an exemplary, transparent `README.md` with proper HF YAML frontmatter (`license: mit`, `tags: [diffusion, bare-metal, cpp20, synchronous-scan-cycle, relaminarisation, research-poc, moissanite-labs]`, `library_name: custom`).
   - Follow `apros` + `clean-writing` v1.9.2 strictly:
     - ZERO em dashes (`—`), ZERO internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `W19`/`W20`/`W21`), ZERO `/home/` paths!
     - Clearly state: what this POC is, why it exists (zero-framework C++20 diffusion inference fitting in L2 cache ~1.14-1.16 MiB), exact quickstart commands (`make && ./dssc_infer ...` and `python3 inference.py`), full quantitative results table INCLUDING BOTH wins AND honest limitations (`N1` commit churn `15,775` vs `3,009` and `0/2,560` exact recovery; `N2` equal-arc turn `0.003124 -> 0.012242` and raw curl increase; synthetic modular-constraint & annular-transport scope — NOT a natural-language or photo-generation claim!), honest CPU-only timing/telemetry disclosure (no NVML GPU run), and links to `https://github.com/Moissanite-Labs/diffusion` and Paper 3 v1 (`https://github.com/Moissanite-Labs/diffusion/pull/4`).
   - Run `verify_apros_gate.py --dupes` on `README.md` (`rc=0`).
   - Run `inference.py` and verification tests in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, 0 bare `assert`s!).
   - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` exits `0`.
4. **Publish to Hugging Face & Add to `Diffusion Models` Collection:**
   - First run `~/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh` in `--dry-run` mode (inspect its exact flags first!). Fix any dry-run issue until 100% clean.
   - Then publish publicly to `ahrazzle/dssc-baremetal-diffusion-poc-mlabs`!
   - Add `ahrazzle/dssc-baremetal-diffusion-poc-mlabs` to public collection `ahrazzle/diffusion-models-6b28ca47b00bd45ef8a7a49f` via `hf collections add-item` (or `HfApi().add_collection_item(...)`).
   - Read back the live HF repo files, live `README.md`, and live collection contents to verify everything landed cleanly!

### Output Report
Write a concise report (`<= 55` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE1A_PUBLISHED.md`
containing: live HF model URL, live HF collection URL with item count, commit SHA on HF, exact weight SHA-256 & fingerprint parity vs Stage-2 receipt, portable vs native C++20 vs Python parity metrics, 3x R4 test results, and `verify_apros_gate.py` exit status.
