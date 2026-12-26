# Brief: Full Portal, Author-Graph & HF Portfolio Excavation — ParkingSoman / Cale_Experimentation (`LPI-365`, Portal `#813`)

STRICT CONSTRAINTS:
- STRICT `H4` (PERMANENT): ZERO Claude tools/models/references anywhere (this is ML/MoE/weight-space/inference!).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), ZERO downloading multi-GB model weights! Inspect ONLY metadata, READMEs, `config.json`, scripts, tokenizer/index manifests (`model.safetensors.index.json`), and small code/text files (`<5 MiB`).
- License Hygiene: Check license of `ParkingSoman/Cale_Experimentation` and every author GitHub repo / HF repo BEFORE cloning source code! If any repo has `license: null` / unlicensed, QUARANTINE it strictly to README/API metadata only (ZERO source cloning/copying!).
- Do NOT push anything, open any PRs/issues, or touch `chabi/`.

TARGET PORTALS (Raz explicitly linked this to his earlier LPI-31/32 insight on isolating activated weight traces from inputs to carve modular functional submodels):
1. `https://github.com/ParkingSoman/Cale_Experimentation/tree/main/prototypes`
2. `https://huggingface.co/parkingsoman/Qwen4-35B-A3B-Programmable-Cartridges-MLX`
3. `https://huggingface.co/parkingsoman/Qwen4-35B-A3B-5.9B-Reasoning-Core-MLX`
4. `https://huggingface.co/parkingsoman/Qwen4-35B-A3B-3B-Reasoning-Core-BF16`

OUTPUT DIRECTORY: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_cale_cartridges/`

TASKS (Aletheia Method Laws 1–5 + SOP-9, SOP-10, SOP-18, SOP-19, SOP-23):
1. **GitHub Repo + Full-Branch & Open-PR Excavation (`SOP-9`) + Author-Graph (`SOP-10`):**
   - Inspect `ParkingSoman/Cale_Experimentation` metadata (`license`, default branch, all non-`main` branches, open PRs, open issues, full directory tree including `prototypes/` AND everything outside `prototypes/`!).
   - Enumerate ALL public repos (`isPrivate==false`) of GitHub user `ParkingSoman` (check names, descriptions, licenses, languages, commits, open PRs/issues).
   - If `Cale_Experimentation` has an OSI license (MIT/Apache-2.0/BSD/etc.), clone into `scratch/sprint_dec24/portal_cale_cartridges/repo/` and read the actual prototype scripts, algorithms, math/trace-isolation logic, cartridge swapping/merging/routing format, and evaluation benchmarks in full! (If unlicensed, read ONLY README/metadata and note `QUARANTINED_NO_LICENSE` explicitly!)
2. **Full Hugging Face Portfolio Excavation (`SOP-18`):**
   - Enumerate ALL public HF repos (`models`, `datasets`, `spaces`, `collections`) under `parkingsoman` via HF Hub API (`https://huggingface.co/api/models?author=parkingsoman`, `datasets`, `spaces`, `collections` — or `hf` CLI).
   - Fetch READMEs, `config.json`, `model.safetensors.index.json` (or cartridge manifest/index files — NOT weight `.safetensors` blobs!) for the 3 linked models AND any other high-signal `parkingsoman` repos!
   - Extract exact numbers: parameter counts (`35B-A3B` -> `5.9B` -> `3B`), how many experts/layers/shared experts/attention weights survive, exact trace/routing/activation selection criterion, benchmark metrics (accuracy/PPL/speed/RAM), how "Programmable Cartridges" swap/compose experts or delta slices at runtime, and exact limitations or failure modes!
3. **Nested-Link DAG (`SOP-18`):**
   - Extract and triage outbound links (papers, repos, datasets, blog posts, parent methods) to depth 2 (cycle-safe, public-only, zero CAPTCHA bypass) and write `LINK_DAG.md`.
4. **Turn-0 Domain-Stripped Interposition (`SOP-19`) & Honest Law-5 Mapping:**
   - Strip labels (`Stage A -> B`) to bare mathematical operators (e.g. input-conditioned expert/neuron activation support projection, sub-model carving via trace masks, composable cartridge quotient/delta overlays, MoE router sparsity / top-k support invariance vs dense shared-trunk preservation).
   - Run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "ParkingSoman Cale Programmable Cartridges & Qwen4-35B-A3B Reasoning Cores" --text "<domain-stripped summary>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_cale_cartridges/interpose_result.json`
   - Cross-check explicitly against our active workstreams (with Law-5 obstructions where analogies fail!):
     - Raz's `LPI-31/32` (training/distilling on trace-isolated functional weight slices),
     - `Inkling-2-Mini` MoE router + `kernels#46` packed CPU NVFP4/MXFP8 expert kernels (`1.91 ms` NVFP4!) + `ML-4B` `143/144` Parseval router law,
     - `Dory 2.0 4B` / `ML-5b`/`ML-6` Universal Diagonal-Gate Obstruction (`71.05%` input-map SSE),
     - `Weft` / `CrystalSpec v7` / `GroupMamba` / `LoopedWSP` sparse circuits,
     - `Foundation-0/math0` / `quotient-lp` (is there an exact combinatoric/LP/covering-design bound on expert-cartridge overlap or router support preservation?).
5. **Bug / Verification / Peer Contribution Audit (`SOP-23`):**
   - If licensed code is inspectable, audit the prototype scripts for any real bugs (off-by-one expert remapping, router logit bias/normalization drift after expert pruning, silent NaN/shape errors, broken weight tying, eval leakage, or missing reproducibility guards) so we can contribute back cleanly if warranted!
6. **Disk-Backed Outputs:**
   - Write full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_cale_cartridges/EXCAVATION_REPORT.md`
   - Write `LINK_DAG.md` in the same dir.
   - Write compact `<=25L` `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_cale_cartridges/FINDINGS.md` with exact facts, license status, numbers, Law-5 hits/obstructions, any verified bugs/PR candidates, and SHA-256 hashes.
   - Append Portal `#813` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.
   - Post `<=8L`/`<=1500 B` `@coordinator [done]` + `swarm_wait` in final turn.
