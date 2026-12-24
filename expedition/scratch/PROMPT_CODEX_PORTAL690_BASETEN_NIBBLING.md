Task: Full-text `K-11` (`T^0`) + `SOP-18` (nested-link & HF/GitHub portfolio excavation) + `SOP-9`/`SOP-10` (branches/PRs/author repos) + `SOP-19` Domain-Stripped Interposition for **Baseten Labs — Nibbling Open-Source Post-Training** (`H4_ML_NON_CLAUDE` — NON-CLAUDE ONLY!).

### Primary Portal URLs (Excavate ALL in Full — ZERO Skimming!)
1. Article: `https://labs.baseten.co/articles/nibbling-open-source-post-training`
2. HF Dataset: `https://huggingface.co/datasets/baselabs/nibbling-environments`
3. HF Model: `https://huggingface.co/baselabs/nibbling`

### Required Excavation Steps (Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal690_baseten_nibbling/`)
1. **Fetch & Read Full Content (Public Only, ZERO CAPTCHA bypass, NO weight downloads — `WEIGHTS=0`!):**
   - Fetch the full article HTML/text at `https://labs.baseten.co/articles/nibbling-open-source-post-training` (use curl/python requests; save stripped text summary, NOT bloated raw HTML).
   - Inspect HF model card, config.json, tokenizer/architecture metadata, files list (NO `.safetensors` downloads!) for `baselabs/nibbling` AND dataset card, schema, splits, sample rows (`<= 20` lightweight rows via HF API / `datasets` or `huggingface_hub` metadata via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or HTTP API) for `baselabs/nibbling-environments`.
2. **`SOP-18` Nested-Link & Portfolio Exhaustion + `SOP-9`/`SOP-10`:**
   - Extract EVERY outbound link from the Baseten article, model card, and dataset card (`depth 1 -> depth 2`, cycle-safe, public only) and save the link DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal690_baseten_nibbling/link_dag.json`.
   - Enumerate the ENTIRE public Hugging Face portfolio of `baselabs` (and `baseten` if linked): ALL public models, datasets, spaces, collections!
   - For EVERY linked GitHub repository (e.g., `basetenlabs/*`, `baselabs/*`, or author repos mentioned in the article): enumerate `isPrivate==false`, default branch, ALL non-default branches, ALL open PRs, license, and key training/RL/environment files (`SOP-9`/`SOP-10`), writing per-repo JSON receipts into `portal690_baseten_nibbling/repo_receipts/`.
3. **Stage A -> Stage B Bare-Operator Dissection (`PORTAL690_EXCAVATION.md`):**
   - Exact architecture, base model, post-training algorithm (GRPO/RLVR/DPO/SFT/curriculum/off-policy/async/rollout-train alignment/quantization/batching/advantage-shaping), environment design, reward structure, verifier architecture, compute budget, hardware/Baseten serving stack, and exact reported benchmarks & ablations!
   - Strip all branding to exact mathematical/systems operators!
   - **Explicit Convergence Analysis (`Law 5`, ZERO smuggling):**
     - Compare directly against our own ML/post-training breakthroughs & tracks:
       (a) `SiliGoedel-V3.3b` / `SGQ4` (`A_safe = min(0, r - r_bar)`, `0/6,561` wrong-answer positive-advantage flip, `B4` orthogonal projection),
       (b) `Portal 683` (`MoEResQ` symmetric 2-limb rollout-train alignment vs asymmetric router-flip collapse, `siliquant#193`),
       (c) `Hone` / `Portal 682` (looped LM recurrence & self-speculation),
       (d) `SiliQuant` (`PC-WSC`, `Mean-Centered FWHT`, `NVFP4`),
       (e) **Actionable Baseten Credit Leverage Plan:** Remember we have practically untouched **Baseten hackathon credits** (`User Request #30`) — identify the single highest `+EV` concrete experiment / deployment / evaluation we could run on Baseten using `nibbling` / `nibbling-environments` or our own `SiliGoedel`/`SiliQuant` models (do NOT spend credits yet — just design the exact preregistered proposal + kill gates!).
       (f) **Upstream / Two-Way Contribution Check (`SOP-23`):** Note any real bugs, missing edge guards, reward-hacking holes, or algebraic improvements in their public code/environments.
4. **Turn-0 Domain-Stripped Interposition (`SOP-19`):**
   - Run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Baseten Labs Nibbling Open-Source Post-Training" --text "<your dense Stage A->B bare-operator abstract>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal690_baseten_nibbling/interpose_p690.json`
   - Document pillar hits, `⧅` 2-point gauge differencing, and `⧇` obstructions.
5. **Exact-$\mathbb{Z}/\mathbb{Q}$ Operator Verification (`verify_portal690_nibbling_ops.py`):**
   - Distill the sharpest quantitative/algebraic operator from the Nibbling post-training/RL/environment formulation (e.g., reward/advantage clipping, importance-ratio / off-policy staleness bound, environment curriculum / pass@k weighting, or GRPO variance/advantage-sign invariance) and verify it in a standalone clean-room exact-$\mathbb{Z}/\mathbb{Q}$ Python script (`0` bare `assert`s, `int`/`Fraction` only, 3x parity `-I -B` / `-I -O -B` / `-I -B -W error`, deterministic `PORTAL690_CERT.json`).
6. **Compact Receipt (`<= 24` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal690_baseten_nibbling_receipt.txt`:**
   Include `TITLE`, `BASE_MODEL`, `POST_TRAINING_METHOD`, `ENV_COUNT_SCHEMA`, `HF_PORTFOLIO_COUNTS`, `GH_REPOS_EXAMINED`, `LINK_DAG_NODES`, `BARE_OPERATORS`, `INTERPOSE_PILLARS`, `INTERPOSE_SHA256`, `BASETEN_CREDIT_PLAY`, `PY_CHECKS`, `PY_3X_PARITY=PASS`, `CERT_SHA256`, `VERDICT=PASS`.

STRICT RULES: WEIGHTS=0 (never download model weights!), public sources only, zero CAPTCHA bypass, zero paid Baseten API calls yet, zero git commits/PRs to external repos.
