# W13-B · Turn-0 Portal Excavation, SOP-19 Interposition & SOP-27 Why-Peel: `modded-nanogpt` + Epoch AI Speedrun Curve (`opencode/subq-savant-1.4-free`)

## Portals (`LPI-214`)
1. `https://github.com/kellerjordan/modded-nanogpt`
2. `https://epoch.ai/data/nanogpt-speedrun-record-time?view=graph`

## Mandatory Protocols (`SOP-7`, `SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`, `SOP-25 × SOP-27`)
**Read-only against GitHub/external sites (ZERO pushes/PRs/CAPTCHA bypasses; public endpoints only).**

### Step 1 · Full Repo, Open-PR, Branch & Author-Graph Excavation (`SOP-9`, `SOP-10`, `SOP-18`)
1. Clone or inspect `https://github.com/kellerjordan/modded-nanogpt` cleanly (e.g., shallow clone into `scratch/lpi206_ml_campaign/modded_nanogpt_repo` OR inspect via `gh api` + git clone so you read REAL full files, ZERO title-memory!):
   - Read the complete **World Record progression table** (`README.md` + `records/` latest entries, especially 2025–2026 breakthroughs!).
   - Read the **latest `train_gpt.py`** (and any companion Triton/CUDA kernels!) in full to extract EVERY active mathematical primitive (optimizer: Muon / Polar Express / NorMuon / Cautious WD / AdamW split; architecture: ReLU² vs SwiGLU, U-Net skip connections, `ve` value embeddings, `x0_lambdas`, `attn_gate`, `smear`, QK-RMSNorm, logit softcapping, sliding-window / FlexAttention, FP8 / mixed precision, zero-init projections, learning-rate/batch/window schedules!).
   - **Enumerate ALL open PRs** (`gh pr list --repo kellerjordan/modded-nanogpt --state open --limit 50 --json number,title,author,updatedAt,url,headRefName`) AND recent merged PRs (`--state merged --limit 40`) AND **ALL non-`main`/`master` branches** (`gh api repos/kellerjordan/modded-nanogpt/branches --paginate --jq '.[].name'`)! Inspect the top highest-signal open PRs (what record attempts, optimizer tweaks, kernel tricks, or failed attempts are live right now!).
   - **Author-Graph Expansion (`SOP-10`):** Enumerate `kellerjordan`'s public repos (`gh repo list kellerjordan --limit 50 --json name,isPrivate,description,pushedAt,url`) and flag any adjacent public tools/repos (e.g., `Muon`, `cifar10-airbench`, etc.) with exact relevance!
2. Inspect **`https://epoch.ai/data/nanogpt-speedrun-record-time?view=graph`** (public page/data fetch via curl/python if publicly accessible without CAPTCHA/bot gate; if JS-rendered or blocked, note honestly without bypassing any gate and extract whatever public JSON/CSV/data URL is exposed, cross-referencing with `modded-nanogpt`'s exact record timestamps and wall times!).

### Step 2 · Turn-0 Domain-Stripped Interposition (`SOP-19`)
1. Strip all brand/paper labels (`Stage A → Stage B`) from the speedrun primitives down to bare mathematical operators (e.g., polar-factor orthogonalization $U V^\top$ / Newton-Schulz iteration, gated residual skip-connections, low-rank / diagonal preconditioning, squared-ReLU sparsity vs SwiGLU Value-branch damping, boundary-layer full-precision protection, FlexAttention block-sparse kernels, FP8 scaling & quantization noise).
2. Run our canonical Turn-0 interposer:
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" \
     --title "modded-nanogpt & Epoch AI NanoGPT Speedrun Record Time" \
     --text "<concise domain-stripped bare-operator abstract of the exact primitives found>" \
     --json
   ```
   Save the exact JSON output to `scratch/lpi206_ml_campaign/SOP19_MODDED_NANOGPT_INTERPOSE.json` and log every Law-5 exact-operator hit or obstruction across our 7 pillars!

### Step 3 · Deep `SOP-25 × SOP-27` Recursive Why-Peeling & Exact Convergence Map
Read our local receipts in `scratch/lpi206_ml_campaign/` (`RECEIPT_W6B*`, `RECEIPT_W7A.md`, `RECEIPT_W7B.md`, `RECEIPT_W10A.md`, `RECEIPT_W11A.md`, `RECEIPT_W12A.md`, `RECEIPT_W12D_MOISSANITE_LXE.md`) and peel **WHY** the speedrun primitives work and how they converge with our own discoveries:
1. **Decompose the Speedrun Time Curve into Bare Operators:** Group the major jumps on the NanoGPT speedrun curve (from 45 min → 2–3 min → latest 2026 record!) by exact mathematical mechanism: (a) spectral optimizer geometry (Muon / Polar Express / NorMuon / hyperball), (b) residual-stream shortcutting & value-injection (`x0_lambdas`, U-Net skips, value embeddings, smear/gate), (c) activation & normalization geometry (`ReLU²` vs `SwiGLU`, QK-RMSNorm, logit softcap, zero-init), (d) precision & systems kernels (FP8, FlexAttention, schedule/batching).
2. **Direct Convergence & Falsifiable Predictions Connecting to OUR Work (`W5-A` → `W12-A` + `SiliQuant` / `SiliGlimmer` / `lxe`):**
   - **Convergence A — `ReLU²` vs. `SwiGLU` & Negative Attn–MLP Opposition:** We proved pretrained `SwiGLU` models run a Value-branch waiting linear damper `W_down diag(silu(W_gate u)) W_up` (`94%` of negative feedback, `17×` weaker in `Hone-Muon` than AdamW, causally load-bearing on prefix positions!). How does `modded-nanogpt`'s **`ReLU²` + `Muon` + `zero-init` + `U-Net skip / x0_lambda / value embeddings`** alter residual outlier pillars (`99.8%` AdamW vs `11.0%` Muon), negative Attn–MLP feedback, and late-layer nonlinear birth (`h23`)?!
   - **Convergence B — Muon Polar Orthogonalization & Quantization / `lxe/inference-optimization`:** We proved Hadamard rotation gives `~0` gain on polar-orthogonalized Muon weights (`0.01441` vs `0.01439`), while `group-16` (`-36%`) and `Cathedral` boundary-layer protection (`-31%` to `-41%`) work! How do `modded-nanogpt`'s latest **FP8 / Polar Express / NorMuon / embed-vs-hidden optimizer split** interact with `SiliQuant` / `Dyadic Cathedral` / `lxe/inference-optimization`?!
   - **Convergence C — Future-Back Inversion (`SOP-27`) & Concrete Unlocks:** Stand in the future where the next record is broken OR where a clean local CPU/small-scale experiment proves a structural law: list **3–5 concrete, falsifiable experiments** (with exact Stage-1 kill gates!) and note any **open-PR gaps or opportunities** in `modded-nanogpt` AND any **reverse learnings for `Moissanite-Labs` & `lxe/inference-optimization`**!
3. **Update `cartography/frontier_portals.md`** (append a concise portal entry for `LPI-214`: `modded-nanogpt` + Epoch AI speedrun curve, `0` `/home/` host paths!).

## Deliverables
1. `scratch/lpi206_ml_campaign/REPORT_W13B_MODDED_NANOGPT_AND_SPEEDRUN.md` — complete excavation, record timeline, `train_gpt.py` operator anatomy, open PRs & non-main branches (`SOP-9`), `kellerjordan` author-graph (`SOP-10`), `SOP-19` interposition table, `SOP-27` Why-Peel with `T1`–`T4` tags, and 3–5 concrete falsifiable experiments + `lxe`/speedrun unlocks!
2. `scratch/lpi206_ml_campaign/SOP19_MODDED_NANOGPT_INTERPOSE.json`
3. `scratch/lpi206_ml_campaign/RECEIPT_W13B_MODDED_NANOGPT.md` (`<=25` lines: latest world-record time & commit/PR, count of open PRs & non-main branches audited, `kellerjordan` repos found, Epoch AI public fetch status, top 3 `SOP-19` hits, top 3 exact-operator convergences & falsifiable next strikes!).
