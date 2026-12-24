# W12-D · Retroactive `Moissanite-Labs` Inference-Optimization Excavation for `lxe/inference-optimization` (`opencode/subq-savant-1.4-free`)

## Mission (PI Directive — Read-Only Retroactive Sweep)
Our industry collaborator invited ALL relevant compute-multiplier and inference-optimization findings into **`https://github.com/lxe/inference-optimization`** (`CC0` license, `899` existing entries). We are opening our first 2-entry PR right now (`hA16BG128` Hamming group-ball quantization + `siliglimmer-cathedral-v1` dyadic Schur cathedral mixed precision).

Now perform a thorough, disciplined **retroactive excavation of the ENTIRE `Moissanite-Labs` GitHub organization** (ALL public repos, **ALL open PRs, and ALL non-`main` branches** per `SOP-9`!) PLUS any local `Moissanite-Labs` work in `expedition/` (`scratch/` / `cartography/` / `verification/`), to identify **every single verified, concrete inference-optimization / compute-multiplier technique** we can push over to `lxe/inference-optimization` in follow-up PRs!

## Explicit Exclusions (Save Time — Do NOT Waste Turns on Timesinks!)
- **SKIP `exo` (and any giant fork/non-inference-optimization repos with huge unrelated content)** as explicitly instructed by PI!
- **SKIP pure abstract math / Lean-only / non-inference repos** unless they contain a concrete, measured LLM/NN inference-optimization kernel, quantization scheme, KV-cache method, routing/pruning method, or verified hardware benchmark!
- **DO NOT push or open any PRs** — this is a read-only retroactive catalog & deduplication run.

## Step 1 · Know the Target (`lxe/inference-optimization`)
1. Inspect `scratch/lpi206_ml_campaign/lxe_inference_opt_repo/AGENTS.md` and directory listing of `scratch/lpi206_ml_campaign/lxe_inference_opt_repo/techniques/` (all category folders and existing technique filenames!).
2. Read `scratch/lpi206_ml_campaign/REPORT_W8B_LXE_INFERENCE_OPT_DOSSIER.md` and `scratch/lpi206_ml_campaign/LXE_PR_DRAFT_READY.md` so you know:
   - What `lxe/inference-optimization` requires for a valid entry (exact frontmatter, benchmark evidence, reproducible public URLs/commits, failure modes/caveats, `CC0` clean prose),
   - What is ALREADY covered in `lxe`'s 899 entries (NO duplicates!), and
   - What is ALREADY submitted in our first PR (`hA16BG128` & `siliglimmer-cathedral-v1`).

## Step 2 · Enumerate & Triage Every Repo, Open PR & Active Branch in `Moissanite-Labs`
1. Enumerate all repos in `Moissanite-Labs` via `gh repo list Moissanite-Labs --limit 100 --json name,isPrivate,description,pushedAt,defaultBranchRef,isFork`.
2. Immediately classify every repo into:
   - **SKIP** (e.g., `exo` or large unrelated forks/timesinks — log 1-line skip reason and DO NOT excavate),
   - **HIGH-SIGNAL INFERENCE/QUANT/KERNEL/OPTIMIZATION** (e.g., `siliquant`, `silikernels`, `siliglimmer`, `holosphere`, `holoemit`, `silisense`, `weft`, `transverse-interp`, `silinkling`, `siliqing`, `optifab`, etc. — whatever actually exists in `Moissanite-Labs`!).
3. For EVERY high-signal public repo (`isPrivate == false`):
   - List **ALL open PRs** (`gh pr list --repo Moissanite-Labs/<repo> --state open --limit 50 --json number,title,headRefName,updatedAt,url`) AND **recently merged PRs** (`--state merged --limit 30`) AND **non-`main` branches** (`gh api repos/Moissanite-Labs/<repo>/branches --jq '.[].name'`).
   - Inspect READMEs, benchmark tables, PR descriptions, receipts, kernels (`CUDA`/`Triton`/`Metal`/`CPU`/`ggml`), quantization algorithms (`PC-WSC`, `H_a = (H + a h_bar I)/(1+a)` Hessian damping, `RoPE-bias` split `R_t(W_k h_t + b_k)`, `SphereMap`, `SiliKernels`, `HoloEmit`, `KV-cache`, `Muon vs Hadamard` quantization law, `Cathedral` layer allocation, `group-16` vs `group-128`, `AWQ`/`GPTQ`/`ExLlama` upgrades, etc.) — reading real code & actual receipts (ZERO title-memory!).
   - Also check `ahrazzle` public Hugging Face model cards / `Moissanite-Labs` links ONLY via already-local `cartography/` or GitHub metadata if relevant.

## Step 3 · Strict Quality & Deduplication Filter (Against `lxe`'s 899 Entries!)
For every candidate technique found:
1. **Exact Mechanism (Stage A→B):** 1-line equation or algorithm (zero marketing buzzwords!).
2. **Deduplication Check vs `lxe/inference-optimization`:** Grep `scratch/lpi206_ml_campaign/lxe_inference_opt_repo/techniques/` for related keywords/filenames — classify honestly as:
   - `NET_NEW_ENTRY` (genuinely absent from `lxe`'s 899 entries),
   - `UPGRADE_EXISTING_ENTRY` (sharp measured improvement / failure mode / counterexample to an existing `lxe` entry — name exact file!), or
   - `ALREADY_COVERED_OR_TOO_RAW` (skip or list what benchmark gap blocks submission).
3. **Evidence & Caveat Audit (Law 4):**
   - Exact measured numbers (KL, PPL, bpw, tok/s, latency, VRAM, energy J/tok, pass/fail rates),
   - Exact public GitHub URL (repo, PR #, branch/commit SHA, file path) — flag if a result currently lives ONLY in an open PR (needs merge or commit-pinned URL) or local scratch (needs org PR first!),
   - Honest failure modes / scope bounds (e.g., synthetic vs real model, `V=512` toy vs `27B`/`30B` production, FP16-block vs end-to-end kernel speed).
4. **Target `lxe` Category & Recommended PR Batching:**
   - Group top candidates into clean 2–4 entry thematic PR batches (e.g., Batch 2: Quantization & Hessian Conditioning; Batch 3: RoPE/KV-Cache & Attention Kernels; Batch 4: Optimizer-Aware Quantization Laws & Hardware Kernels), ranked by **highest community impact × strongest existing public proof**!

## Deliverables
1. `scratch/lpi206_ml_campaign/REPORT_W12D_MOISSANITE_TO_LXE_RETROACTIVE.md` — full repo triage table (including skipped repos with 1-line reason), open-PR & non-main-branch findings, exact deduplication table against `lxe`'s `techniques/`, ranked `NET_NEW_ENTRY` & `UPGRADE_EXISTING_ENTRY` catalog with exact equations, measured numbers, public URLs, caveats, and concrete PR batch plan!
2. `scratch/lpi206_ml_campaign/RECEIPT_W12D_MOISSANITE_LXE.md` (`<=25` lines: total `Moissanite-Labs` repos scanned vs skipped, open PRs & non-main branches audited, count of `NET_NEW_ENTRY` / `UPGRADE_EXISTING_ENTRY` / blocked-by-gap, Top 5 highest-impact immediate candidates with exact numbers & target `lxe` category).
