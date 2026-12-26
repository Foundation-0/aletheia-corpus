# W8-B: Two-Way Cross-Pollination Scout & Verified Contribution Plan for `lxe/inference-optimization` (LPI-212)

**Goal:** The maintainer of `https://github.com/lxe/inference-optimization` has invited us to share our compute-multiplier findings and inference optimization techniques into `lxe/inference-optimization` as a two-way cross-pollination stream.
**DO NOT open a PR or push to GitHub yet!** First perform full `SOP-9` (branches + open/merged PRs), `SOP-18` (structure + outbound links), and `SOP-23` (`CONTRIBUTING.md` + license + formatting conventions) excavation, extract reverse learnings for OUR stack, and produce a concrete, high-signal, zero-fluff PR blueprint grounded ONLY in verified reproducible artifacts.

## Step 1 — Clone & Excavate `lxe/inference-optimization`
1. Clone `https://github.com/lxe/inference-optimization` (shallow or full, read-only exploration) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/lxe_inference_opt_repo`.
2. Inspect via `gh` CLI (public read-only):
   - Repo metadata (`license`, default branch, stars/forks, description, topics)
   - All branches (`gh api repos/lxe/inference-optimization/branches`)
   - Open and recent merged PRs (`gh pr list -R lxe/inference-optimization --state all --limit 20`)
   - Open issues (`gh issue list -R lxe/inference-optimization --limit 20`)
   - Complete file tree, `README.md`, `CONTRIBUTING.md` (if present), and representative technique entries/benchmarks/docs so we match `lxe`'s EXACT schema, tone, citation format, and technical bar!
3. Also check `lxe`'s public repos (`SOP-10` author graph, `isPrivate==false`, bounded top 15) for sibling inference-optimization tools/benchmarks.

## Step 2 — Inventory Our Verified Compute-Multiplier & Inference-Optimization Breakthroughs
Cross-reference ONLY **live-verified, reproducible, real-hardware or exact-proof findings** from our public repos (`Moissanite-Labs`, `siliconcordat`, `Foundation-0`) and `scratch/lpi206_ml_campaign/`:
1. **Dyadic `2^j` Schur Gauge + Normalized `PC-WSC` (`H_a = H + a I`) + `DRQ` BF16 Refit + Asymmetric Entry-Dominant Cathedral Mixed-Precision (`Moissanite-Labs/siliglimmer`, `Moissanite-Labs/siliquant`):**
   - Exact live 29.78B `Muse-Glimmer-1.5-30B` H200 numbers (`312/312` = 100% wins vs PC `-23.32%`, SQ `-21.93%`, searched SQ `-16.42%`, `4.4927 bpw`, exact cold reload, `16,384`-tok KL `0.05377`, `124.59 Hz` NVML; plus `Qwen3.5-9B` `507.9k -> 24.53` 3-bit, `siliquant#143/#144` `hA16BG128 KL=0.01787`).
2. **Entry-Shell / `L0 QK` Protection & Cathedral Gate Sensitivity (`Moissanite-Labs/transverse-interp#34`, `W4-A`, `W5-A`, `W7-A`):**
   - Why entry/exit layers dominate 4-bit quantization fragility (`45x–270x` sphere-lock vs radial sensitivity at entry, `105x` L0 radius explosion under Muon + small embeddings, `6,439x` fragility drop & `4.2x` L0 4-bit PTQ KL drop from shell-matched embeddings, `26x` Muon 4-bit KL drop from sparing `L0 QK` alone, `4/4` cells improved by Cathedral 5-bit).
3. **Exact Linear-Algebraic / Kernel Compute Multipliers (check exact public repo citations in `Moissanite-Labs`, `siliconcordat`, `Foundation-0`!):**
   - `S220/S222` Affine-Rotate (`R_t(W_k h_t + b_k) = R_t(W_k h_t) + R_t(b_k)`, `2.09–2.56 bpw`), `SiliKernels` / `Weft` / `HoloEmit` / `SiliSense`, `P537` Kronecker sensitivity (`5.03x` top-1), and `FL&Sch` Faddeev–LeVerrier $O(N^3) \to O(N d^2)$ exact operator pushforward (`2.5M×`/`522k×` on exact multi-body reductions) — include ONLY items with verifiable public URLs/commits and exact reproduced numbers!

## Step 3 — Reverse Cross-Pollination (What `lxe/inference-optimization` Teaches US!)
Extract the top 5–8 highest-signal techniques, kernel tricks, benchmarks, or open problems in `lxe/inference-optimization` that can upgrade OUR `siliglimmer`, `siliquant`, `SiliKernels`, or interpretability probes (apply Law-5 exact-operator check — no label smuggling!).

## Deliverables
1. Full Dossier & Exact PR Blueprint: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W8B_LXE_INFERENCE_OPT_DOSSIER.md` (including exact target file paths inside `lxe/inference-optimization`, proposed PR structure, license/contributing checklist, reverse learnings for our stack, and zero internal IDs/host paths!).
2. Compact Receipt (<=30 lines): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W8B_LXE.md`
