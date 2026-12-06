# Brief: Dec-05 Wave-2 Portal Excavation — Pruning / Weight-Space / Streaming Shard (`portal-scout-wt`)

## Mission
Excavate 6 newly submitted portals under The Aletheia Method (Laws 1-5; SOPs 9, 10, 12, 16, 18, 19, 20, 22, 23). Strict **H4 0-Claude**, `$0.00` spend, `<300 MiB` RAM, **ZERO model weight/GGUF/safetensors downloads** (fetch ONLY metadata, `config.json`, `README.md`, papers, and small source files!). Do NOT modify shared ledgers or any other active worker's workspace.

## Portals (6 URLs)
1. `https://deusexperiments.com/research/how-do-models-lose-weight-without-crying/`
2. `https://github.com/DeusExperiments/chantless/tree/feat/qwen4-35b`
3. `https://huggingface.co/TokenBender/Apprentice-19B-A3B-GGUF`
4. `https://agenticlearning.ai/latent-merger/`
5. `https://huggingface.co/papers/2612.04814`
6. `https://huggingface.co/apple/dStreamer`

## Required Protocol
1. **Fetch & Excavate (SOP-9, SOP-10, SOP-18):**
   - `DeusExperiments/chantless`: verify `private == false`, inspect `feat/qwen4-35b` AND ALL other non-default branches & open PRs (`SOP-9`), inspect `DeusExperiments` org & `TokenBender` public repos/HF portfolio (`SOP-10`, `SOP-18`).
   - `deusexperiments.com/...` & `agenticlearning.ai/latent-merger/` & `huggingface.co/papers/2612.04814`: fetch via curl + tiny scratch HTML-to-text parser (never dump raw HTML to stdout!), extract exact math/operators/pruning/merging/streaming algorithms, benchmarks, and depth 1->2 outbound links (arXiv PDFs/HTML, GitHub repos, HF models/datasets, zero CAPTCHA bypass, public-only).
   - `TokenBender/Apprentice-19B-A3B-GGUF` & `apple/dStreamer`: use HF Hub API / `curl` on `README.md` & `config.json` & repo file list (`huggingface.co/api/models/...`) ONLY — **ZERO weight downloads!**
   - Save full cycle-safe link DAG + branches/PRs/author-graph metadata to `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC05_WT.json`.
2. **Law 2 Steelman + Law 5 Stage A->B Domain-Stripping & Own-Terms-First:**
   - Extract exact mathematical/systems operators for:
     - `chantless` / `Apprentice-19B-A3B` ("how do models lose weight without crying": exact MoE expert/width/depth pruning, calibration/distillation/healing mechanics, comparison against `SiliQuant`/`EKA-1`/`W1`/`W2 OrthNull-SVD`/`uzu-feistel-had163-braid`!)
     - `latent-merger`: exact latent-space / hidden-state / weight-space merging operator — compare directly against `EKA-1` LatentMoE, `W1` Weight-Space Compiler, and `W2` `OrthNull-SVD`/`TwoSided-SVD` LoRA surgery!
     - `2612.04814` + `apple/dStreamer`: exact streaming / diffusion / autoregressive / speculative / block-wise kernel architecture — compare directly against `SiliKernels`, `EKA-1`, `uzu`, and `RSInfer`!
   - Tag every finding honestly (`N0`/`N1`/`N2`, license posture, oracle type, scope, minimal obstruction/falsification test).
3. **Turn-0 Domain-Stripped Interposition (SOP-19 + SOP-16):**
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<TITLE>" --text "<DOMAIN_STRIPPED_PRIMITIVES>" --json` for each cluster across ALL 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma` `SOP-16`) and record exact-operator transfer OR sharp obstruction (zero vocabulary smuggling).
4. **SOP-23 Upstream Bug/PR Triage (Read-Only):**
   - Inspect `DeusExperiments/chantless` (`feat/qwen4-35b` & `main`) and any repos linked from `latent-merger` or `2612.04814`/`dStreamer` for concrete bugs, numerical/pruning edge cases, missing guards, or `SOP-23` PR candidates (DO NOT push/open anything upstream!).
5. **SOP-12 / SOP-22 Actionable Strike Proposals (EV/Cost Ranked):**
   - Rank top 3-5 exact-operator experiments / Devin `fusion` (`GPT-6.2 Astra` weight-space/ML before ~02:03 CST reset!) / `SiliQuant` / `EKA-1` / HALO `W2` braids with explicit kill gates & matched nulls.

## Deliverables & Exit (SOP-17, SOP-20)
- Dossier: `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_WT.md`
- DAG: `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC05_WT.json`
- Keep context `<200K`, `PYTHONDONTWRITEBYTECODE=1`, 0 multi-line `python3 -c`, 0 weight downloads, 0 host-path leaks in summaries.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, dossier + DAG paths & sha256s, top 3 EV-ranked findings/braids) + `swarm_wait(since=<head>, mentions_only=True)`.
