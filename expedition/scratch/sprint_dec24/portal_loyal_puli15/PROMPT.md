# Task: Full Portal Excavation (`SOP-18` / `SOP-19` / `SOP-27`) of `https://loyal.ai/puli1.5`

You are a portal excavation & bare-operator cross-pollination analyst (`vibe/mistral-5-0-flash`, CPU-only `CUDA_VISIBLE_DEVICES=""`). Perform a rigorous, lossless, zero-skim excavation of **`https://loyal.ai/puli1.5`** (and all public depth-1/depth-2 linked artifacts: papers, repos, HF cards, benchmarks, blog posts, technical appendices — zero CAPTCHA/paywall bypass).

## Mandatory Protocol (`SOP-18`, `SOP-19`, `SOP-25`, `SOP-27`, Laws 1–5)
1. **Raw T⁰ Harvest (`SOP-18`):**
   - Fetch `https://loyal.ai/puli1.5` directly (e.g., via `curl -fsSL` or Python `urllib` / `requests`; save raw HTML/text to `raw_t0/puli15_page.html` and clean extracted text to `raw_t0/puli15_text.md`).
   - Extract ALL outbound public links (GitHub repos, Hugging Face models/datasets/spaces, arXiv/PDF papers, eval logs, weights, technical blog posts, author orgs) to a saved DAG `raw_t0/link_dag.json` and excavate depth-1/depth-2 high-signal public targets (`SOP-9` if GitHub repo: check branches & open PRs; `SOP-10`: check author/org public repos & HF org!).
   - Do NOT skim: capture verbatim numbers, architecture choices, training/quant/eval recipes, latency/throughput/memory claims, ablation tables, limitations, and exact failure modes.
2. **Stage A -> Stage B Bare-Operator Distillation (`Law 5`, `SOP-19`):**
   - Strip all brand/marketing labels down to **exact mathematical & systems operators** (e.g. architecture topology, attention/state/routing operator, training/distillation/RL objective, data/curriculum schedule, inference/kernel/quantization constraint, evaluation/calibration metric, scaling/crossover law).
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "loyal.ai/puli1.5 — <operator>" --text "<bare-operator text>" --json` for each distinct core mechanism discovered (save raw JSON receipts under `interpose/`), checking all 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma` `SOP-16`).
   - Reject vocabulary/lexical smuggling: promote ONLY genuine `EXACT_OPERATOR` structural convergences or sharp obstructions!
3. **Steelman, Adversarial Critique & `SOP-27` Recursive Why-Peel:**
   - What did `loyal.ai/puli1.5` actually do differently that produced its headline win (or where are the hidden confounds / caveats / missing controls)?
   - Peel *Why?* layer-by-layer (T1–T4 false-bedrock sieve) down to certified mathematical/hardware/systems bedrock!
   - Identify the **Top 3–5 concrete, falsifiable transfers / learnings** we can immediately fold into:
     - Our Post-Dory frontier model & quantization work (`Spark-X2.6-4B`, `Nemotron-3.5-Decision-8B`, `Dory 2.0`, `SphereMap-v2`, `SiliKernels`, `WD-CSD v6`),
     - Our post-Transformer architecture (`CDQI` / `HoloSphere`),
     - Our systems / evaluation / verification / engineering discipline,
     - Any pure math or domain-adjacent pillar.
   - Check if there is any `SOP-23` upstream contribution opportunity (public repo bug/fix/PR) or HF model worth evaluating on RTX 3080 / M1 Max!

## Deliverables (in `$HOME/Projects/expedition/scratch/sprint_dec24/portal_loyal_puli15/`)
1. `PULI15_EXCAVATION_REPORT.md` (complete raw-grounded technical analysis, verbatim numbers/links, Stage A->B bare operators, `SOP-19` interposition matrix, `SOP-27` Why-Peel, and concrete prioritized action/transfer table).
2. `FINDINGS.md` (`<= 28` lines: exact what `puli1.5` is, verbatim key technical innovations & numbers, `SOP-19` verified convergences, top 3 concrete actionable learnings for our stack, and honest caveats/gaps).
3. `raw_t0/` & `interpose/` receipts preserved on disk.
