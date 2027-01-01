# Lossless T0 Excavation + Full `abundant-ai` Org Scan (`SOP-9/10/18/19`): `frontier-rsi.org`, `abundant.ai/research/frontier-rsi` & `github.com/abundant-ai/*`

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_frontier_rsi_oddish/frontier_rsi`.
You have full shell/network access (`curl`, `python3`, `gh`, `git`). Public pages/repos ONLY; ZERO CAPTCHA/anti-bot bypass.

## Exact Excavation Tasks
1. **Lossless T0 Harvest (`SOP-18`):**
   - Fetch `https://frontier-rsi.org/` and `https://www.abundant.ai/research/frontier-rsi` completely (plus any linked technical paper/PDF, leaderboard, eval specs, HF datasets/models, blog posts at depth 1->2). Save extracted T0 texts cleanly.
   - Shallow-clone or thoroughly inspect `https://github.com/abundant-ai/frontier-rsi` (`SOP-9`: enumerate ALL non-main branches and open PRs via `gh api`!). Extract EVERY benchmark task, environment, metric, baseline score, evaluator contract, verification harness, and open challenge!
2. **Full `abundant-ai` Org & Key-Author Public Repo Scan (`SOP-10`, PI explicitly flagged "other repos, very valuable!"):**
   - Enumerate EVERY public repo (`isPrivate==false`) in `abundant-ai` via `gh repo list abundant-ai --limit 100 --json name,description,url,stargazerCount,updatedAt,isPrivate,defaultBranchRef,licenseInfo` (and check primary contributors/authors for adjacent public repos!).
   - For EVERY high-signal public repo under `abundant-ai`, inspect its README, structure, non-main branches, and open PRs (`SOP-9`), and save the complete org & link DAG to `ABUNDANT_AI_ORG_INVENTORY.md`.
3. **Stage A -> Stage B Bare-Operator Extraction (`Law 5`) & 7-Pillar Interposition (`SOP-19`):**
   - Strip all RSI/benchmark labels to exact bare operators: optimization landscapes, search/evolution loops, exact verifier contracts, kernel/math/code/ML problem classes, compression/eval metrics, and failure modes.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "LPI-462 Frontier-RSI & abundant-ai Org Repos" --text "<concise bare-operator summary>" --json` across our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`kernels#114`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`).
   - Identify concrete convergences with our existing breakthroughs (e.g., `openevolve`, `enuminous/rsi`, `Aletheia` Kaizen/vibe-swarm, `math0` extremal/FMM/packing/LP solvers, `SiliQuant`/`kernels#114` inference/kernel optimization, `OptiFab`), AND pinpoint the **TOP 5 highest-EV concrete tasks/benchmarks inside `abundant-ai/frontier-rsi` (and sibling `abundant-ai` repos) where an `ultra`-effort hybrid swarm or our exact-operator toolkits can shatter current SOTA / leaderboard baselines!**
4. **Deliverables:**
   - Write `FRONTIER_RSI_T0_REPORT.md` (full lossless T0 synthesis + every benchmark/repo breakdown + concrete SOTA-shattering opportunities) and a <=14-line `FRONTIER_RSI_RECEIPT.md` (exact repo count, branch/PR count, benchmark task taxonomy, leaderboard gaps, 7-pillar hits, report SHA-256, and TOP 3 immediate ultra-Astra × Flash hybrid swarm attack targets!).
