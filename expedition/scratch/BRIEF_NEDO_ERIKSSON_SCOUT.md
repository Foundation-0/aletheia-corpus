# Worker Brief: `nedo-eriksson-scout` — Portal Excavation, Delta Analysis, Turn-0 Interposition & Exact-Operator Tomography

## 0. Portal Targets (PI Spawn)
### Cluster A — `NEDO` (Jingyu Zhou)
- Web portal: `https://zhoujingyu.com/nedo/`
- Full paper PDF: `https://zhoujingyu.com/nedo.pdf`
- Also perform `SOP-10` Author-Graph Expansion & `SOP-18` Nested-Link Excavation (GitHub repos, HF models/datasets, linked papers/code from `zhoujingyu.com/nedo/` and `nedo.pdf`, cycle-safe, public-only, zero CAPTCHA bypass).

### Cluster B — `Lluis Eriksson` (Meaningful New Activity Delta!)
- New paper portal: `https://airr.science/papers/ARR-2026-4FE2QCMEJY9JV9VJ/`
- Repo 1: `https://github.com/lluiseriksson/THE-ERIKSSON-PROGRAMME`
- Repo 2: `https://github.com/lluiseriksson/frontier-knowledge-hub`
- PI specifically notes: **"we parsed this author's work before but there is meaningful new activity"**.
- First search `$HOME/Projects/expedition/{cartography/frontier_portals.md,verification/AUDIT_LOG.md,studies,scratch}` via `rg -n -i "eriksson|lluis"` to locate our exact prior baseline commit/date/verdict, then do a full **DELTA excavation** (`SOP-9` all branches & open PRs vs `main`, recent commits/diffs, new files, new papers, `SOP-10` all public `lluiseriksson` repos, `SOP-18` nested links).

## 1. Mandatory Discipline & Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (and `SKILL.md` Laws 1–5 + SOPs 9, 10, 12, 16, 18, 19, 22).
- **Strict `H4` (0-Claude on ML/RL/inference/arch/quant/WSP):** Use non-Claude external CLI peers (`qwen/qwen4-max`, `devin` `swe-2-1`, `hermes`, `vibe`) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` if helpful for deep mathematical/code stress-testing.
- **Host Safety (`K-06` Erlang `poolboy`):** Local `MemAvailable` is ~5 GiB (`<12 GiB`) — **DO NOT load heavy GPU/PyTorch models locally!** Keep all downloads, PDF text extraction (`pypdf`/`pdftotext`), exact-arithmetic/SymPy/NumPy toy oracles, and `gh api` / `git ls-remote` / shallow clones strictly lightweight (`<500 MiB` RAM).
- **Context Discipline (`SOP-20`):** Keep slices bounded (`<=120L`), save large scraped artifacts / PDF text / nested link DAGs into `$HOME/Projects/expedition/scratch/portals_nedo_eriksson/` (NEVER inline >4 KiB into chat/board).
- **Zero CAPTCHA bypass / Zero private scraping:** Public endpoints only; if any page is CAPTCHA-gated, report the exact block honestly and pivot to public mirrors/GitHub/PDF.

## 2. Exact Execution Protocol (Laws 1–5)
1. **Raw Portal Ingestion & Excavation (`SOP-9`, `SOP-10`, `SOP-18`):**
   - Download & extract full text/equations/tables/links from `nedo/` and `nedo.pdf` (save to `scratch/portals_nedo_eriksson/`). Inspect any linked GitHub repo (`branches`, `open PRs`, license, code) and author's public repos (`isPrivate==false`).
   - Fetch `ARR-2026-4FE2QCMEJY9JV9VJ` paper page/PDF/metadata + inspect `lluiseriksson/THE-ERIKSSON-PROGRAMME` and `lluiseriksson/frontier-knowledge-hub` via `gh api` (recent commits since our last parse, ALL non-`main` branches, ALL open PRs, new Lean/Python/proof/data modules, and `SOP-10` scan of all public `lluiseriksson` repos).
   - Save nested-link DAG to `$HOME/Projects/expedition/scratch/portals_nedo_eriksson/LINK_DAG.json`.
2. **Stage A -> Stage B Stripping & Turn-0 Interposition (`Law 5` + `SOP-19` + `SOP-16`):**
   - Strip all domain/marketing labels down to exact coordinate-/unit-/radix-free primitives (operators, invariants, bounds, obstructions, complexity, proofs).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` for BOTH clusters (`NEDO` and `Eriksson Delta / ARR-2026-4FE2QCMEJY9JV9VJ`) across all 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma` `SOP-16`) + explicitly cross-check against our fresh overnight breakthroughs (`Caelis` / `Continuum-SiliSphere`, `PC-WSC`, `MathToStat`, `SiliGoedel-Qwen4`, `Platonic WSP`, Horology/Vehicle/F1/Aero/Omni-Roller operators!).
3. **Steelman & Independent 0-Shared-Code Oracle Verification (`Laws 2, 2b, 3, 4`):**
   - For the strongest mathematical/algorithmic claim in **NEDO** and the strongest NEW claim/artifact in the **Eriksson Delta** (`ARR-2026-4FE2QCMEJY9JV9VJ` / `THE-ERIKSSON-PROGRAMME` / `frontier-knowledge-hub`):
     - Separate prototype friction from real mathematical structure (`Law 2`).
     - Write a compact, independent `0`-shared-code exact/empirical oracle (`int`/`Fraction`/`SymPy`/small NumPy or Lean check) in `scratch/portals_nedo_eriksson/oracle_verify.py` (tested `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s) to test whether the core claim holds, breaks, or hides a sharper obstruction/theorem!
     - Assign honest `N0`/`N1`/`N2` novelty tags + scope + minimal counterexamples if any (`Law 4`).
     - If any verified bug, vacuity, or proof improvement is found in a 3rd-party repo, log it in `cartography/UPSTREAM_PR_QUEUE.md` (`SOP-23` — NEVER open a 3rd-party PR without PI sign-off!).
4. **Unlock Horizon, Braiding & Disk-Backed Ledger Updates (`SOP-7`, `SOP-12`, `SOP-22`, `SOP-22b`):**
   - Run/apply `U-1..U-5` unlock horizon & braiding analysis (`A×B` with our active pillars: `SiliStack`, `Caelis`, `PC-WSC`, `SiliGoedel-Qwen4`, `ground0`, `OptiFab`, `Bayt al-Ḥikma`).
   - Update `$HOME/Projects/expedition/cartography/frontier_portals.md`, `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (any steelmanned falsifiable Stage-1 experiments with kill gates + `EV/cost`), `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md`, and `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (timestamped entry + SHA-256, verified via `$HOME/.local/bin/aletheia audit-check`).
   - Write full structured report to `$HOME/Projects/expedition/verification/reports/PORTAL_NEDO_ERIKSSON_DELTA_DEC06.md` and concise receipt to `$HOME/Projects/expedition/scratch/NEDO_ERIKSSON_RECEIPT.md`.

## 3. Completion Protocol (`SOP-17`)
- Post a **`<= 8` line / `<= 1,500 B`** `[done]` summary on the swarm board with report path, SHA-256, key findings/verdicts for BOTH clusters (`NEDO` + `Eriksson Delta`), and top recommended immediate follow-on experiments/cross-org transfers, then immediately call `swarm_wait` (0 `tool_calls=[]`).
