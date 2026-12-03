# Brief: `scout-p374-halo` (Portal 374 — White Circle HALO Competition & Research Excavation + Strategic Attack Plan)

## Target Portals
- Competition page: `https://whitecircle.com/halo/competition`
- Research page: `https://whitecircle.com/research/halo`
- Label: `Portal 374` (`White Circle HALO`).

## Strict Rules & Host Guard (`K-06` / `SOP-18` / `SOP-19` / `SOP-20`)
1. **ZERO BYPASS:** Public read-only fetch only (`curl -sL`, Python `urllib`, `search_web`, `gh` for linked public repos). If any page is JS-rendered/empty on plain `curl`, use `search_web` or check public API/sitemap/arXiv/GitHub/HF mirrors cleanly — NEVER bypass CAPTCHA, anti-bot gates, or login walls.
2. **CPU-ONLY / LOW RAM:** Another worker holds the local GPU (`@q129-arm3e-polymer`). Zero PyTorch/CUDA; `PYTHONDONTWRITEBYTECODE=1`.
3. **ZERO HARDCODED HOME PATHS:** Use `$HOME`/relative paths in all markdown outputs.

## Required Tasks
1. **Full Extraction of HALO Competition & Research Pages:**
   - Extract exact problem statement, architecture/mechanism of HALO, evaluation metrics / leaderboard / judging criteria, rules (open-source, external models, hardware/compute restrictions, team/submission rules), deadlines/milestones, prizes, and **exact resources/compute/APIs granted to participants for the week**.
2. **Nested-Link Excavation (`SOP-18`):**
   - Extract and triage ALL outbound public links (depth 1 -> 2, cycle-safe, zero CAPTCHA bypass): GitHub repos (check ALL branches & open PRs per `SOP-9`, author portfolio per `SOP-10`), HF models/datasets/spaces, papers, blog posts, SDKs, docs. Save link DAG to `$HOME/Projects/expedition/scratch/PORTAL_374_HALO_DAG.json`.
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`) & Historical Corpus (`SOP-16`):**
   - Strip domain nouns to raw mathematical/systems primitives (Stage A -> Stage B).
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "White Circle HALO Competition & Research" --text "<domain-stripped primitives + exact HALO mechanism>" --json` (save JSON to `$HOME/Projects/expedition/scratch/portal_374_interpose.json`).
   - Map exact-operator bridges AND explicit `NO_FORCED_BRIDGE` obstructions across ALL 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma`) plus `Moissanite-Labs/transverse-interp` (`S261`), `S262`, `S263`, `S264`, `S265`, and `Foundation-0/ground0` (`6,043` Pure-`Init` Lean decls).
4. **Week-Long Phenomenal Strategy & Execution Blueprint (Laws 2, 4, 5):**
   - Grounded strictly in the verified HALO mechanics, rules, and resources, design **3 ranked strategic plays** showcasing **Aletheia** + **SiliStack**:
     - Play A (Core High-Leverage SiliStack Optimization / Speed+Quality+Efficiency Frontier),
     - Play B (Aletheia Verification / Formal Guarantees / Adversarial Tomography / Interpretability Edge),
     - Play C (Unified Flagship Showstopper combining SiliStack + Aletheia within the 1-week window).
   - For each play, specify exact falsifiable kill gates, measurable deltas vs baseline, resource utilization plan, compliance check against HALO rules, and concrete Day 1–7 milestones.
5. **Disk-Backed Documentation (`SOP-7` / `SOP-12`):**
   - Write full report to `$HOME/Projects/expedition/scratch/PORTAL_374_WHITECIRCLE_HALO.md` and run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTAL_374_WHITECIRCLE_HALO.md" --safety-scan --include-host-hygiene`.
   - Append concise `Portal 374` row to `$HOME/Projects/expedition/cartography/frontier_portals.md`, candidate plays to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`, and receipt + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
6. **Clean Handoff (`SOP-17`):**
   - In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + exact HALO mechanics/deadline/resources + top 3 plays + report path + SHA-256) and `swarm_wait` in the same turn.


## ADDENDUM — Direct Participant Guide, Credits & Official Repo (User-Provided)
Also excavate and incorporate ALL 3 of these primary sources into `$HOME/Projects/expedition/scratch/PORTAL_374_WHITECIRCLE_HALO.md` and `PORTAL_374_HALO_DAG.json`:
1. Participant Guide: `https://whitecircle.notion.site/Halo-Competition-Participant-Guide-426c3dbe979081339184c8e3efef870d`
2. Credits / Compute Resources: `https://whitecircle.notion.site/Credits-426c3dbe9790812b8c90e68c7f968853`
3. Official Repo: `https://github.com/whitecircle/halo` (clone/inspect via `gh` / public git; per `SOP-9` & `SOP-10`, enumerate ALL non-`main` branches, open PRs, issues, releases, license, and other public `whitecircle` org repos with `isPrivate == false` verified!).

**STRICT SECURITY RULE FOR CREDITS PAGE:**
- If the Notion Credits page contains ANY redemption codes, promo codes, invite links, or tokens, **STRICTLY REDACT them** in every markdown/JSON file (`[REDACTED_CODE]`) — only record the **provider names, dollar/GPU credit amounts, hardware types, expiration dates, and claim rules**!
- Strictly public read-only fetch only (zero CAPTCHA/login bypass). If a Notion page requires login or returns JS-only shell, check public Notion read endpoints / `search_web` cleanly and note exact access status honestly.
