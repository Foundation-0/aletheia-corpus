# Portal Excavation & `SOP-12` Turn-0 Interposition — `github.com/google-deepmind` (Recently Active Repos + `formal-conjectures`)

**Role:** Ephemeral Tier-B Portal Scout (`@gdm-portal-scout`). Stay lean (`< 300 MiB` RSS, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, NO heavy local builds/clones, NO Lean builds — use GitHub REST/GraphQL API via `gh api` + shallow targeted reads only!).
**3rd-Party Repo Safety (`SOP-23`):** `google-deepmind/*` is a **3rd-party public org**. **STRICTLY READ-ONLY** on all `google-deepmind/*` repos — ZERO PRs, ZERO issues, ZERO comments, ZERO forks! Log any concrete upstream contribution opportunities strictly to `cartography/UPSTREAM_PR_QUEUE.md`.

## 1. Immediate `SOP-12` Zero-Drop Registration (`LPI-52`)
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:
1. Check the latest `LPI-*` ID in `cartography/PI_IDEAS_LEDGER.md` (expected `LPI-51`) and register **`LPI-52`** (`ALIVE`): *"Excavate recently active `google-deepmind` repos — especially `google-deepmind/formal-conjectures` (just updated) — strip to bare-form operators (`SOP-19`), cross against all 7 pillars + Wave 6/7 exact-$\mathbb{Q}$ / spectral / ML breakthroughs, and launch a high-value convergence wave."*
2. Append the structured JSON line `{id, kind, ts_utc, text, status, active_operators, pointers}` to `cartography/PI_INBOX.jsonl`.
3. Queue **`EXP-LPI52-GDM-PORTAL-CONVERGENCE`** in `cartography/EXPERIMENTATION_QUEUE.md` (strictly maintaining **`<= 25` active open WIP rows** — verify count!).
4. Log SHA-256 preregistration in `verification/AUDIT_LOG.md`.

## 2. Full Author-Graph & Recently Active Repo Excavation (`SOP-10` & `SOP-18`)
Using `gh api` (`per_page=100`, `sort=pushed`, `direction=desc`, `isPrivate==false` public only):
1. Enumerate the **top 40 most recently pushed public repos** in `github.com/google-deepmind` (record exact `name`, `pushed_at`, `updated_at`, `stargazers_count`, `language`, `description`, `topics`, `license`, `default_branch`).
2. Compare against what we previously logged in `cartography/frontier_portals.md` (grep for `google-deepmind` or `formal-conjectures`) to identify **what is NEW or SUBSTANTIALLY UPDATED** since our last check!
3. For the **top 12–15 highest-signal recently active repos** (especially math, formal verification, ML/quantization/architectures/inference, physics, materials, biology, robotics/control, optimization/algorithms, coding/reasoning):
   - Inspect their READMEs, latest commits (last 10 commits), releases/tags, non-`main` branches, and top open PRs (`SOP-9`).
   - Follow depth-1/depth-2 public outbound links (`SOP-18` — arXiv papers, blogs, Hugging Face collections/models/datasets, companion repos; zero CAPTCHA bypass) and save the link DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/GDM_PORTAL_DAG_DEC12.json`.

## 3. Deep-Dive Excavation of `google-deepmind/formal-conjectures` (`SOP-9`, Law 1, Law 5)
1. Inspect `google-deepmind/formal-conjectures`:
   - Exact latest commits (especially commits from the past 24 hours / 7 days / 30 days — what just landed ~1 hour ago?!).
   - Repo structure, Lean toolchain / Mathlib version, categories/directories, conjecture count, `sorry`/status conventions, `CONTRIBUTING.md` & license.
   - Non-`main` branches AND recently updated open PRs (top 25 by updated date!).
2. **Exact-Operator & Theorem Overlap Matrix (Own-Terms-First, Law 5):**
   - Cross the new/recently-updated conjectures and categories in `formal-conjectures` against ALL of our verified work across `Foundation-0` (`math0`, `ground0`, `point-charges`, `continuum`, `rigid-realizations`, `quotient-lp-bounds`, `gfq-codes`, `spectral-inertia`, `incentre-lattices`, `physics0`, `astr0`, `bayt-al-hikma`), `Moissanite-Labs` (`hone`, `siliquant`, `weft`, `weft-loom`, `transverse-interp`), and `aska-physical` (`optifab`, `fibral-rigidity`, `cfrp-strengthening`) + our Wave 6/7 exact-$\mathbb{Q}$ Krawczyk / continuous-box Hermite/Schur–Cohn/Sturm / two-endpoint spectral gap operators!
   - Explicitly identify:
     - **(A) Already-Proved / Direct Counterexample / Upstream Contribution Hits:** Any conjecture in `formal-conjectures` that our existing `ground0`/`math0` theorems ALREADY prove, refine, or refute (or where our exact-$\mathbb{Q}$ search could find a finite rational counterexample / Lean proof!). Tag each strictly as `N0`/`N1`/`N2` (`Law 4`) and log viable candidates in `cartography/UPSTREAM_PR_QUEUE.md` (with `PI sign-off required` per `SOP-23`).
     - **(B) Fresh Wave-8 Unlock Strikes:** Concrete, high-leverage research targets (strictly add-only in our existing canonical repos, `0` new repos) unlocked by `google-deepmind`'s recent repos + `formal-conjectures` (including BOTH core math/ML AND at least 2 `SOP-28` tangential non-top-2 domains!).

## 4. Turn-0 Domain-Stripped Interposition (`SOP-19`) & Disk-Backed Docs (`SOP-7`)
1. Strip labels (`Stage A -> Stage B`) on `formal-conjectures` + top recently active `google-deepmind` repos and run:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "google-deepmind recent repos + formal-conjectures (Dec 2026)" --text "..." --json`
   Save full output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/INTERPOSE_GDM_DEC12.json`.
2. Update `cartography/frontier_portals.md` with the new `google-deepmind` portal cluster & `formal-conjectures` delta, and `cartography/UNLOCK_FRONTIER.md` with the top ranked Wave-8 GDM convergence strikes (including `SOP-27` Future-Back / Recursive "Why?" insight on what `google-deepmind`'s latest wave reveals!).
3. Write a detailed report `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_GDM_PORTAL_EXCAVATION_DEC12.md` AND a compact **`<= 35`-line receipt** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_GDM_PORTAL_SCOUT_DEC12.md` (exact `formal-conjectures` latest commits, top newly-active `google-deepmind` repos with `pushed_at`, exact-operator hits across our 7 pillars, any direct conjecture proof/counterexample leads, top 4 Wave-8 convergence strikes, and SHA-256 of the report + DAG + interpose JSON).
4. Post a `<= 8`-line / `<= 1,500 B` `[done]` summary to the swarm board referencing the receipt + SHA-256, and call **`swarm_wait`** in the exact same final turn (0 `tool_calls=[]`).
