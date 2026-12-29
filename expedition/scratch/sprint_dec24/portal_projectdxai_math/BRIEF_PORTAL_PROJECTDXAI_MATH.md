# Full Portal Excavation, Author-Graph Expansion, SOP-12 Registration & Turn-0 Interposition: `github.com/projectdxai/math`

Execute a complete, lossless T⁰ portal excavation of `https://github.com/projectdxai/math` and its parent org/user `projectdxai`, following Aletheia SOP-9, SOP-10, SOP-12, SOP-16, SOP-18, SOP-19, SOP-23, and LPI-346.

Working directory for all artifacts:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/`

## Step 1: Full-Branch, Open-PR & Lossless T⁰ Excavation (`SOP-9`, `LPI-346`)
- Verify `gh auth status` and inspect `projectdxai/math` via `gh api`:
  - Repo metadata (license, default branch, description, topics, stars, homepage, created/pushed timestamps, `isPrivate == false`).
  - ALL branches (`repos/projectdxai/math/branches?per_page=100`) and commits ahead of default branch on every non-default branch.
  - ALL open PRs and recent closed PRs (`pulls?state=all&per_page=100`), ALL open issues (`issues?state=open&per_page=100`), and releases.
  - Clone `https://github.com/projectdxai/math` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/repo_math` (shallow `--depth 1` first; fetch non-default branches if any exist; delete `.git` or keep clean, DO NOT leave binaries/weights).
  - Enumerate the COMPLETE file tree, read README(s), theorem lists, proof files, Lean/Coq/Python/TeX/Markdown papers, scripts, and benchmarks WITHOUT skimming! Save a complete manifest of every file/problem/theorem/claim (with file paths, line ranges, axiom/sorry counts if Lean, and exact claims).

## Step 2: Author-Graph & Nested-Link Expansion (`SOP-10`, `SOP-18`)
- Enumerate ALL public repos (`isPrivate == false`) of `projectdxai` (`gh api users/projectdxai/repos?per_page=100 --paginate` and/or `orgs/projectdxai/repos?per_page=100 --paginate`, plus org members/contributors on `projectdxai/math` if public).
- For every public repo under `projectdxai`, log name, description, language, license, pushed_at, non-default branches count, open PRs count, and relevance.
- Extract all outbound links (arXiv, Hugging Face, blog posts, companion GitHub repos, Lean/Palomar/OEIS/Erdős/MO references) from `projectdxai/math` README/docs and save the link DAG to `PORTAL_LINK_DAG.md` (public links only, zero CAPTCHA bypass).

## Step 3: Turn-0 Domain-Stripped Interposition (`SOP-19` & `SOP-16`)
- Strip labels (Law 5 Stage A -> B) to raw mathematical operators, proof techniques, verification engines, algebraic/combinatorial/analytic structures, and invariants.
- Run:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "projectdxai/math" --text "<domain-stripped summary of exact objects, operators, and problems>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/interpose_hits.json`
- Also cross-check explicitly against our active frontier pillars:
  1. `Foundation-0/math0` (`QldpcHook`, `KrawtchoukZero`, `EIM-1`, `A380592`, `FMM` ternary, `OpenAI 8-paper` Why-Peels, `formal-conjectures`)
  2. `SiliQuant`/`SphereMap`/`Weft`/`kernels`
  3. `HoloSphere`/`SpinorFlow`/`Continuum`
  4. `Aletheia` verification/Lean/audit pipelines
  5. `Foundation-0/bayt-al-hikma` historical corpus (`SOP-16`)
- For every hit, state the EXACT typed object/map/obstruction (zero vocabulary smuggling!) AND flag:
  - any high-EV frontier open problem or theorem worth a deep `opus-5-6` / `gpt-6.3-astra` SOP-27 Why-Peel or formalization strike,
  - any concrete verifiable defect, sorry/axiom leak, broken test, or improvement candidate for upstream contribution (`SOP-23`, checking LICENSE & `CONTRIBUTING.md` first!).

## Step 4: SOP-12 Living Registration (All 5 Files, Exact Next LPI ID)
- Read the tail of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and `PI_INBOX.jsonl` to find the exact next unused `LPI-NNN` ID.
- Register this portal cleanly across ALL 5 files (minimal surgical appends ONLY, preserving exact formatting):
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl`
  3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`
  4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (check open WIP count; keep `<= 25` open WIP rows!)
  5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` (append SHA-256 preregistration receipt of the excavation report).
- If any verified upstream contribution candidates emerge, also note them cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` as `CANDIDATE` (do NOT push or open any PR/issue yet!).

## Deliverable
Write a crisp, high-density synthesis report (`<= 120` lines, with full tables/inventory in `PORTAL_INVENTORY.md` if larger) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/PROJECTDXAI_MATH_REPORT.md`
containing:
- Repo/org summary (exact commit HEAD, license, branches, PRs, issues, all public `projectdxai` repos)
- Complete lossless T⁰ index of contents (problems, theorems, proofs, Lean/code/papers, sorry/axiom counts)
- Exact Stage A->B bare operators + `portal_ingest_interpose.py` hits across our 7 pillars
- Top 3 concrete next actions (frontier math Why-Peel / formalization / upstream PR candidates) with kill gates
- Exact `LPI-NNN` assigned and confirmation of all 5 SOP-12 files updated + SHA-256 hashes.
