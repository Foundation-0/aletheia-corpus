# Lossless T0 Portal Excavation & Turn-0 Interposition: `quantizedreza/Computational-Physics` + Dujella `torsquad.html`

## Mission
Perform a fast, thorough, lossless T0 excavation (`SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`) of two new portals using `vibe / mistral-5-0-nano` (keep CPU light `<= 2`, zero GPU `CUDA_VISIBLE_DEVICES=""`), save raw T0 sources locally, run domain-stripped interposition (`portal_ingest_interpose.py`), and produce a crisp excavation brief + top concrete follow-up strikes.

## Target Directory
Save all raw T0 files and brief inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_c/`
- `raw_t0/quantizedreza/`
- `raw_t0/dujella/`
- `EXCAVATION_BRIEF.md` (`<= 65` lines)
- `interpose_hits.json`

---

## Portal 1 — `https://github.com/quantizedreza/Computational-Physics`
1. **SOP-9 (Full-Branch & Open-PR Excavation):**
   - Check default branch, ALL non-default branches, tags, open PRs, and open issues via `gh api`:
     - `gh api repos/quantizedreza/Computational-Physics`
     - `gh api repos/quantizedreza/Computational-Physics/branches`
     - `gh api repos/quantizedreza/Computational-Physics/pulls?state=open`
     - `gh api repos/quantizedreza/Computational-Physics/git/trees/HEAD?recursive=1`
   - Shallow-clone (`git clone --depth 1`) into `raw_t0/quantizedreza/Computational-Physics` (if repo size `< 200 MB`; check `size` field from `gh api` first!).
   - Inspect `README.md`, code languages, physics models, numerical integrators/solvers, PDE/quantum/statistical/classical simulations, and any novel algorithms, bugs, or precision/stability issues (for `SOP-23` upstream PR or `[REDACTED_SECRET:private_org_ref]` convergence!).
2. **SOP-10 (Author-Graph Scan):**
   - Enumerate ALL public repos (`isPrivate==false`) of `quantizedreza`:
     `gh api "users/quantizedreza/repos?per_page=100&type=owner" --jq '.[] | select(.private==false) | {name, description, language, stargazers_count, pushed_at, html_url}'`
   - Save full JSON to `raw_t0/quantizedreza/author_repos.json` and highlight any high-signal sibling repos (quantum, physics, math, ML, GPU/CUDA, PDE, optimization)!

## Portal 2 — `https://web.math.pmf.unizg.hr/~duje/tors/torsquad.html`
1. **Lossless T0 Harvest:**
   - Fetch the raw HTML cleanly via `curl -fsSL "https://web.math.pmf.unizg.hr/~duje/tors/torsquad.html" -o raw_t0/dujella/torsquad.html`.
   - Parse every table row cleanly with a tiny Python script (save structured JSON to `raw_t0/dujella/torsquad_parsed.json`):
     - All 26 Kenku–Momose–Kamienny torsion structures over quadratic fields ($E(K)_{\mathrm{tors}}$: $\mathbb{Z}/m\mathbb{Z}$ for $m=1..16,18$, $\mathbb{Z}/2\mathbb{Z}\times\mathbb{Z}/2m\mathbb{Z}$ for $m=1..6$, $\mathbb{Z}/3\mathbb{Z}\times\mathbb{Z}/3\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z}\times\mathbb{Z}/6\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}\times\mathbb{Z}/4\mathbb{Z}$).
     - Exact current world-record rank $r$, discovery year/authors, and links/curve equations (including recent 2024–2026 records!).
2. **SOP-18 (Depth-1 Outbound Link Triage):**
   - Extract all outbound links on `torsquad.html` (especially Dujella's sibling tables under `~duje/tors/`: e.g. `tors.html` over $\mathbb{Q}$, `torscub.html`, `torsquar.html`, `highest.html`, curve data files, and recent papers!).
   - Save the outbound link DAG to `raw_t0/dujella/outbound_links.json`, fetch the top 1–2 highest-signal sibling index/curve pages (e.g. `tors.html` and the top highest-rank explicit curve equation page if small HTML/text) so we have concrete test curves ready!
   - **Direct Convergence Check with `openai/math` Dec 25, 2026 BSD over Number Fields (`Paper 7` / `Paper 6`):**
     Note explicitly how Dujella's explicit high-rank torsion curves over quadratic fields ($K=\mathbb{Q}(\sqrt{D})$) provide **concrete, high-rank, non-trivial-torsion stress-test benchmarks** for Paper 7's Strong BSD formula over number fields ($\#A(K)_{\mathrm{tors}}\#A^\vee(K)_{\mathrm{tors}}$ denominator, regulator $R_K(A)$, $\mathrm{Sha}(A/K)$, and Paper 5/6/8 Artin twists / quadratic-twist rank jumps!), AND check whether any Dujella record curve has open rank gap (unconditional vs GRH) that connects to BSD/Selmer finite-spanning certificates (Paper 3)!

## Stage 3 — Turn-0 Domain-Stripped Interposition (`SOP-19`)
1. Strip jargon (`Stage A -> B`) from both portals into bare mathematical/computational operators and run:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "quantizedreza Computational-Physics + Dujella torsquad" --text "<bare operators>" --json > interpose_hits.json`
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_c/EXCAVATION_BRIEF.md` (`<= 65` lines) covering:
   - Portal 1 repo inventory, SOP-9 branches/PRs, SOP-10 author graph highlights, bare operators, and any upstream contribution / `definition` / `math0` convergence candidates.
   - Portal 2 exact torsion-vs-rank record highlights (including latest records and exact curve counts), depth-1 outbound DAG summary, bare operators, and concrete convergence with our `openai/math` Dec 25 BSD Why-Peel (`W1`/`W2`) and `math0`/`definition`.
   - Top `portal_ingest_interpose.py` hits across the 7 pillars + top 3 recommended follow-up strikes (specifying `gpt-6.3-astra` vs `claude-opus-5-6` vs `mistral-5-0-flash`).
