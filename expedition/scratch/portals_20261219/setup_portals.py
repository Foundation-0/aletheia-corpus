#!/usr/bin/env python3
"""Register LPI-169 (d3lefts, theslyprofessor, thomasprellberg) and generate 3 portal prompts."""
from pathlib import Path
import json
from datetime import datetime, timezone

HOME = Path.home()
EXP = HOME / "Projects" / "expedition"
OUT = EXP / "scratch" / "portals_20261219"
OUT.mkdir(parents=True, exist_ok=True)

INBOX = EXP / "cartography" / "PI_INBOX.jsonl"
LEDGER = EXP / "cartography" / "PI_IDEAS_LEDGER.md"

ts = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

existing_ids = set()
if INBOX.exists():
    for line in INBOX.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            existing_ids.add(json.loads(line).get("id"))
        except json.JSONDecodeError:
            pass

if "LPI-169" not in existing_ids:
    entry = {
        "id": "LPI-169",
        "kind": "portal",
        "ts_utc": ts,
        "text": "Math portal excavation on GitHub users d3lefts, theslyprofessor, and thomasprellberg (full public repos, non-main branches, open PRs, nested links, Turn-0 domain-stripped interposition across 7 pillars).",
        "status": "ALIVE",
        "active_operators": [
            "github-author-graph-excavation",
            "branch-and-open-pr-audit",
            "stage-a-b-operator-interposition",
            "nested-link-dag-mining"
        ],
        "pointers": [
            "https://github.com/d3lefts",
            "https://github.com/theslyprofessor",
            "https://github.com/thomasprellberg",
            "scratch/portals_20261219/SUMMARY_d3lefts.md",
            "scratch/portals_20261219/SUMMARY_theslyprofessor.md",
            "scratch/portals_20261219/SUMMARY_thomasprellberg.md"
        ]
    }
    with INBOX.open("a", encoding="utf-8") as f:
        f.write(json.dumps(entry, ensure_ascii=False) + "\n")
    print("APPENDED LPI-169 to PI_INBOX.jsonl")
else:
    print("LPI-169 already in PI_INBOX.jsonl")

ledger_txt = LEDGER.read_text(encoding="utf-8") if LEDGER.exists() else ""
if "LPI-169" not in ledger_txt:
    block = (
        "\n### LPI-169 — Math Portals: GitHub Users `d3lefts`, `theslyprofessor`, `thomasprellberg` (`ALIVE`)\n"
        f"- **Logged:** {ts} | **Kind:** `portal` | **Status:** `ALIVE` (3 parallel `vibe/mistral-5-0-mini` excavations dispatched)\n"
        "- **Portals:** `https://github.com/d3lefts`, `https://github.com/theslyprofessor`, `https://github.com/thomasprellberg`\n"
        "- **Protocol:** Full public-repo census (`isPrivate==false`, SOP-10), non-default branches + open PRs (SOP-9), outbound link triage (SOP-18), and Turn-0 Stage A->B domain-stripped interposition via `tools/portal_ingest_interpose.py` against `epistemic_rag.sqlite` (SOP-19).\n"
        "- **Outputs:** `scratch/portals_20261219/{EXCAVATION,SUMMARY}_{d3lefts,theslyprofessor,thomasprellberg}.md`\n"
    )
    with LEDGER.open("a", encoding="utf-8") as f:
        f.write(block)
    print("APPENDED LPI-169 to PI_IDEAS_LEDGER.md")
else:
    print("LPI-169 already in PI_IDEAS_LEDGER.md")

TEMPLATE = """You are conducting a thorough, disciplined Aletheia Method math portal excavation on GitHub user `{user}` (`https://github.com/{user}`).

Follow these exact steps efficiently (batch shell commands to stay well within turn/time limits):

1. **Author Profile & Full Public Repo Census (SOP-10):**
   - Run `gh api users/{user}` (bio, blog/website, company, public_repos, followers).
   - Fetch ALL public repos (paginate if >100):
     `gh api --paginate "users/{user}/repos?per_page=100&type=owner&sort=updated"`
     Filter strictly to `private == false`. Record name, fork status, language, stars, pushed_at, license, homepage, description, default_branch. Also check public gists (`gh api users/{user}/gists`) and public org memberships (`gh api users/{user}/orgs`) if relevant.

2. **Deep Inspection of Math / Verification / Science / High-Signal Repos (SOP-9 & SOP-18):**
   - For every non-trivial / original / math / Lean / Coq / Isabelle / Python / physics / combinatorics / number-theory / ML repo (and any notable forks with ahead commits):
     - Enumerate ALL branches (`gh api repos/{user}/<repo>/branches`) and compare non-default branches against the default branch.
     - Enumerate ALL open PRs (`gh api "repos/{user}/<repo>/pulls?state=open&per_page=30"`) and recent closed/merged PRs (`state=closed&per_page=10`) plus recent commits (`commits?per_page=10`).
     - Fetch `README.md`, file tree (`git/trees/<default_branch>?recursive=1` bounded), and inspect the core mathematical files (Lean theorems, `sorry` counts, axioms, Python proofs/solvers, papers/PDF links/TeX/notebooks).
     - Record outbound links (arXiv, blog/homepage, Zenodo, HuggingFace, collaborator GitHub repos) per SOP-18. If a homepage/blog has math notes or paper lists, fetch public text cleanly (zero CAPTCHA bypass).

3. **Law-5 Domain-Stripped Turn-0 Interposition (SOP-19):**
   - Strip domain vocabulary to bare mathematical operators/invariants (e.g., generating functions, kernel method, lattice walks, Schur complements, transfer matrices, Lean formalizations, Erdős problems, q-series, minimax LPs, spectra, analytic continuation, etc.).
   - Run the local interposer tool (do NOT pass `--rag-db`):
     ```bash
     python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" \
       --title "GitHub portal {user}" \
       --text "<concise bare-operator summary of {user}'s key math structures and open problems>" \
       --json
     ```
   - Inspect the top interposition hits across our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`, `math0`/`quotient-lp`/`incentre`/`point-charges`/`continuum`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`) and separate genuine exact-operator seams from vocabulary-only false positives (Law 5).

4. **Steelman & Unlock / Convergence Triage (Laws 2, 4, SOP-22, SOP-23):**
   - Identify:
     (a) **Verified/Reusable Theorems or Artifacts** (exact file paths, commit SHAs, theorem names, `sorry`/axiom status).
     (b) **Open Problems / `sorry`s / Unresolved Obstructions** we could potentially close using our `abc-improved`, `incentre-lattices`, `continuum` (Schur/Krein/TapTripod), `math0` (Strassen/CAT(0)/Selberg/Erdős), or DAZE machinery.
     (c) **Exact-Operator Convergences** (tagged honestly: `EXACT`, `CONDITIONAL`, or `NO-TRANSFER`) with specific target repos (`Foundation-0/math0`, `Foundation-0/continuum`, `Foundation-0/fractals`, `Moissanite-Labs/...`).
     (d) **Upstream Contribution Opportunities** (`SOP-23`: real bugs, missing proofs, `sorry` closures, or speedups — READ-ONLY for now, do NOT open any PR or comment on GitHub!).

5. **Deliverables (MUST WRITE BOTH FILES):**
   - Full detailed report: `{out}/EXCAVATION_{user}.md`
   - Compact executive summary (`<= 30 lines`, hard cap!) for coordinator triage: `{out}/SUMMARY_{user}.md`
     Format of `SUMMARY_{user}.md`:
     - Line 1: `# {user} — Portal Excavation Summary`
     - Profile + public repo count + top math repos (with stars, lang, pushed_at, non-default branches, open PRs)
     - Core mathematical operators (Stage A->B bare forms)
     - Exact-operator convergences & interposition hits (`EXACT` / `CONDITIONAL`)
     - Top 2-3 high-leverage strike candidates (falsifiable kill gate + target repo)
     - Pointer to `EXCAVATION_{user}.md`

Do NOT modify any git repo or post anything to GitHub. Only read public GitHub APIs/files and write the two report files above.
"""

for user in ("d3lefts", "theslyprofessor", "thomasprellberg"):
    p = OUT / f"PROMPT_EXCAVATE_{user}.md"
    p.write_text(TEMPLATE.format(user=user, out=str(OUT)), encoding="utf-8")
    print(f"WROTE {p.name}")
