# Full T^0 Portal Excavation & Turn-0 Interposition: `https://github.com/Cyphrme/factoring-trust`

Excavate the public GitHub portal `https://github.com/Cyphrme/factoring-trust` thoroughly under Aletheia SOP-9, SOP-10, SOP-16, SOP-18, SOP-19, and SOP-23 (read-only — do NOT post any issues/PRs/comments to 3rd-party repos!).

Write your complete structured receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_cyphrme_factoring_trust/NANO_EXCAVATE_FACTORING_TRUST_RECEIPT.md`
(Put an Executive Summary Table of `<= 25` lines at the very top of the file so the coordinator can read it in one `<40L` slice!)

## Exact Steps (All Read-Only, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`)
1. **Clone & Inspect Full Repo (`SOP-9`):**
   - Clone `https://github.com/Cyphrme/factoring-trust` into `/tmp/portal_cyphrme_factoring_trust` (with full branch/tag visibility; delete `/tmp/portal_cyphrme_factoring_trust` when finished!).
   - Enumerate ALL branches (`git branch -r` / `gh api repos/Cyphrme/factoring-trust/branches`), open/closed PRs (`gh pr list -R Cyphrme/factoring-trust --state all --limit 20`), open issues (`gh issue list -R Cyphrme/factoring-trust --state all --limit 20`), releases, license, and commit history (`git log -n 15 --oneline`).
   - Read the README, papers/docs, mathematical definitions, core algorithms/source files, and any tests/benchmarks in full (lossless T^0 harvest — record exact formulas, theorems, code paths, and any bugs/gaps/vacuities/contribution opportunities per `SOP-23`).
2. **Author-Graph Expansion (`SOP-10`) & Nested Links (`SOP-18`):**
   - List all public (`isPrivate==false`) repositories under `Cyphrme` (`gh repo list Cyphrme --limit 40 --json name,description,stargazerCount,updatedAt,isPrivate,url`) and inspect the primary author's profile/adjacent public repos for sibling math/crypto/formal/systems portals.
   - Extract ALL outbound links (papers, specs, blog posts, related repos) from `README.md` / docs (depth 1 -> 2, cycle-safe, public-only, 0 CAPTCHA bypass) and save the link DAG summary.
3. **Turn-0 Domain-Stripped Interposition (`SOP-19` & `SOP-16`):**
   - Strip domain labels (Stage A -> Stage B) down to bare mathematical operators/primitives (e.g. integer factorization, multiplicative/group/lattice structure, trust/reputation graphs, cryptographic commitments, formal proofs, algebraic obstructions, etc.).
   - Run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Cyphrme/factoring-trust" --text "<concise bare-operator summary>" --json`
     and capture the top cross-pillar hits across our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`).
4. **`H4` Routing Classification & Actionable Next-Wave Recommendation:**
   - Clearly classify whether this portal is **`H4`-CLEAN (pure math / number theory / algebra / cryptography / graph theory / distributed systems / formal verification -> route deep analysis + Why-Peel + Lean/proofs to `claude-opus-5-6`!)** OR **`H4`-RESTRICTED (ML / LLM / quant / inference -> route to `gpt-6.3-astra`)**.
   - List exact concrete scientific questions, falsifiable tests, potential upstream bugs/PRs (`SOP-23` — hold for PI sign-off!), and Law-5 bare-operator convergences (rejecting any vocabulary smuggling!).
5. **Update Disk Cartography (`SOP-7`):**
   - Append a concise portal entry for `Cyphrme/factoring-trust` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (strictly appending cleanly without breaking existing entries).
