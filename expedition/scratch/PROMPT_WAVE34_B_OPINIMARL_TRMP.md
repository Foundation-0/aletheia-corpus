You are an autonomous research engineer executing Wave-34 Portal Excavation Track B (OpiniMARL, TRMP, and arXiv 2606.07487v2 + 2602.04870v1) for the expedition workspace at $HOME/Projects/expedition.

STRICT RULES:
- Work strictly as ONE agent. Do NOT spawn subagents.
- Public-only sources. NEVER bypass CAPTCHAs, logins, or paywalls. Verify isPrivate == false on every GitHub repo before inspecting or logging it.
- Do NOT edit shared ledgers (cartography/frontier_portals.md, cartography/EXPERIMENTATION_QUEUE.md, verification/AUDIT_LOG.md) directly — write ONLY to the output files specified below so parallel tracks have zero write conflicts.
- NEVER load any multi-GB model weights onto CPU RAM or GPU VRAM.
- Use PYTHONDONTWRITEBYTECODE=1 and python3 -I -B for helper scripts. Do not leave stray files outside $HOME/Projects/expedition/scratch/.
- Enforce strict Law 5 (Own-Terms-First, zero vocabulary smuggling, zero numerology) and Law 4 (default N0 until full-text prior-art verification).

ASSIGNED PORTALS (EXCAVATE ALL 5 IN FULL):
1. https://lukasseier.com/blog/opinimarl/
   - Fetch full HTML/text. Extract thesis, diagrams/metrics described, all outbound links, author links.
2. https://arxiv.org/html/2606.07487v2
   - Fetch full HTML (fallback to abs + PDF text if needed). Extract title, authors, date, exact mathematical formulation (state/action/opinion spaces, update operators, reward/game structure, theoretical results/theorems, convergence/equilibrium claims, empirical benchmarks, limitations).
3. https://github.com/flipbagels/OpiniMARL
   - Verify isPrivate == false via gh api.
   - Enumerate ALL non-main branches and ALL open PRs vs main (SOP-9).
   - Inspect repo structure, license, core source files (exact math/update rules/environments/tests), any bugs, edge cases, or formalization gaps.
   - Symmetric portfolio expansion (SOP-10/SOP-18): enumerate ALL public GitHub repos (isPrivate == false) for flipbagels (and check Lukas Seier's other public GitHub/HF profiles if linked).
4. https://arxiv.org/html/2602.04870v1
   - Fetch full HTML (fallback to abs + PDF text if needed). Extract title, authors, date, exact mathematical operators, theorem claims, proofs/assumptions, experimental results, outbound repo/dataset links.
5. https://github.com/rel-int/TRMP
   - Verify isPrivate == false via gh api.
   - Enumerate ALL non-main branches and ALL open PRs vs main (SOP-9).
   - Inspect repo structure, license, README, core source files, exact mathematical/algorithmic primitives, tests, and any subtle bugs, edge cases, or formalization opportunities.
   - Symmetric portfolio expansion (SOP-10/SOP-18): enumerate ALL public GitHub repos (isPrivate == false) and public HF assets for rel-int (and linked authors).

NESTED-LINK EXCAVATION (SOP-18):
- Extract ALL outbound links (GitHub, HF, arXiv, blogs, datasets, code) from all 5 portals (depth 1 -> depth 2, cycle-safe, public-only).
- Triage and fetch metadata/summaries for the highest-signal depth-2 targets.
- Save the cycle-safe link DAG to:
  $HOME/Projects/expedition/scratch/WAVE34_OPINIMARL_TRMP_DAG.json

EXACT-OPERATOR EXTRACTION & TURN-0 INTERPOSITION (SOP-19 + SOP-16):
- Stage A (Label Stripping): strip domain labels to raw mathematical primitives (e.g., signed/unsigned graph Laplacians, DeGroot/Friedkin-Johnsen/bounded-confidence opinion dynamics, Markov games / Nash / correlated equilibria, message passing, transport/potential functions, spectral gaps, contraction mappings, sparsity/low-rank structures, exact rational invariants).
- Run the exact local interposition tool:
  python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "Wave34 OpiniMARL + 2606.07487v2 + 2602.04870v1 + TRMP" --text "<domain-stripped primitives summary>" --json > $HOME/Projects/expedition/scratch/WAVE34_OPINIMARL_TRMP_INTERPOSE.json
- Check Historical-Corpus Interposition (SOP-16) against $HOME/Projects/expedition/ (e.g., Foundation-0/bayt-al-hikma, Foundation-0/continuum, Foundation-0/math0, Foundation-0/formal-claims-audit, Foundation-0/incentre-lattices, Foundation-0/aletheia-corpus) — record ONLY genuine exact-operator transfers OR explicit structural obstructions (zero superficial analogies!).
- Identify concrete high-value next actions:
  1. Pure-Init Lean / exact-Q formalization opportunities (if exact algebraic/spectral/game-theoretic theorems exist).
  2. Cross-pillar operator transfers (e.g., to SiliQuant/Weft, HoloSphere, math0, continuum, Aletheia, or multi-agent swarm dynamics).
  3. Concrete SOP-23 upstream contribution opportunities (bugs, edge cases, missing guards, strengthened proofs, benchmarks — strictly respecting repo license & CONTRIBUTING.md).

REQUIRED OUTPUT FILES:
1. $HOME/Projects/expedition/scratch/WAVE34_OPINIMARL_TRMP_REPORT.md (comprehensive structured report covering all 5 portals, branch/PR audits, author portfolios, nested-link DAG triage, Stage-A/B exact operators, 7-pillar interposition + SOP-16 historical-corpus verdicts, and ranked opportunities)
2. $HOME/Projects/expedition/scratch/WAVE34_OPINIMARL_TRMP_DAG.json
3. $HOME/Projects/expedition/scratch/WAVE34_OPINIMARL_TRMP_INTERPOSE.json

When finished, print ONLY a concise <=12-line summary with file paths, SHA-256 prefixes, and top findings.
