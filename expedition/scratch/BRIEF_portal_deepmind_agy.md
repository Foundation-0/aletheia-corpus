# Brief: Deep Portal Excavation & Aletheia Merge Blueprint — DeepMind Scientific Data Curation & Citation Verification with Google Antigravity

**Role:** Portal Excavator & Aletheia Systems Architect (`portal-deepmind-agy`)
**Target Portal:** `https://deepmind.google/blog/scientific-data-curation-citation-verification-with-google-antigravity/`
**Output Report:** `$HOME/Projects/expedition/scratch/PORTAL_DEEPMIND_AGY_EXCAVATION.md`
**Interposition JSON:** `$HOME/Projects/expedition/scratch/INTERPOSE_DEEPMIND_AGY.json`

## Objectives (Full Aletheia Laws 1-5 + SOP-9/10/16/18/19/22/23)
1. **Full Blog & Nested-Link Excavation (SOP-18, SOP-9, SOP-10):**
   - Fetch the blog post (via `curl`/Python into `/tmp/portal_deepmind_agy/` and/or `search_web` if dynamic JS; public-only, no CAPTCHA bypass; never dump raw HTML to stdout).
   - Extract full architecture, authors, date, case studies, scientific datasets curated, citation verification workflow, failure modes caught, quantitative accuracy/recall/precision results, and Antigravity primitives used (skills, workflows, subagents, artifacts, rules, MCP/tools, verification loops).
   - Trace ALL outbound nested links (depth 1->2): GitHub repos, released Antigravity skills/workflows/templates, arXiv papers, datasets, benchmarks, Google DeepMind repos (`isPrivate==false`, branches, open PRs, licenses, `SOP-9`/`SOP-10`). Save exact link DAG in report.
2. **Exact Architectural Diff vs `aletheia` (`OWN_TERMS_FIRST` + Law 2b + Law 5):**
   - Inspect our own Aletheia architecture concisely (`<=120L` slices, `ls` only on `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/` and `$HOME/.gemini/config/plugins/aletheia-research/` — DO NOT dump `AGENTS.md` or huge files!).
   - Compare side-by-side:
     - **What DeepMind's workflow adds that Aletheia lacks or under-automates** (e.g., automated primary-source citation-to-claim verification, DOI/arXiv/PDF passage grounding, scientific dataset schema/provenance curation, Antigravity native workflow integration).
     - **Where Aletheia already exceeds it** (zero-shared-code exact oracles, Pure-`Init` Lean `4.36.0`, `100%` `--guards` mutation gates, blinded multi-arch external CLI audits, Law-2b anti-vacuity, Law-5 anti-smuggling, phantom-supplement `\embedfile` detection like `P416` `arXiv:2612.03144v1`, `SOP-16` historical primary-source checks).
   - Design a concrete, zero-bloat **Aletheia Merge Blueprint** (exact CLI command / verifier module / skill / `aletheia diagnose` check / Law-4 citation-grounding gate + how it integrates with `P416` phantom-supplement catching and `P417` `erdos-561` `import all` audit!).
   - Also evaluate **Neo-Lab Acquisition Resonance**: how merging/surpassing DeepMind's own Antigravity scientific-verification workflow interacts with our active Neo-Lab Moonshots (`HUNT_FRONTIER_WALLS.md`, `HUNT_OPERATOR_COMBOS.md` — read concise summaries only if helpful).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`):**
   - Run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "DeepMind Scientific Data Curation & Citation Verification (Antigravity)" --text "<domain-stripped primitives + exact operators>" --json > "$HOME/Projects/expedition/scratch/INTERPOSE_DEEPMIND_AGY.json"`
   - Explicitly separate genuine **exact-operator bridges** from **Law-5 false-bridge rejects**.

## Constraints
- Stay `<220K` context, zero GPU touch (`K-06`), clean up `/tmp/portal_deepmind_agy` when done.
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/PORTAL_DEEPMIND_AGY_EXCAVATION.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with report path, SHA-256, what DeepMind actually shipped, concrete Aletheia merge spec, and acquisition resonance) + `swarm_wait(since=6268)` in the same turn.
