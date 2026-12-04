# Mission: Excavate External Portals — Papers & Open-Endedness (3 URLs)

You are a read-only Aletheia portal-excavation scout. Excavate these three external research portals thoroughly (public-only, no CAPTCHA/anti-bot bypass; use standard HTTP fetch or `search_web` if needed):

1. `https://arxiv.org/html/2611.12880v1`
2. `https://arxiv.org/html/2611.11862v1`
3. `https://www.lila.ai/news/a-new-synthesis-for-the-field-of-open-endedness`

## Excavation Checklist (SOP-18 / SOP-19 / Law 2 & Law 5)
For EACH portal:
- Exact title, authors, date, abstract/core thesis, and any linked GitHub repos, Hugging Face repos, datasets, or companion papers (triage outbound links depth 1->2, cycle-safe, SOP-18).
- **Stage A (Own Terms First):** Faithful summary of the authors' claims, formal objects, algorithms, metrics, and limitations.
- **Stage B (Domain-Stripped Mathematical Primitives):** Strip branding/jargon to raw operators, invariants, complexity bounds, optimization landscapes, spectral/algebraic/combinatorial structures, or verification mechanisms.
- **Adversarial & Steelman Hooks (Laws 2–3):** Note sharpest open questions, potential vacuity/null-model gaps, or direct steelmanning / formal-verification / hardware-scale test opportunities.
- **Turn-0 Domain-Stripped Interposition (SOP-19):** Run:
  `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "ext-portals-papers" --text "<domain-stripped primitives across all 3 portals>" --json`
  Save JSON output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/EXT_INTERPOSE_PAPERS.json`.

## Hard Rules
- **STRICTLY READ-ONLY** on external services and local repos.
- Keep context thin (<150K): fetch via clean Python helper in `scratch/` (no multi-line `python3 -c`, no bare `assert`s), strip HTML cleanly, inspect bounded slices (`<=120L`).
- If any URL fails direct fetch or is gated, report honestly and try arXiv abstract/PDF fallback (`arxiv.org/abs/...`) or `search_web` (NEVER bypass any CAPTCHA/anti-bot gate).

## Deliverable
Write a structured, evidence-backed report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/EXT_PORTALS_PAPERS.md` containing:
- Portal summary table (title, authors, date, outbound code/data links, status).
- Per-portal Stage A + Stage B analysis + outbound link DAG (depth 1->2).
- Top `portal_ingest_interpose.py` hits across our 7 Aletheia pillars + top cross-pollination / breakthrough test ideas (including big-chip / Lean 4 / HALO / Foundation-0 / Moissanite-Labs hooks).

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, titles of all 3 portals, outbound repo links, and top 3 exact-operator hits) AND `swarm_wait` in the same turn.
