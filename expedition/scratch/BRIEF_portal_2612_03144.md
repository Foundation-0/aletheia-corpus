# Brief: Deep Portal Excavation — arXiv:2612.03144v1

**Role:** Portal Excavator (`portal-2612-03144`)
**Target Portal:** `https://arxiv.org/html/2612.03144v1`
**Output Report:** `$HOME/Projects/expedition/scratch/PORTAL_2612_03144_EXCAVATION.md`
**Interposition JSON:** `$HOME/Projects/expedition/scratch/INTERPOSE_2612_03144.json`

## Objectives (Full Aletheia Laws 1-5 + SOP-9/10/16/18/19/22/23)
1. **Full Paper & Nested-Link Excavation (SOP-18, SOP-9, SOP-10):**
   - Fetch `https://arxiv.org/html/2612.03144v1` (and `https://arxiv.org/abs/2612.03144` / PDF if needed) via `curl`/`python3` to `/tmp/portal_2612_03144/` (public-only, no CAPTCHA bypass; do NOT dump raw HTML to stdout).
   - Parse title, authors, date, categories, abstract, all section headings, exact definitions, theorems/propositions/lemmas, algorithms, experimental setup, model families, hardware, baselines, quantitative tables, and limitations.
   - Trace ALL outbound nested links (depth 1->2): companion GitHub repos, Hugging Face models/datasets/spaces, project pages, and key referenced artifacts. If a public companion repo exists, inspect its branches, open PRs, license, code fidelity vs paper, and author portfolio (`SOP-9`, `SOP-10`, `SOP-18`). Save link DAG in report.
2. **A->B Polymerized Analysis (`OWN_TERMS_FIRST` + Law 2b + Law 5):**
   - State the paper's core mechanism and claims in its own exact mathematical/algorithmic terms first (zero vocabulary smuggling, zero numerology).
   - Audit critically: missing controls/ablations, hidden assumptions, edge cases, scaling bottlenecks, prototype friction vs real obstructions, and Law-2b steelman/falsification targets.
   - Strip domain labels (Stage A -> Stage B) into raw invariants/operators (spectral, gauge, optimization, quantization, formal verification, search, open-endedness, transport, geometry, etc.).
3. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`):**
   - Run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "arXiv:2612.03144v1 <short title>" --text "<domain-stripped primitives + exact operators>" --json > "$HOME/Projects/expedition/scratch/INTERPOSE_2612_03144.json"`
   - Cross-check hits across our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma` SOP-16) AND active HALO / Blackwell `sm_120` / Meta VLM / Lean `4.36.0` / `GaugeShadow` vectors.
   - Explicitly list **exact-operator bridges** vs **Law-5 false-bridge rejects**.
4. **Forward-Unlock (`SOP-22`) & Upstream Contribution (`SOP-23`):**
   - Propose concrete falsifiable follow-on experiments (with controls, kill gates, and compute tier) and any `SOP-23` upstream PR/replication opportunities.

## Constraints
- Stay `<250K` context (`rg -n`, `<=120L` slices, parse HTML via small helper script in `/tmp/portal_2612_03144/`).
- Do NOT touch GPU or load large ML models (`K-06`).
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/PORTAL_2612_03144_EXCAVATION.md`.
- Clean up `/tmp/portal_2612_03144` when done.
- Final turn: call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with report path, short SHA-256, paper title/core primitive, top bridges/rejects, and top action) AND `swarm_wait(since=6255)` in the same turn.
