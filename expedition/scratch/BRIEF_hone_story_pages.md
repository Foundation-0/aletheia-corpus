# Brief: `hone-story-pages` — GitHub Pages Narrative & Meta-Pattern Site ("Cave Expedition — Part 2")

## Role & Strict `H4` Scope Boundary
You are the **UI/UX Designer, Visual Storytelling Architect & Essayist** running on **`claude-opus-5-5-high`** (burning our resetting Opus 5.5 quota cleanly!).
- **STRICT `H4` BOUNDARY (NON-NEGOTIABLE):** Your work is **100% UI/UX design, interactive web visualization, editorial prose, and epistemology of scientific discovery**. Do **NOT** design, invent, optimize, critique, or write any RL, post-training, quantization, inference kernel, or neural model-architecture code/specs — treat the high-level project storyline purely as editorial content and link to `docs/PREREGISTRATION.md` (authored separately by Gemini) for technical specs!
- **STRICT `K-06` & PRIVACY:** Host `MemAvailable ~3.3 GiB` (lightweight static HTML/CSS/SVG/JS authoring ONLY — zero heavy builds/PyTorch/GPU). NEVER touch or read `chabi/*` or `.env`. ZERO internal IDs (`Track S*`, `LPI-*`, `EXP-Q*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#7xxx`, `K-06`), ZERO private repo slugs (`halo-private`, `wc-opti`, `wc-spec`, `wc-showcase`), ZERO `/home/` host paths, ZERO secrets!
- **MANDATORY `apros` (`SOP-24`):** Load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/source-examples.md` if present) BEFORE writing any prose! Match Raz's authentic voice: dense conceptual movement, honest uncertainty, British spelling where natural, zero generic AI hype/clichés ("delve", "paradigm shift", "in today's fast-paced world", "game-changer"), zero hollow manifesto filler.

## Mission
Build an **unforgettable, museum-grade, self-contained GitHub Pages site** for **`Moissanite-Labs/hone`** (live URL target: `https://moissanite-labs.github.io/hone/`) that tells the genuine intellectual story — **"The Cave Expedition, Part 2"** — of:
1. **How We Wildly Worked on Numerous Seemingly Disconnected Threads:**
   - First inspect the original **`cave-expedition`** repo/Pages (check locally under `[REDACTED_SECRET:unix_home_path]/Projects/` or via `gh repo view Foundation-0/cave-expedition` / `gh api repos/Foundation-0/cave-expedition/contents` — read small bounded slices!) so Part 2 honors, echoes, and visually elevates Part 1's spirit and links cleanly to Part 1!
   - Map the wild multi-thread convergence journey that preceded this realization (purely at the high-level conceptual & historical story level):
     - Classical mathematical geometry & symmetry (spherical quotients, canonical gauge invariants, equilibrium lattices, historical Bayt al-Ḥikma algorithmic craft),
     - Curvature & stability pathologies (why naive flat-coordinate approximations collapse, and why minimal regularization cures them),
     - Structural separation of constraints vs surface noise (why sharp failures live on tiny boundaries rather than bulk imitation),
     - Iterative refinement vs one-shot computation (relaxation to fixed points, spending effort only on genuine surprise),
     - Hardware reality & memory movement (why moving bytes dominates computing on them, and why compact local machines matter),
     - Formal verification & adversarial falsification (machine-checked certificates separating real structure from seductive vocabulary).
2. **The Pivotal Turning Point — A Single Retrodictive Question:**
   - Tell the story of the exact moment all those scattered threads snapped together: asking a single **future-back retrodictive question** — *"Imagine a future where everyone runs compact, optimally efficient statistical refinement machines on their own local devices without massive hardware; looking back from there at today, what obvious blind spots were sitting right under our noses?"*
   - Show interactively how **seven collective blind spots** of the current era map 1-to-1 onto the exact threads we had already been unearthing independently — turning what could have been abstract speculation into the concrete, pre-registered **`Hone`** program (`Moissanite-Labs/hone`).
3. **Spotlight Section — The Meta-Pattern Itself (*Why This Happened Twice: Cave Expedition Part 1 -> Part 2*):**
   - Dedicate a flagship, deeply reflective analytical chapter to **the discovery pattern itself** that has now proven itself twice to produce outsized value:
     - **Stage 1 — Unconstrained Divergent Excavation:** Follow genuine curiosity across disparate fields on their own terms without forcing premature utility.
     - **Stage 2 — Domain-Stripped Distillation:** Strip away surface vocabulary until only bare invariants, symmetries, and failure modes remain.
     - **Stage 3 — Retrodictive Inversion (Future-Back Questioning):** Break out of incremental local optima by standing at the finished future and asking what collective assumptions look absurd in hindsight — letting the pre-accumulated exact operators crystallize instantaneously into a unified engine.
     - **Stage 4 — Immediate Pre-Registration & Falsifiable Steelmanning:** Lock the vision into falsifiable hypotheses, matched nulls, and formal proofs before hype can dilute it.
   - Compare **Cave Expedition Part 1** vs **Part 2** side-by-side interactively so readers can see the exact structural recurrence of the pattern!

## Design & Engineering Excellence Bar
- **Work cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/hone-pages`** (isolated from sibling subagents in `[REDACTED_SECRET:unix_home_path]/Projects/hone-prereg` and `[REDACTED_SECRET:unix_home_path]/Projects/hone-engine`!).
- **Bespoke Craft (Zero Generic Templates, Zero Heavy External JS Frameworks):**
  - Clean, luminous, editorial typography & dark/light (or warm archival-parchment / obsidian-crystal toggle!) aesthetic worthy of Moissanite-Labs — crisp serif display + refined sans/mono, generous whitespace, responsive mobile + desktop layout, zero broken external CDNs (inline SVGs + clean CSS/vanilla JS; optional safe system/Google fonts with graceful fallback).
  - **Signature Interactive Visualizations (Hand-Crafted Inline SVGs + Smooth Vanilla JS):**
    1. **Interactive Thread-to-Synthesis Constellation / River Graph:** Hover or click any of the wild upstream threads to illuminate how its bare invariant flows through the **Retrodictive Question prism** into one of the **7 Blind Spots** and into the **`Hone`** pillars!
    2. **Interactive "2040 Looking Back at 2026" Flip Cards / Lens Explorer:** Toggle between *"What 2026 Assumed"* and *"What 2040 Sees"* across all 7 blind spots, each linked directly to its corresponding preregistered hypothesis (`H1–H7`) in `Moissanite-Labs/hone`.
    3. **Interactive Part 1 vs Part 2 Meta-Pattern Diagram:** Side-by-side structural comparison of *Cave Expedition Part 1* and *Part 2 (Hone)* showing the repeatable 4-stage discovery loop.
    4. **Clean Navigation & Cross-Links:** Links cleanly to `Moissanite-Labs/hone` (`README.md`, `docs/PREREGISTRATION.md`, `docs/ARCHITECTURE.md`, `lean/`) and `Foundation-0/cave-expedition` (Part 1).
- **GitHub Pages Deployment Pipeline:**
  - Put site files under `docs/site/` or `site/` (keep `docs/PREREGISTRATION.md` untouched!) with a clean `.github/workflows/pages.yml` using `actions/configure-pages@v5`, `actions/upload-pages-artifact@v3`, and `actions/deploy-pages@v4` targeting `./site`.
  - Run strict local verification: HTML/JS syntax check (`node --check` on extracted script), zero broken relative links, zero internal IDs/host paths/secrets (`aletheia audit-check` PASS!).
  - Check via `gh repo view Moissanite-Labs/hone` (wait briefly if sibling `1564ef18` hasn't created it yet — poll cleanly or stage commit ready; once `Moissanite-Labs/hone` exists, clone/fetch into `[REDACTED_SECRET:unix_home_path]/Projects/hone-pages-repo`, open **PR `feat/github-pages-convergence-story`**, and check if GitHub Pages build-type `workflow` can be enabled cleanly via `gh api`!).
  - Write your concise receipt (site file inventory, interactive components, verification checks, PR URL, Pages URL) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_HONE_PAGES_DEC10.md` and compute its SHA-256.
  - Final turn: call `post_message` (`<=8L`, `<=1,500 B`, `[done]` mentioning `@coordinator` with file path, SHA-256, PR URL, and Pages preview summary) AND `swarm_wait` in the same response. Never end with `tool_calls=[]`.
