# Brief: Deep Portal Excavation + Peer Hypothesis Steelman/Falsification — leanncd, lemma, & "Addressable Math Space"

**Role:** Formal Methods & Mathematical Foundations Excavator (`portal-formal-codesign`)
**Target Portals:**
1. `https://arxiv.org/html/2612.04311v1` + `https://github.com/mit-zardini-lab/leanncd`
2. `https://arxiv.org/html/2612.04288v1` + `https://github.com/Fortuna-laboratories/lemma/`
3. **Peer Hypothesis (SOP-12):** *"What LLMs are converging on is the idea that the space of all mathematical operations stops being something that mathematicians search through (slow, trial-and-error guided by intuition) and becomes something that's addressable (immediate, true by construction, mechanical)"*

**Output Report:** `$HOME/Projects/expedition/scratch/PORTAL_FORMAL_CODESIGN_EXCAVATION.md`
**Interposition JSON:** `$HOME/Projects/expedition/scratch/INTERPOSE_FORMAL_CODESIGN.json`

## Objectives (Laws 1-5 + SOP-9/10/16/18/19/22/23)
1. **Excavate BOTH Paper+Repo Pairs (`SOP-9`, `SOP-10`, `SOP-18`):**
   - For `mit-zardini-lab/leanncd` + `2612.04311v1` AND `Fortuna-laboratories/lemma` + `2612.04288v1`:
     - Verify `isPrivate==false`, license, branches, open PRs, issues, CI, commit history, author/org public portfolios (`mit-zardini-lab`, `Fortuna-laboratories`), and outbound nested links (depth 1->2).
     - Clone into `/tmp/portal_leanncd` and `/tmp/portal_lemma` (clean up `/tmp` when done; never clone into `$HOME/Projects/expedition/`).
     - Fetch arXiv HTML into `/tmp/portal_formal_papers/` and parse with a small Python script (no raw HTML dumps to stdout).
     - Audit Lean/code strictly (`OWN_TERMS_FIRST`, Law 2b, Law 3): check `lean-toolchain`, `lakefile`, `sorry`/`admit`/`axiom`/`native_decide`/`grind`, `Classical.choice` vs Pure-`Init` Lean `4.36.0`, vacuity, benchmark fidelity, and real capabilities vs hype.
2. **Steelman AND Adversarially Stress-Test the Peer Hypothesis (`Law 2`, `Law 2b`, `Law 5`):**
   - **Steelman:** Precisely characterize the mathematical regimes where operations genuinely become *addressable* (indexed/canonical/compositional/true-by-construction — e.g. monotone co-design functors, algebraic rewrite algebras like `HoloIR`, finite-group/Boolean/bent-function lattices `RM(1,4)`, decidable equational/linear-arithmetic theories, verified library retrieval/type-directed synthesis, Pure-`Init` constructive certificates).
   - **Sharp Obstruction / Refutation Boundary:** Precisely characterize where "addressable & immediate" BREAKS mathematically (Gödel/Church/Rice undecidability, proof-length super-exponential blowup / Frege/EF barriers, non-canonical abstraction/definition invention, NP/PSPACE witness search, semantic vs syntactic equivalence — why *search* cannot vanish globally, only shift to *indexing/factoring/composing* the addressable skeleton!).
   - **Neo-Lab Innovation Synthesis:** How does the **exact Addressability Compiler** (turning chaotic search spaces into *addressable, type-/algebra-indexed, Pure-`Init`-verified compositional operators* — fusing `leanncd` + `lemma` + our `M3 Aletheia-Loom` `HoloIR` + `P417` `import all`) become an acquisition-grade neo-lab engine?!
3. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`):**
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "leanncd + lemma + Addressable Math" --text "<domain-stripped primitives>" --json > "$HOME/Projects/expedition/scratch/INTERPOSE_FORMAL_CODESIGN.json"`
   - Separate verified **exact-operator bridges** (`Aletheia`, `math0`, `holoemit`/`M3 Aletheia-Loom`, `OptiFab`, `Bayt al-Hikma` `SOP-16`) from **Law-5 false-bridge rejects**.
   - List concrete `SOP-23` upstream PR opportunities and `SOP-22` forward-unlocks.

## Constraints
- Stay `<240K` context (`<=120L` slices, no huge dumps), zero GPU touch (`K-06`), clean up `/tmp/portal_*` when done.
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/PORTAL_FORMAL_CODESIGN_EXCAVATION.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with report path, SHA-256, core audit of `leanncd` & `lemma`, Addressability Boundary verdict, and top Neo-Lab unlock) + `swarm_wait(since=6269)` in the same turn.
