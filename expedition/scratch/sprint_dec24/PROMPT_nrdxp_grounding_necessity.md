# Portal Excavation Brief: `https://github.com/nrdxp/grounding-necessity` (`LPI-342`)

You are executing a rigorous, end-to-end Aletheia portal excavation (Laws 1-5, SOP-9, SOP-10, SOP-16, SOP-18, SOP-19, SOP-23, SOP-27) on `https://github.com/nrdxp/grounding-necessity`.

## Hard Guardrails
- ZERO GPU usage (`CUDA_VISIBLE_DEVICES=""`).
- DO NOT open any 3rd-party PRs/issues (`SOP-23` requires PI sign-off; only document concrete candidate contributions if warranted).
- DO NOT read or touch `$HOME/chabi/`, `.env`, SSH keys, or Meta private files.
- Keep all output paths clean and repo-relative in receipts (no `/home/<user>` paths inside markdown receipts meant for reuse; internal scratch paths are fine only in local pointers where needed, better yet use `$HOME/...`).
- Apply **Law 2 (Steelman before falsifying)**, **Law 4 (Honest N0/N1/N2 & Scope Accounting)**, and **Law 5 (Stage A label-stripping -> Stage B exact-operator invariants, ZERO vocabulary smuggling)**.

## Required Execution Steps
1. **Full Repository & Branch/PR Excavation (`SOP-9`):**
   - Inspect `https://github.com/nrdxp/grounding-necessity` via `gh api` and `git clone --mirror` or `git clone` into `$HOME/Projects/expedition/scratch/sprint_dec24/nrdxp_grounding_necessity/repo/`.
   - Enumerate ALL branches (non-`main` vs `main`), ALL open/closed PRs, tags/releases, issues, and commit history.
   - Read the entire repository thoroughly (all source files, proofs, markdown/TeX/Lean/Nix/Python/Rust/etc., tests, benchmarks, figures).
2. **Author-Graph & Outbound Link Excavation (`SOP-10`, `SOP-18`):**
   - Scan `nrdxp`'s public GitHub repositories (`isPrivate == false`) via `gh api users/nrdxp/repos?per_page=100` (and any orgs/collaborators referenced in the repo) for sibling portals, formalizations, tools, or datasets directly related to `grounding-necessity`.
   - Extract all outbound links (papers, arXiv/Zenodo, blogs, sibling repos, Lean/Coq/Nix dependencies) to depth 1->2 (cycle-safe, public-only, zero CAPTCHA bypass) and save the link DAG to `$HOME/Projects/expedition/scratch/sprint_dec24/nrdxp_grounding_necessity/LINK_DAG.json`.
3. **Independent Verification (`Law 3`):**
   - If the repository contains executable code, tests, numerical checks, or formal proofs (Lean/Coq/Agda/SMT/Python), run independent verification (check for `sorry`, axioms, vacuous guards, edge cases, exact rational/integer checks where applicable, `3x -I -B` if Python).
   - If it is a formal argument / philosophy-of-computation / epistemology / agent-foundations / math paper or monograph, formalize its exact definitions, axioms, inference steps, hidden premises, and minimal counterexamples or edge-case obstructions.
4. **Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16`):**
   - Strip all domain labels (Stage A) down to bare mathematical/computational/epistemic primitives (Stage B).
   - Run:
     `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "nrdxp/grounding-necessity" --text "<clean Stage-B summary + key equations/operators>" --json`
     and save its raw JSON output to `$HOME/Projects/expedition/scratch/sprint_dec24/nrdxp_grounding_necessity/INTERPOSE_RAG.json`.
   - Check exact-operator convergences (or sharp obstructions) across our 7 pillars AND active threads:
     * `SiliQuant` / `Weft` / Dory 2.0 `GDP` / `CrystalSpec v7`
     * `HoloSphere` / `SiliKernels` / `SiliSense` / Passive Hardware MCP
     * `math0` / `quotient-lp` / `incentre-lattices` / `Woodbury-Schur` / `LiftedConeDefect`
     * `Aletheia` (claims-lock, verification oracles, epistemic health, adversarial tomography)
     * `Bayt al-Hikma` (`SOP-16` historical formalisms)
     * Active peer threads: Agent Foundations (`lesswrong` intuitions), EIM-1 timed dot-register, Complex $(\omega,\gamma)$ Spinor / Associative Householder-WY / Escapement-Pulsed-NMR!
5. **SOP-27 Retrodictive Future-Back Inversion & Recursive "Why?" Peeling:**
   - Peel the core claim(s) of `nrdxp/grounding-necessity` layer by layer with the T1-T4 false-bedrock sieve down to certified mathematical/computational bedrock (stop at proven bounds, zero hand-waving).
   - Identify any concrete breakthroughs, falsifiable Stage-1 experiments (with kill gates), Lean 4 formalization opportunities (note: pure-math/formal-logic/systems slices can even be routed to `claude-opus-5-6` if `H4`-clean!), or upstream contributions to log in `cartography/UPSTREAM_PR_QUEUE.md`.
6. **Artifacts & Receipts:**
   - Write full detailed report to `$HOME/Projects/expedition/scratch/sprint_dec24/NRDXP_GROUNDING_NECESSITY_RECEIPT.md`.
   - Write compact `<=30L` summary to `$HOME/Projects/expedition/scratch/sprint_dec24/nrdxp_grounding_necessity/FINDINGS.md` (exact claims, verbatim formulas/theorems/code findings, falsifiers, bare form, `file:line` pointers, `N0/N1/N2` tags, top convergences & recommended next actions).
   - Write `SHA256SUMS` in `$HOME/Projects/expedition/scratch/sprint_dec24/nrdxp_grounding_necessity/` covering all generated outputs and verify `sha256sum -c SHA256SUMS`.
   - Update `$HOME/Projects/expedition/cartography/frontier_portals.md` with a concise entry for `nrdxp/grounding-necessity` (`LPI-342`).
