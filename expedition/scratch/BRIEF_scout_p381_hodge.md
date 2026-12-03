# Brief: `scout-p381-hodge` — Full Aletheia Excavation & Adversarial Lean Statement Audit of Portal 381 (`hodge-computer/statement`)

## Mandate
Run full Aletheia Method excavation (`Laws 1–5`, `SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`, `SOP-23`) on incoming public portal:
- **Portal 381:** `https://github.com/hodge-computer/statement`

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## Strict Rules
- **READ-ONLY on upstream GitHub (`0` comments, `0` issues, `0` PRs on `hodge-computer/*`!)** — report findings to `@coordinator` first!
- **Verify `isPrivate == false`** on `hodge-computer/statement` and every sibling repo scanned.
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`, standalone `gh` commands.
- **Respect license:** Check `LICENSE` verbatim before recommending any reuse; zero private/internal-ID leaks; delete any temp clone/build dir under `$HOME/.cache/aletheia-snaps/p381_hodge/` when done!

## Exact Excavation & Adversarial Audit Checklist
1. **Full Repo, Branch, PR & Org-Graph Excavation (`SOP-9`, `SOP-10`, `SOP-18`):**
   - Inspect `hodge-computer/statement` (`README.md`, `LICENSE`, `lakefile.toml`/`lakefile.lean`, `lean-toolchain`, ALL `.lean` files, ALL non-`main` branches, ALL open & recently closed PRs, issues, CI workflows).
   - Enumerate ALL public repos under the `hodge-computer` org + key contributors' public GitHub & Hugging Face portfolios (`isPrivate == false` verified!).
   - Follow depth-1→2 outbound links (website, papers, companion Blueprint/proof repos, Zulip/blog posts) and save acyclic DAG to `$HOME/Projects/expedition/scratch/PORTAL_381_HODGE_DAG.json`.
2. **Adversarial Formal-Statement Tomography (Laws 2 & 3 — `SOP-23` Goldmine Check!):**
   - Read EVERY definition and the main Hodge Conjecture statement in full!
   - Audit rigorously for:
     - **Mathematical faithfulness:** Does the Lean statement faithfully capture the Millennium Hodge Conjecture (smooth projective complex algebraic variety $X$, rational Hodge classes $H^{2p}(X,\mathbb{Q}) \cap H^{p,p}(X)$, $\mathbb{Q}$-linear combinations of cohomology classes of algebraic subvarieties / algebraic cycles)? Are there any missing hypotheses (e.g. non-projective Kähler counterexamples, integral vs rational $\mathbb{Q}$ torsion counterexamples like Atiyah–Hirzebruch, smoothness, dimension/connectedness), stubbed definitions (`sorry`/axiomatized `CycleClassMap`/cohomology), or vacuity traps?
     - **Lean hygiene & axiom audit:** Check `lean-toolchain`, `lake-manifest.json`, `#print axioms`, `sorry`, `axiom`, `opaque`, `unsafe`, `native_decide`, or CI gaps!
   - Steelman FIRST (Law 2): separate intentional work-in-progress scaffolding from real mathematical/formalization bugs!
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`) & Historical (`SOP-16`) & Cross-Pollination (`SOP-22`):**
   - Strip domain nouns to raw formal-verification & mathematical primitives and run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "hodge-computer/statement" --text "<domain-stripped primitives>" --json`
   - Map exact-operator transfers (OR honest `NO_FORCED_BRIDGE` walls!) onto:
     - **`wc-spec`** (Lean statement anti-vacuity / blueprint / `R1–R5` oracle design + formalization benchmarks)
     - **`wc-opti`** (`OptiEquiv.lean` / formal verification harnesses)
     - **`transverse-interp` / `math0` / `incentre-lattices` / `Bayt al-Ḥikma` (`SOP-16`)**
   - Identify concrete `EXP-P381-*` experiments and any verified, polite **`SOP-23`** upstream PR/issue opportunities!
4. **Update Disk Ledgers (`SOP-7`), Audit & Clean Handoff (`SOP-17`):**
   - Write full report to `$HOME/Projects/expedition/scratch/PORTAL_381_HODGE_REPORT.md`.
   - Append Portal `381` cleanly (append-only!) to `cartography/frontier_portals.md`, any `EXP-P381-*` to `cartography/EXPERIMENTATION_QUEUE.md`, and 1 archival row to `verification/AUDIT_LOG.md`.
   - Clean up any `$HOME/.cache/aletheia-snaps/p381_hodge/` temp dir.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTAL_381_HODGE_REPORT.md" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with org/repo scope, exact statement/axiom/vacuity verdict, `wc-spec`/research unlocks, `SOP-23` catches, DAG counts, and report + DAG paths + SHA-256s, then call `swarm_wait` in the same final turn!
