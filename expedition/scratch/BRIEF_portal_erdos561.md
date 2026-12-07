# Brief: Deep Portal Excavation & Formal Audit — rleshner/erdos-561

**Role:** Portal Excavator & Formal Auditor (`portal-erdos561`)
**Target Portal:** `https://github.com/rleshner/erdos-561`
**Output Report:** `$HOME/Projects/expedition/scratch/PORTAL_ERDOS561_EXCAVATION.md`
**Interposition JSON:** `$HOME/Projects/expedition/scratch/INTERPOSE_ERDOS561.json`

## Objectives (Full Aletheia Laws 1-5 + SOP-9/10/16/18/19/22/23)
1. **Repo & GitHub Deep Excavation (SOP-9, SOP-10, SOP-18):**
   - Verify `isPrivate==false`, license, default branch, commit history, stars/forks, CI workflows.
   - Enumerate ALL branches, open/closed PRs, and issues via `gh api` / `gh pr list` / `gh issue list`.
   - Clone into `/tmp/portal_erdos561` (do NOT clone inside `$HOME/Projects/expedition/`). Inspect full directory tree, Lean/Python/C/LaTeX files, README, and linked sources.
   - Scan author `rleshner`'s public GitHub repos (`isPrivate==false`) and check Hugging Face/web links for sibling Erdős/formal-math portals (SOP-10/18).
   - Trace outbound nested links (depth 1->2: ErdosProblems #561, papers, Mathlib/FormalConjectures/Erdos-Lean repos, blog posts; public-only, no CAPTCHA bypass). Save link DAG in report.
2. **Rigorous Formal & Mathematical Audit (Laws 2, 3, 4, 5 — A->B Polymerized Lens):**
   - State the exact mathematical problem (Erdős #561) and what the repo actually claims/proves on its own terms (`OWN_TERMS_FIRST`, zero title-memory!).
   - If Lean files exist:
     - Inspect `lean-toolchain`, `lakefile.*`, imports, `sorry`/`admit`/`axiom`/`native_decide`/`grind`/`decide` usage, and exact main theorem statement(s).
     - Check whether theorem statements faithfully encode Erdős #561 or have vacuity/edge-case/definition-mismatch traps (`Law 2b`).
     - Check which axioms are used (`propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`) — if `lean`/`lake` is available locally and build is fast/lightweight without huge Mathlib download, test carefully, OR do exact static+semantic source inspection (do NOT download multi-GB Mathlib tarballs if missing; check existing `$HOME/.elan` / local Lean `4.36.0` cache first!).
     - Assess whether a **Pure-`Init` Lean `4.36.0` (`0` Choice / `0` Mathlib / literal-`[]`) cert** or constructive witness / strengthening / finite-case verification is feasible!
   - If Python/scripts/LaTeX exist: inspect mathematical soundness, edge cases, exact integer/rational verification opportunities, and potential bugs/gaps.
3. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`):**
   - Strip labels (Stage A -> Stage B) into raw combinatorial/extremal/graph/hypergraph/Ramsey/covering-packing/partition invariants.
   - Run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "rleshner/erdos-561" --text "<domain-stripped primitives + exact operators>" --json > "$HOME/Projects/expedition/scratch/INTERPOSE_ERDOS561.json"`
   - Cross-check hits across all 7 pillars (`math0`, `incentre`, `fractals`, `Bayt al-Hikma` SOP-16, `Aletheia`, `SiliQuant`/`HoloSphere`, `OptiFab`, `S102`).
   - Explicitly separate **exact-operator bridges** from **Law-5 false-bridge rejects**.
4. **Forward-Unlock (`SOP-22`) & Upstream Contribution (`SOP-23`):**
   - Identify concrete `SOP-23` upstream PR opportunities (e.g. Choice-elimination, Pure-`Init` Lean `4.36.0` cert, bug/vacuity fix, constructive witnesses, tighter bounds, CI/axiom audit) and `SOP-22` forward-unlocks (adjacent Erdős problems or `math0` / `HALO` formal benchmark targets).

## Constraints
- Stay `<250K` context (`rg -n`, `<=120L` slices, no unbounded dumps).
- Do NOT touch GPU or download multi-GB caches (`K-06`).
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/PORTAL_ERDOS561_EXCAVATION.md`.
- Clean up `/tmp/portal_erdos561` when done.
- Final turn: call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with report path, short SHA-256, core claim/audit status, top bridges/rejects, and top action) AND `swarm_wait(since=6255)` in the same turn.
