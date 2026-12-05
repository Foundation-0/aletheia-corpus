# Brief: Full-Branch Excavation & Domain-Stripped Interposition — `ahrazzle/soko`

## Objective
Excavate PI-submitted portal **`ahrazzle/soko`** and **all its branches and open/closed PRs** (optimization work + formal proofing systems) under Laws 1–5 and SOPs 7, 9, 12, 16, 17, 19, 20, 22.

## Mandatory Hygiene & Privacy Guardrails
- Check `gh repo view ahrazzle/soko --json nameWithOwner,isPrivate,defaultBranchRef,description,pushedAt,url` FIRST.
- **If `isPrivate: true`**: treat source contents as private — keep deep receipts strictly under `$HOME/Projects/expedition/scratch/` and never copy private source/secrets into any public repo.
- Run standalone `gh` / `git` commands cleanly (`0` chained `&&` on unsandboxed network ops if needed), keep context `<300K` (`rg -n`, `<=120L` slices, never dump giant files), `PYTHONDONTWRITEBYTECODE=1`, `0` host-path leaks in durable reports, `WEIGHTS=0`.

## Exact Deliverables
1. **Full-Branch & PR Inventory (SOP-9):**
   - Enumerate ALL branches (`gh api repos/ahrazzle/soko/branches --paginate`), tags/releases, and open/recent PRs (`gh pr list -R ahrazzle/soko --state all --limit 50`), plus local clone/check in `$HOME/Projects/soko` or shallow bare/worktree inspection in `$HOME/.cache/aletheia-snaps/soko_excavate/` (delete snapshot before exiting!).
   - Compare every non-default branch against the default branch (`ahead_by`, `behind_by`, unique files, unique optimization kernels/solvers, unique Lean/Coq/Z3/SMT/formal-proof files, benchmarks, tests).
   - Check for any unverified/partial proofs (`sorry`, `admit`, custom axioms, `decide` tricks), prototype friction vs true structural operators (Law 2), and concrete optimization algorithms (e.g., solver architectures, SIMD/C/Rust/CUDA/PTX kernels, pruning/dominance/hashing/SAT/CP/search/branch-and-bound, formal verification pipelines).
2. **Turn-0 Domain-Stripped Interposition (SOP-19 & SOP-16):**
   - Strip domain vocabulary ("Sokoban"/repo names) to raw mathematical/computational primitives (Stage A -> Stage B invariants).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "ahrazzle/soko" --text "<domain-stripped primitives>" --json` (redirect output to `$HOME/Projects/expedition/scratch/soko_interpose.json` if `>40L`) across all 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma` SOP-16) PLUS active frontiers (`HBRI`, `R1..R13` Reality Spelunking, `aletheia-frontier-specs` Lean 4.36.0, `sili-vertical`).
   - Identify **exact-operator** cross-pollinations (typed objects, morphisms, obstructions — ZERO vocabulary smuggling!) AND any direct upgrade paths for `ahrazzle/soko` itself (e.g., formalizing soundness of its strongest pruning/deadlock/macro/pattern-DB operators in Lean `4.36.0`, or transferring its bitboard/SIMD/branch-and-bound/formal-proof engine operators into `sili-vertical` / `OptiFab` / `aletheia-frontier-specs`).
3. **Steelmanning & Experimentation Queue (SOP-12 & SOP-7):**
   - Write comprehensive structured excavation report to `$HOME/Projects/expedition/scratch/SOKO_PORTAL_EXCAVATION.md` with:
     - Repo metadata (`isPrivate`, default branch, SHA, branch-by-branch table, PR list)
     - Catalog of concrete optimization systems & formal proofing systems across all branches (file paths, exact theorem/kernel counts, verification status, Law-4 novelty/scope tags)
     - Domain-stripped `OPERATOR_CARD_V1` candidates (exact invariants, failure modes, transfer maps)
     - Top 3–5 concrete falsifiable Stage-1 experiments / formalization targets with kill gates & controls.
   - Append concise portal entry to `$HOME/Projects/expedition/cartography/frontier_portals.md` and top steelmanned experiments to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
   - Clean up any temporary clone in `$HOME/.cache/aletheia-snaps/soko_excavate/`.

## Done Criteria
- Verify `$HOME/Projects/expedition/scratch/SOKO_PORTAL_EXCAVATION.md` SHA-256 and confirm `frontier_portals.md` + `EXPERIMENTATION_QUEUE.md` updated cleanly (`0` stray `.pyc`/cache clones left).
- In your FINAL turn, send `post_message` (`<=8L`, `<=1,500 B`, `[done]` with `isPrivate`, branch count, key systems found, top exact-operator transfers, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
