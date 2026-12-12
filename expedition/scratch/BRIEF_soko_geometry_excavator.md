# Brief: `soko-geometry-excavator` (`SOP-9` Full-Branch & Open-PR Excavation of `ahrazzle/soko` for `LPI-28`)

PI specifically pointed out (`2026-12-11`): **`ahrazzle/soko`** likely contains formally verified systems for mapping geometries and pathways directly useful for **`LPI-28`** (automated 100%-accurate construction blueprint reading -> measurements -> quotes via exact vector/character representations), and explicitly instructed: **"make sure to check open PRs for latest work" (`SOP-9`)**.

## Confidentiality & Hygiene Guardrails
- Do NOT touch `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/` or Dropbox (zero client data in this worker!).
- Keep context `<250K` (`rg -n` + `<=120L` slices), obey `H4` (`0` Claude on RL/quant/inference), and NEVER leak host paths or secrets into public files.

## Mission (4 Concrete Deliverables)

### 1. Full Repository, Non-`main` Branch & Open-PR Enumeration (`SOP-9`)
- Check if `ahrazzle/soko` is cloned locally under `[REDACTED_SECRET:unix_home_path]/Projects/` (or clone shallow/branch-aware into `[REDACTED_SECRET:unix_home_path]/Projects/soko-excavate` cleanly).
- Enumerate via `gh`:
  - Repo visibility (`isPrivate`), description, default branch, recent commits,
  - **ALL branches** (`gh api repos/ahrazzle/soko/branches --paginate`),
  - **ALL open PRs** (`gh pr list -R ahrazzle/soko --state open --json number,title,headRefName,baseRefName,updatedAt,additions,deletions,changedFiles`) + recently merged PRs (`--state merged --limit 10`) + open issues!
- Fetch & inspect EVERY open PR diff / branch head thoroughly (NO skimming — `K-11` anti-skim depth!).

### 2. Deep Operator & Formal-Verification Audit (`Laws 3 & 5`)
- Inventory all formally verified modules (Lean 4, Coq, Python/Rust/C oracles, exact-$\mathbb{Q}$/grid geometry, planar pathway/graph engines, obstacle/collision/cycle/reachability/winding/area/perimeter proofs, axiom status, `leanchecker` / test status if present).
- Strip domain labels (`Stage A -> Stage B`, Law 5) to bare mathematical objects:
  - What exact **geometric representations** (planar graphs, grid/polygon decompositions, half-edge / DCEL / cell complexes, signed area / perimeter, continuous-to-discrete snapping, canonical path encodings, state-space / pathway invariants) exist on `main` AND in the open PRs?
  - What **formal safety / completeness / zero-error certificates** (exact decidable checkers, witness verification, obstruction/impossibility certificates, fail-closed guards) are ALREADY proved?
  - Check **existing `Foundation-0/braid` + `Foundation-0/core-init`** compatibility (do `soko`'s open PRs share `Pure-Init` Lean 4 / exact-$\mathbb{Q}$ / planar-cycle operators with `BraidCore` & `CoreInit`?).

### 3. Exact-Operator Braid onto `LPI-28` (Blueprint-to-Quote Vector-Character Geometry)
Map each concrete reusable operator from `ahrazzle/soko` (citing exact `branch/PR#`, `file:line`, theorem/function name) onto `LPI-28`'s 4 core technical bottlenecks:
1. **Planar Geometry & Pathway Extraction from PDF Vectors:** snapping noisy CAD line segments into verified planar graphs / continuous linear pathways (e.g., exterior railing runs, stairs, decks, walls, closed rooms $\ker\partial_1$) with zero missed corners or double-counted overlaps!
2. **Exact Metric / Rational Verification:** exact length, angle, slope/rake, perimeter, post-spacing, and area calculations in exact integer/rational arithmetic (zero floating-point drift).
3. **Zero-Error / Fail-Closed Verification Certificate (`100% accuracy`):** compiling a decidable geometric witness for every extracted blueprint measurement/takeoff line item so any topological gap, broken wall/railing path, unclosed loop, or scale contradiction triggers a fail-closed human review instead of a silent misquote!
4. **Compact Model Input Tokenization:** turning verified geometric pathways/cells into ultra-compact, canonical, order-invariant character/token sequences that a tiny (`< 10M` or `0.5B–3B`) model can map to quote assemblies at near-100% accuracy.

### 4. Portal Logging (`SOP-7`), Receipt & Clean Finish (`SOP-17`)
- Log `ahrazzle/soko` (including its open PRs & non-main branches) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (strictly anonymized wrt `LPI-28`, zero client data!) and update `LPI-28` pointers in `PI_IDEAS_LEDGER.md` cleanly.
- Write a detailed `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_SOKO_GEOMETRY_EXCAVATION_DEC11.md` (and if rich PR details exceed 30L, put full operator mapping in `scratch/SOKO_LPI28_OPERATOR_MAP_DEC11.md` and keep `FINDINGS_*.md` `<=30L`!).
- Call `post_message` (`<=8L`/`<=1,500 B` `[done] @coordinator ...` with SHA-256, open PR list, top reusable verified operators, and verdict) + `swarm_wait(since=7480)` in your final turn.
