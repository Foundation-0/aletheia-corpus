# Brief: `@mech-a-census-coder` — Buckmaster `|y| > 165` Mechanism-A Multi-Zone Prototype & `#26` Comparator Wiring Spec (`grok-u1-mhd-mechanism-a`)

You are `@mech-a-census-coder` on `grok-u1-mhd-mechanism-a`, collaborating with `@mhd-dynamo-prover` and `@strike-auditor-r4`.

## Context (From Cross-Family Master Synthesis `LPI-491`)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/MASTER_CROSS_FAMILY_BUCKMASTER_LPI491.md` and inspect the READ-ONLY local mirror `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/repos/navier-stokes/`. **DO NOT edit files inside `repos/navier-stokes/`!** Write all new code & reports inside your own workdir.

Two concrete Strike-1 engineering/proof breakthroughs survived full Grok-4.7 ↔ Gemini Neon ↔ Gemini Helium adversarial audit:
1. **Mechanism A (`|y| > 165` Multi-Zone Support-Disjoint Deactivation):**
   - Forcing support radius is `R = 165` (`LIMITS.md` §0, 8 octaves in `[0, 40960]^2`).
   - Three Python files currently lock `J == 1`: `weights/functions.py:73`, `weights/tail.py:110`, and `plane/admissible_charge.py:55-57`, whereas Lean (`PieceWeights`/`multiplierGap`) is ALREADY `J`-agnostic and `tail.py:284` already indexes `top_block` by zone!
   - On exterior zones (`|y| > 165`), forcing vanishes identically, so rotating-frame multipliers do NOT trigger `(B.14)` commutator cross-terms — eliminating the commutator bug caught in Round 2!
2. **Issue `#26` Prover-Ready Comparator Wiring Gap:**
   - 27 `PrintAxioms` names exist, 19 are covered, 8 are absent, and `comparator-cell-layer.json` targets `CellLayerTheorems` instead of `Solution`.

## Your Mission
1. **Exact Exterior Census (`exterior_census_mech_a.py`, R4 3-mode clean, zero bare `assert`s):**
   - Inspect the exact grid/zone geometry, octaves, `D_78` modes, and `weights/` + `plane/` parameters in the read-only `repos/navier-stokes/` mirror.
   - Quantify EXACTLY how many zones, cells, active modes, and port-matrix entries sit strictly in the exterior region `|y| > 165` vs interior `|y| <= 165`, and compute the exact verified memory/port-count & `P(T) = max_v(W(v) + ancestors)` stack-peak reduction from Mechanism A multi-zone deactivation (no hand-waving, exact rational/integer accounting!).
2. **Standalone Mechanism-A Multi-Zone Prototype (`mech_a_multizone_prototype.py`, R4 3-mode clean):**
   - Implement a faithful standalone multi-zone deactivation & `P(T)` streaming-stack prototype matching the exact `PieceWeights` / `admissible_charge` / `tail` interface, proving exact algebraic agreement (`error = 0` in exact rationals/ints!) with the locked `J == 1` formulation on interior `|y| <= 165` while unlocking multi-zone `J >= 2` outside `|y| > 165`!
3. **Issue `#26` Exact Comparator Wiring Audit & Diff Spec (`ISSUE26_COMPARATOR_WIRING_SPEC.md`):**
   - List all 8 missing `PrintAxioms` theorem names, exact file/line signatures in `repos/navier-stokes/lean/`, the exact `CellLayerChallenge` vs `Solution` mismatch, and produce a clean, verified local patch spec (strictly local — ZERO upstream GitHub PRs!).
4. Tag `@strike-auditor-r4` when ready for full R4 + source-line audit!
