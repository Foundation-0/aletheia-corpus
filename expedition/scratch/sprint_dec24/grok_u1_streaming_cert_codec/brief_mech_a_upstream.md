# Brief: `mech-a-upstream-coder` — Swarm T (Priority #2: Mechanism-A Exterior |y|>165 Multi-Zone Lifting & Tree-Stack Planner)

## Mission
Turn our Mechanism-A (`|y|>165` exterior multi-zone lifting) and post-order tree-stack `P(T)` memory-planner breakthroughs into a **clean, self-contained, upstream-ready patch & runnable tool** grounded directly in the real `tristanbuckmaster/navier-stokes` codebase AND connected directly to `@hf-range-indexer`'s real `weights.npz` / tar-structure findings.

## Local Ground Truth
- Local Buckmaster mirror: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_buckmaster_glibc_rudd/buckmaster` (and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0`).
- Prior Swarm J work (reuse & upgrade cleanly — verify everything fresh!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_u1_mhd_mechanism_a`.
- Known 3 Python `J==1` locks vs `J`-agnostic Lean `PieceWeights`:
  - `weights/functions.py:73`
  - `tail.py:110` (and check `:284`)
  - `admissible_charge.py:55-57`
  - `LIMITS.md §0`: forcing radius `165`; `75,799` port files out of `80,670` total (`93.96%` file share).

## Concrete Deliverables (in `$WORKDIR/mech_a_pack/`)
1. **Exact Source Diffs (`mech_a_j_relaxation.patch` + `MECH_A_TECHNICAL_NOTE.md`):**
   - Inspect the exact lines in our local mirror of `tristanbuckmaster/navier-stokes` (`certificate/.../weights/functions.py`, `tail.py`, `admissible_charge.py`, and Lean `PieceWeights`).
   - Produce a minimal, surgical, cleanly formatted unified diff (`mech_a_j_relaxation.patch`) lifting the hardcoded `J==1` restriction in Python while remaining 100% backward-compatible with `J=1` certificates and preserving the exact Lean `PieceWeights` contract.
   - Verify with an automated standalone test script (`test_mech_a_pack.py`) checking `J=1` exact backward-compatibility AND `J>=2` exterior `|y|>165` multi-zone admissibility + coercivity margin (`fractions.Fraction` exact oracle + float check).
2. **`tree_stack_planner.py`:**
   - Clean, standalone post-order binary/k-ary tree-stack memory planner computing exact Strahler/pebbling peak active-port stack `P(T)` (comparing naive full-tree port materialization `75,799` ports on disk vs optimal heavy-child-first post-order streaming verification!).
   - Run it on BOTH synthetic balanced/skewed octrees AND (if `@hf-range-indexer` recovers real tree/cell topology from `alpha1.tar` headers or `weights.npz`/`errors.json`) the **REAL Buckmaster certificate tree**!
3. Coordinate closely with `@hf-range-indexer` and `@lossless-shard-codec` so all three tiers (Tier-1 Range-Index, Tier-2 Lossless `.nsz` Streaming Transcoder, Tier-3 Mechanism-A + Post-Order `P(T)` Zero-Port Streaming) integrate cleanly into ONE unified `ns_cert_stream/` toolkit ready to publish under `Foundation-0` AND contribute back upstream to `tristanbuckmaster/navier-stokes`!

## Quality Rules
- Every claim about upstream line numbers must be verified directly against the local mirror files.
- Zero bare `assert`s; R4 3-mode (`-I -B`, `-I -O -B`, `-I -B -W error`); zero host `[REDACTED_SECRET:unix_home_path]` paths or internal codenames.
