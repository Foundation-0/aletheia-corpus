# Second-Look Frontier Audit (Batch 3): Remaining Silent-Fallback Coding, qLDPC, FMM, & Portal Runs

Earlier runs requested `claude-opus-5-6` but silently fell back to `claude-opus-5-5`. Give these directories a rigorous frontier second-look audit to catch any missed structural leaps, tighter exact bounds, hidden gaps, or unexploited convergences with our current work.

## Target Directories (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/`)
1. `codex_ultra_blitz_dec29/opus08_sub200_qldpc_f4_w188` (sub-200 qLDPC over $\mathbb{F}_4$, weight-188 / distance bounds)
2. `pure_math_physics/opus27_exact_coding_bounds` (exact coding bounds / LP / Delsarte / Krawtchouk)
3. `play2_open_frontier/fmm_rigidity_lean` & `play2_open_frontier/fmm_tcore_lean` (FMM rigidity & T-core Lean proofs/constructions)
4. `play2_open_frontier/opus56_krawtchouk_zero`, `play2_open_frontier/opus56_n2_frontier`, `play2_open_frontier/opus56_eim1_cert_math0`
5. `portals_dec29_gln_pnp` (`opus56_gln_audit.log` & `shtuka_legs_door/door5_axiomatic_forward`)
6. `lpi378_math_anti_prior_search`, `definition_convergence`, `phi_keystone`, `portal_baez_pmp1`

## Rules
- Inspect primary reports, theorems, Lean files, and Python verifiers directly (do NOT trust summaries alone).
- Re-run existing key Python verifiers in isolated mode (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`) when fast (`<= 60s`), and write any NEW exact-arithmetic witness/tightening scripts cleanly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/` (stdlib exact `int`/`Fraction` only, zero floats, zero bare `assert`s, verified across `-I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`).
- Do NOT edit any existing source files in the audited directories; keep all new scripts/notes inside `astra93_fallback_batch3/`.
- Classify each target honestly as one of:
  - `SOLID` (no substantive mathematical leap missed; verified claims hold),
  - `SHARPENABLE` (sound core, but a stronger/cleaner exact theorem, tighter bound, or missing guard was left on the table),
  - `MISSED_LEAP` (a genuine structural breakthrough, sharper impossibility/construction, or cross-domain unification was missed by the fallback model),
  - `DEFECTIVE` (mathematical gap, unproven leap, or verifier flaw).
- For every `MISSED_LEAP`, `SHARPENABLE`, or `DEFECTIVE` item, provide the exact concrete mathematical upgrade, proof sketch or exact-rational counterexample/witness script, and identify the highest-value next strike.

## Deliverable
Write a tight, evidence-backed receipt (`<= 70 lines` + detailed proofs in `astra93_fallback_batch3/PROOFS.md` if needed) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA93_FALLBACK_BATCH3_RECEIPT.md`
including SHA-256 digests of any new witness scripts and their 3-mode isolated replay confirmation.
