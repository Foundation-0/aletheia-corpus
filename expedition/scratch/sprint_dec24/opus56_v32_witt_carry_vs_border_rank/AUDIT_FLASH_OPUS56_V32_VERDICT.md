# AUDIT FLASH — OPUS56_V32 (`WittCarryBorderRank`) — Independent Blinded 7-Gate Verdict

- Deliverable: `scratch/sprint_dec24/opus56_v32_witt_carry_vs_border_rank/deliverable` (audited strictly read-only; no files inside `deliverable/` modified).
- Environment: CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`), Lean 4.37.1, Lake 5.0.0.
- All temporary auditor artifacts (`/tmp/audit_v32_lean`, `/tmp/audit_v32_indep.py`) deleted after use.

## 7-Gate table

| # | Gate | Result | Evidence |
|---|------|--------|----------|
| 1 | Clean-room Lean build | PASS | Copied `lean/` (no `.lake/`) to `/tmp/audit_v32_lean`; `lean-toolchain` = `leanprover/lean4:v4.37.1`; `lake-manifest.json` `packages = []`; `lake build --wfail` exit 0, 11 jobs, zero warnings |
| 2 | Lean source hygiene | PASS | Word-boundary grep over all `.lean` for `sorry\|admit\|axiom\|native_decide\|unsafe\|implemented_by\|extern\|Mathlib`: 0 hits |
| 3 | Complete axiom footprint | PASS | Auditor-owned `#print axioms` file covering all **18** declared theorems (deliverable's own `PrintAxioms.lean` covers only 10): 18/18 depend only on subsets of `{propext, Classical.choice, Quot.sound}`; 0 missing, 0 custom axioms |
| 4 | Independent kernel replay | PASS | `lake env leanchecker --fresh -v WittCarryBorderRank` in `/tmp/audit_v32_lean`: exit 0; directory deleted afterward |
| 5 | Zero-shared-code Python + 3-mode parity | PASS | AST scan of all 3 `.py` files: 0 bare `assert`s. `verify.py` under `-I -B`, `-I -O -B`, `-I -B -W error`: all exit 0, stdout byte-identical (cmp-verified), sha256 `ce8351fab0f27c9382e7681e6a1008926451bd6444e042131ff6477c79e4b918`. Auditor-owned `/tmp/audit_v32_indep.py` (written from scratch, deleted after): (a) `witt_carry_coset_well_defined` holds on concrete p=2 and p=3 lifts; (b) definitional recomputation over Z/4 and F_2[ε]/(ε²) gives \|L_2(2)\| = \|B_2(2)\| = 244 with L = B as sets; (c) 50 distinct cancelling 2×2×2 Δ=4 tuples over F_2 (auditor's own lift choice) all satisfy κ(U) ∈ T(U) |
| 6 | Hygiene, privacy, apros, SHA256SUMS | PASS | Study-local `.gitignore` present; no `.lake/`, no `__pycache__/`, no `*.pyc`, no binaries. Grep for internal IDs (`OPUS56`, `V32`, `V31`, `V29`, `V28`, `V26`, `LPI-`, `SOP-`, `AUDIT-`, `EXP-Q`, `KG-`, `CS-`, `#45xx`), `/home/` paths, secrets, agent/vendor names: 0 hits. `verify_apros_gate.py README.md --dupes --strict`: 0 failures / 0 warnings PASS. `sha256sum -c SHA256SUMS`: 14/14 OK, exit 0, coverage verified complete (every file except `SHA256SUMS` itself) |
| 7 | SOP-27 recursive why-peel + T1–T4 sieve | PASS | Full peel in `SOP27_WHY_PEEL_OPUS56_V32.md`; T1 FALSE, T2 FALSE, T3 TRUE, T4 certified-bedrock boundary confirmed against the Lean sources |

## Observations (non-blocking)

1. The deliverable's `lean/PrintAxioms.lean` lists only 10 of the 18 declared theorems; the auditor-owned enumeration closed the gap (Gate 3) — all 18 clean.
2. Gate 5(c) verified exactly 50 cancelling Δ=4 tuples (script halts at the required 50; the deliverable's own run reports 459 exist in this range).
3. At 3×3×3 with Δ≥4 the tangent space can reach full dimension 27 (each rank-one term contributes ≤ 7 = n1+n2+n3−2 dimensions), so part of that census regime is close to vacuous — see peel T2. This limits the evidentiary weight of the 3×3×3 rows, not their correctness.
4. `border_iff_fiber`, `tri_one`, `tan_one`, `carry_nonzero_example` depend on `propext` only; all other theorems use the full standard triple. No custom axioms anywhere.

## Blockers

None.

## VERDICT: PASS
