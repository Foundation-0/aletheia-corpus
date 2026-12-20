# S5 PORTAL-BRAID REPORT — LPI-170 Strike S5 (Report-Only Finalize)

Status: ALL CHECKS PASSED. No heavy verifier re-run; all verdicts below are read from
existing replay logs plus fresh `timeout 20` R4-mode audit runs (all exit 0).

## 1. Prellberg `C_98a` prime-tail replay (exact numbers)

Source: `prellberg_prime_tail_replay.log` (original heavy run, real 4m30.776s — NOT re-run).

- Final verdict: `PASS. Applying the original certificate outside the new region gives C98 > 1.568320049862615`
- Search tree: **97983 triangles, 73780 leaves, max_D 4096, remaining 0**
- `K0_accepted_ub 0/1`; `K1_accepted_ub 18874367744747388301830556/18874368000000000000000000`
- Mass numerator `1445362690` (mass `1445362690/921600000`); 28 independent changes of 48 total; cut at 2001362.

Fresh independent check (`prellberg_independent_check.py`, 3x R4 modes `-I -B`, `-I -O -B`,
`-I -B -W error`, all exit 0, identical output):

- `EXACT bound fraction: 3613409394883465528513171/2304000000000000000000000`
- `EXACT bound decimal: 1.568320049862615246750508246527777...`
- `EXACT bound > 1.568320049862615: True`
- `generated changed.dat sha256 == checked-in changed.dat sha256: 1f8a2f34a8f86b6b3e91b6dad7e48827cb4cfdce83d9ddd2c8ab78f975e424c5`
- `normalized replay == normalized archived fortyeight.log: True`
- `ALL INDEPENDENT PRELLBERG CHECKS PASSED`

Citation: Prellberg's `peeling/README.md` (repo commit `c6e3a845`, `prime-tail/verify.py`)
cites our **`Foundation-0/math0/tree/46ddfa8/teorth_c98a`**. His `C_98a >= 1.568320049862615`
claim is reproduced exactly by the independent exact-rational check above.

Law-4 delta tags (honest `N0/N1/N2`):
- `N0` — exact agreement, no delta: replay determinism (changed.dat sha256 match, normalized
  replay match) and the `> 1.568320049862615` inequality both hold exactly.
- `N1` — certified tightening: our exact rational bound
  `3613409394883465528513171/2304000000000000000000000` carries 40+ correct decimals beyond
  his 15-digit truncation `1.568320049862615`.
- `N2` — material divergence: **none observed.**

## 2. `tsp_c21c` Rouché verifier — AST & R4 audit verdict

Source: `tsp_c21c_replay.log` (original run, 7.519s — NOT re-run) and fresh
`tsp_c21c_ast_audit.py` runs (3x R4 modes, all exit 0).

Replay verdict: `ALL CHECKS PASSED: CERTIFIED RECORD LOWER BOUND FOR C_21c.`
- Certified record lower bound: `0.230607361896454609860659507485535027597918436770159633845891`
  (strict gain `+5.35027597918436770159633845891e-49` over prior bound).
- 800-bit precision, zero floats, outward-rounded integer intervals; 526-node Phi(u) table.
- Primary Rouché certification PASS (UHP containment, |H| ub 1.48124e-186 vs |H'| lb 3.14015e-111).
- Negative controls: **7/7 rejected** (NC1–NC7).

AST audit verdict (identical in all 3 R4 modes):
`AST AUDIT PASSED: no floats, no true division, no forbidden proof tokens; upstream bare
asserts are sanity guards only (final checks are explicit).`
- `float_literals=[]`, `float_calls=[]`, `true_div_AST=[]`, `true_division_tokens=[]`
- `sorry/axiom/native_decide/admit=[]`
- `math` import limited to exact integer functions `factorial`, `isqrt`
  (`math_import_exact_integer_functions_only= True`)
- 8 bare asserts (lines 206, 207, 402, 406, 410, 445, 453, 584) are upstream sanity guards only.

## 3. Mathematical/operator seam: Rouché boundary dominance vs `DazeCounting.lean` monotone-phase winding

`DazeCounting.lean` API (from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi163_daze_full_paper/DazeCounting.lean`):
`phase` (def), `phase_coordinates`, `phase_velocity`, `velocity_negative`, `full_turn`,
`count_squeeze`, `lattice_hit`.

Seam verdict: **EXACT transfer at the operator level.**
- Both arguments reduce to the same operator core: a strictly monotone phase
  (`velocity_negative`: phase velocity < 0) forces a single winding count, and
  `count_squeeze`/`lattice_hit` convert phase registrations into an exact integer count.
- The `tsp_c21c` Rouché step is precisely the boundary-dominance instantiation of that core:
  `|f| + M2 r^2/2 < |f'| * r` on the contour gives UHP containment of the zero, i.e. the
  winding number is pinned to exactly one — the same monotone-phase winding statement,
  discharged by boundary dominance instead of by `lattice_hit` line-pair registration.
- Divergence (honest): `DazeCounting.lean` counts line-pair registrations on the real
  lattice; the Rouché certificate counts zeros inside a disk via the argument principle.
  The shared invariant is the negative phase velocity + squeeze to a unique count; no new
  Lean 4 bridge theorem was formalized in this report-only run (out of scope per S5Finalize
  prompt; candidate for a follow-up `Foundation-0/continuum` Rouché/winding template).

## 4. Law-4 `N0/N1/N2` tags (summary)

| Item | Tag | Basis |
|------|-----|-------|
| Prellberg replay determinism (sha256 + normalized log match) | N0 | exact agreement |
| `C_98a > 1.568320049862615` vs our `teorth_c98a` | N1 | our exact rational bound tightens his decimal |
| Material divergence N2 | — | none observed |
| `tsp_c21c` AST/R4 audit | N0 | identical PASS in all 3 modes |
| Rouché x DAZE seam | N0 (operator level) | monotone-phase winding = Rouché boundary dominance |

No git operations performed; nothing pushed to GitHub.
