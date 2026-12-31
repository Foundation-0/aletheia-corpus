# ASTRA-94 · Second-Look Frontier Audit (Batch 4: 13 Discovery Runs Served by Sub-Frontier Model)

## Mission
Perform an independent frontier-level mathematical & verification second-look across all **13** discovery/research directories from Dec 27–30 that ran on a retired sub-frontier model (`opus-5-5`). Hunt aggressively for:
1. **`ERROR_FOUND`** — subtle mathematical errors, false converses, hidden sign/normalization/boundary bugs, circularity, or vacuous proofs.
2. **`MISSED_LEAP`** — stronger theorems, sharp closed forms, infinite families, obstruction lifts, or cross-domain structural unifications the prior run missed.
3. **`SHARPENABLE`** — tighter bounds, exact rational certificates replacing floats, cleaner hypotheses, or fuller parameter coverage.
4. **`SOLID_NO_UPGRADE`** — genuinely tight and verified as-is.

## Target Directories (13 total)
Base `$S = [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24`, `$P = $S/pure_math_physics`:
1. `$S/opus_v22_checks` (and `$S/extract_opus_v22.py`) — pure math unification checks
2. `$S/aletheia_i1_i2` — I1/I2 formal/structural work
3. `$S/portal_projectdxai_math` — SOP-27 pure-math orchestration
4. `$P/lpi432_grqc_audit` — GR-QC mathematical audit
5. `$P/opus43_qec_higher_distance_sdp` — QEC higher-distance SDP
6. `$P/opus46_hypergraph_turan_flag_algebras` — hypergraph Turan flag algebras
7. `$P/opus50_noncommutative_sos_bell_npa` — noncommutative SOS / Bell / NPA
8. `$P/opus51_solved_conjectures_strike` — solved-conjectures strike 1
9. `$P/opus52_conjectures_wave2` — solved-conjectures wave 2
10. `$P/opus54_hagihara_conj33_complete` — Hagihara Conjecture 3.3
11. `$P/opus55_huang_rao_3519` — Huang-Rao 3519
12. `$P/opus58_kneser_poulsen_599` — Kneser-Poulsen 599
13. `$P/opus60_jung_lew_3657` — Jung-Lew 3657

Note: inspect each directory's `FINDINGS.md`, receipts, Lean/Python scripts, and key proofs directly (avoid loading huge raw `.log` files into full memory; use targeted searches if a directory lacks a receipt).

## Hard Verification Requirements
- Write all artifacts inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra94_opus55_batch4/`:
  1. `ASTRA94_BATCH4_FULL_REPORT.md` — rigorous per-run audit, proofs of every new leap / counterexample / error repair, and ranked PR-priority recommendations.
  2. `verify_batch4_secondlook.py` — independent exact-arithmetic (`int`, `fractions.Fraction`, `math.isqrt`, stdlib only; zero floats, zero bare `assert`s) verifier certifying EVERY new theorem, error witness, counterexample, or tightened bound you discover.
- Run `verify_batch4_secondlook.py` under all three Python modes with `PYTHONDONTWRITEBYTECODE=1`:
  - `python3 -I -B verify_batch4_secondlook.py`
  - `python3 -I -O -B verify_batch4_secondlook.py`
  - `python3 -I -B -W error verify_batch4_secondlook.py`
  Confirm byte-identical stdout, empty stderr, and `PYCACHE=0`.
- Write a crisp `<=30`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA94_OPUS55_BATCH4_RECEIPT.md` containing:
  - Verdict counts (`ERROR_FOUND` / `MISSED_LEAP` / `SHARPENABLE` / `SOLID_NO_UPGRADE`)
  - Compact 13-row markdown table (`Run | Verdict | Sharpest finding / counterexample / leap`)
  - Top 2 PR-ready upgrades (or emergency corrections if any shipped PR has an `ERROR_FOUND`!)
  - Verifier & stdout SHA-256 hashes + 3-mode replay status.
