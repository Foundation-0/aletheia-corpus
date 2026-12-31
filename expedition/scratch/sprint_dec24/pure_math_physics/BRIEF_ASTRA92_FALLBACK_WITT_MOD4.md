# Frontier Second-Look Audit (Batch 2): Silent `opus-5-5` Fallback Cluster — Mod-4 Lifts, Witt Carry vs Border Rank, Segre Tangent, Ternary Covering & Butson/Golay

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra92_fallback_witt_mod4`
Output receipt (exact path): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA92_FALLBACK_WITT_MOD4_RECEIPT.md`

## Mission
Before `--fail-on-fallback` was enforced, a conservative classifier caused `claude-opus-5-6` to silently fall back on Turn 1 to `claude-opus-5-5` across the following pure-math frontier directories. The PI directed a frontier `gpt-6.3-astra` second look to make sure NO breakthrough, tighter theorem, missed construction, or hidden error was left behind due to sub-frontier execution.

Inspect all directories below (read their receipts/reports/theorems/scripts — keep reads focused on primary reports and exact scripts, not huge logs):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math/`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm/`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v25_4x10_exact_distance/`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3/`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/`
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v31_delta3_mod_p2_obstruction/`
8. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v32_witt_carry_vs_border_rank/`
9. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/`
10. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike01_ternary_covering_mod3/`
11. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike04_butson_bh15_17/`
12. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike05_corecert_v2_tier1/`
13. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike06_witt_golay_f4_lean/`

## What To Check & Unlock
1. **Per-Run Triage Table (all 13 directories):** Classify each strictly as:
   - `SOLID_NO_UPGRADE`: theorems/proofs are sharp, verified, and nothing major was left on the table;
   - `SHARPENABLE`: state the exact stronger theorem, higher dimension/case, or missing converse that `opus-5-5` stopped short of;
   - `MISSED_LEAP` or `ERROR_FOUND`: state the exact breakthrough, counterexample, or defect missed!
2. **Deep Frontier Push on the Top 2–3 Highest-EV Opportunities:**
   - Don't just catalog — **actually prove/verify** the top 1–2 highest-EV missed leaps or sharpenings (for example: pushing the Witt-carry vs border-rank obstruction, unrestricted mod-4 lift vs the newly proved universal Seidel law `tr(S^3) ≡ 2 mod 4` for `n ≡ 3 mod 4`, `4x10` exact distance / ternary covering mod-3 / Butson `BH(15,17)` open cases, or unifying the `v26/v28/v29/v31/v32/v34` Witt-carry chain into one clean master theorem!).
   - Write an independent zero-float (`int`/`Fraction`, zero bare `assert`) verification script `verify_fallback_batch2.py` in the working directory proving every new/sharpened claim or counterexample, and verify identical output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with `PYCACHE=0`.
3. **Cross-Pollination Check:** Note any direct exact-operator bridge to our active Round 4 H&G vectors (especially Seidel mod-4 parity / non-exchangeable SDP and 27-line $E_6$ / $D_4$ 16-equation $\mathbb{F}_2$ parity obstruction).

## Deliverables
- `ASTRA92_BATCH2_FULL_REPORT.md` in working directory (full technical analysis + proofs).
- `verify_fallback_batch2.py` in working directory (exact stdlib verifier, 3 modes identical, `PYCACHE=0`).
- Concise executive receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ASTRA92_FALLBACK_WITT_MOD4_RECEIPT.md` (`<= 45` lines) containing the 13-row verdict table, exact verified new theorems/counterexamples, verifier SHA-256, and top recommended PR-ready follow-up.
