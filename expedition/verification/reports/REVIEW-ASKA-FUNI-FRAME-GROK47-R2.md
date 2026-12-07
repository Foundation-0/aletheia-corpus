# External R2 Thermodynamic & Structural PR Review Report: `aska-physical/funi-frame` (`HEAD 270c626c`)

- **Report ID:** `REVIEW-ASKA-FUNI-FRAME-GROK47-R2`
- **Date (UTC):** `2026-11-25T09:50Z`
- **Reviewer Provenance:** xAI **Grok 4.7** (`grok-4.7`, `--reasoning-effort medium`, via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-funi-frame-physical-fix` (`HEAD 270c626c656cf8c1cbef6d3fb4d79b96a2b57222` vs `origin/main @ 17d05bb`, `4 files, +480/-55`)
- **Prior Rounds:** `REVIEW-ASKA-FUNI-FRAME-GLMFLASH.md` (`APPROVE`), `REVIEW-ASKA-FUNI-FRAME-GROK47.md` (`REQUEST_CHANGES` — HS24 NTU blocker)
- **Verdict:** **`REQUEST_CHANGES (tiny 1-line README wording)`** — HS24 NTU isothermal HX rate-vs-inventory physics (`7.769 MW`, `2.231 MW` shortfall, `19.31 min`, `1.2872x`), roof virtual work, wall mPCM ODE, sorption COP, 8 SymPy theorems, `16/16` controls, and `7/7` tests ALL verified closed; ONLY `README.md:16` calls `-93.2 mm` (which is net `dead + prestress` camber `34.964 - 128.179`) "prestress camber" instead of pure prestress-only camber `-117.19 mm` (`34.964 - 152.151`, with `+23.97 mm` dead load).
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**REQUEST_CHANGES.** The HS24 isothermal-NTU rate limit is closed and matches the certificate. The README prestress camber of `-93.2 mm` does not.

## HS24 (closed)

`verify.py:383-389` sets `eps = 1 - exp(-NTU)` with `NTU = 1.5`, then scales **rate**, not inventory:

| Quantity | Live value | Certificate / README:25 |
|---|---|---|
| `eps` | `0.77686984` → `0.7769` | `pcm_skid_effectiveness = 0.7769` |
| Peak rate | `10 × eps = 7.7687` → `7.769 MW` | `pcm_skid_peak_cooling_rate_MW = 7.769` |
| Shortfall | `2.231 MW` | `pcm_skid_rate_shortfall_MW = 2.231` |
| Inventory / volume | `2.5 MWh` in `2500/30 = 83.33 m³` | `pcm_ride_through_volume_m3 = 83.33` |
| Discharge at HX rate | `(2.5/7.7687)×60 = 19.308` → `19.31 min` | `pcm_skid_discharge_duration_at_hx_rate_min = 19.31` |
| Constant-NTU flow multiplier | `1/eps = 1.2872` | `pcm_skid_flow_capacity_multiplier_for_full_rate = 1.2872` |

Same-tank water ride-through is `5.75 min`. `must_fail_09` (`verify.py:475-479`) requires that water time `< 6`, PCM volume `< 0.40×` water volume, and HX discharge `> 15 min`. `must_fail_16` (`verify.py:509-516`) requires `eps < 1`, peak rate `< 10 MW`, and `pcm_skid_meets_full_it_rate_at_nominal_flow is False`, plus the 40 °C / 45 °C COP collapse. `1.2872×` is flow oversize **at fixed NTU = 1.5** (UA scales with `C`). Flow-only oversize at fixed UA is `1.716×`, which the “at NTU = 1.5” wording already excludes.

## README polishes

Crown vs tie, recomputed from `_solve_parabolic_tied_arch_virtual_work` (`verify.py:120-179`, calls at `208-224`):

- Crowns `34.96 / 152.15 / 128.18 mm` match `delta_vault_mm`, `delta_vault_unprestressed_mm`, `delta_vault_incremental_live_mm` (`L/686.4`, `L/157.7`, `L/187.2`). Virtual-work invariance error is `0.0`.
- Tie elongations `(H − P)·L/EA_tie` are `37.863 mm` and `31.898 mm`. README `37.86` / `31.89` are right, and they are not the crown numbers.
- **`-93.2 mm` camber is wrong.** Prestress-only crown camber is `34.964 − 152.151 = −117.19 mm` (same result with `w = 0`). Tie shortening under prestress alone is `−33.82 mm`. `-93.2` equals `128.18 − 34.96`, which subtracts the full-service prestressed crown from the **live-only** unprestressed crown. Those are different load cases. `P_sma = 1,947.97 kN`, `H_service = 2,178.90 kN`, and `f_c = 10.75 ≤ 24.75 MPa` are correct. Neither the certificate nor `tests/test_physical_hardening.py:50-65` records tie elongation or camber.

`README.md:19`: convection-limited utilization is `1.14%` of sensible+latent (`E_abs/E_pcm`, certificate `mpcm_latent_utilization_before_35C_pct`) and `1.351% → 1.35%` of latent only (`E_lat = m·0.28·195`). Flux `143.82 W/m²`, `T_eq = 45.98 °C`, `2.08 min`, `h_min = 20.55 W/(m²·K)` match `verify.py:273-303`. The test only checks utilization `< 2.0` (`tests/test_physical_hardening.py:82`), so `1.35` is not locked. `places=2` is in force on the crown, wall, and discharge assertions (`tests/test_physical_hardening.py:56-65, 76-83, 120`).

## Regressions and receipts

No regression in the other gates. Eight SymPy theorems are present (`parabolic_arch_tie_stretch_drop`, `pcm_wall_convection_ode`, `sorption_recooling_limit`, and the other five). `literal_certificate_fields()` is enforced by the passing verifier. All 16 controls are true.

- `git show --stat 270c626c`: 4 files, `+480/−55`, HEAD `270c626c` vs `origin/main` `17d05bb`.
- `python -I -B verify.py` → `[PASS] funi-frame v0.1.2 (16/16 controls, PUE=1.074, WUE=0.0 L/kWh, Rack=9e-05 g_rms)`, exit 0.
- `python -B -m unittest tests/test_physical_hardening.py tests/test_verify_o_mode.py` → 7 tests, OK. An extra `-I` on that command fails the import; the specified command does not.
- `git status --porcelain` empty before and after.

**Change requested:** replace README.md:16 `-93.2 mm` with the virtual-work prestress camber `−117.19 mm` (or stop calling that subtraction a camber), and assert tie elongation and camber next to the crown checks.
