# External Structural/ACI/Composite-Mechanics PR Review Report: `aska-physical/cfrp-truss` (`HEAD ae3bea38`)

- **Report ID:** `REVIEW-ASKA-CFRP-TRUSS-GROK47`
- **Date (UTC):** `2026-11-25T09:52Z`
- **Reviewer Provenance:** xAI **Grok 4.7** (`grok-4.7`, `--reasoning-effort medium`, via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-cfrp-truss-physical-fix` (`HEAD ae3bea3846150d6d3c469d9aea3a1ec093c8b9e9` vs `origin/main`, `8 files, +376/-41`)
- **Cross-Family Companion Review:** `REVIEW-ASKA-CFRP-TRUSS-GLMFLASH.md` (`APPROVE`, code/R4 leg) — **OVERRIDDEN BY GENUINE FREE-BODY EQUILIBRIUM & ISO 898-1 `A_s` CATCH BELOW**
- **Verdict:** **`REQUEST_CHANGES`** (Pad-friction fix `77.34 -> 128.89 kN` & `12×8` ACI §17.8 failure `1.0266` verified exact; blocking error in `verify.py:707-713, 722-727` mixes non-conjugate free-body components `(T_ult=182.28, V_bar=127.60)` whose resultant is `222.50 kN != 180.45 kN`, plus M8×1.25 `A_s = 36.6 mm²` vs `0.75 A_g` and prose rounding sync)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**REQUEST_CHANGES.** The pad-friction pryout fix is equilibrium-exact and the 12×8 mm §17.8 failure is real. The bar-axis material check is not. At 45° it gates a non-conjugate pair `(T, V) = (182.28, 127.60) kN` whose resultant is `222.50 kN`, not the chord force `180.45 kN`.

## Live receipts

HEAD `ae3bea38` vs `origin/main`: 8 files, `+376/−41`. Tree was clean before and after the run (`git status --porcelain` empty).

- `python -B -m unittest discover -s tests`: 19 tests, OK, 33.3 s
- `python -I -B verify.py`: `[PASS] … (14/14 controls): OK`

Independent arithmetic used `F = 180.45 kN` at `θ = 45°`, `μ = 0.40` (the certified 90° guillotine force) and the certificate JSON as the machine record.

## 1. Pad friction — exact, keep it

`verify.py:695-703` and the SymPy identity at `verify.py:478-482`:

`T = F / (cos θ + μ sin θ)`, `N_up = T sin θ`, `V_pry = T cos θ`, with `V_pry + μ N_up = F`.

| Quantity | Value |
|---|---|
| `den` | `0.9899495` |
| `T` | `182.282 kN` (cert `182.28`) |
| `N_up = V_pry` | `128.893 kN` (cert `128.89`) |
| Legacy `V_pry = T cos(1 − μ tan θ)` | `77.336 kN` (claimed `77.34`) |
| Legacy / new | `0.600` exactly (−40%) |
| Legacy residual | `F − 2 μ N_up` (`double_sub = 0`) |

The old factor `(1 − μ tan θ)` subtracted friction a second time after `T` had already been increased to overcome friction. §17.8 on the same capacities (`verify.py:718`, governing tension = bond because `T/φN_ag > N_up/φN_up`):

- New: `(182.28/195.76)^(5/3) + (128.89/421.63)^(5/3) = 1.02661` → cert `1.0266` (`tests/test_physical_hardening.py:92-95`)
- Legacy shear `77.335 kN` on that same `φV_cpg`: `0.94710` → old cert `0.9471`

Both ratios are above 0.2 for the 12×8, 14×8, and 2×8 groups (`0.931/0.306`, `0.799/0.262`, `0.648/0.213`), so the unconditional 5/3 sum matches ACI 318-19 §17.8.3 for these three cases. `12×8` fails concrete interaction because pryout demand went `77.34 → 128.89 kN`, not because of the ILSS model.

## 2. Blocking: 45° bar shear is not the conjugate of that tie

`verify.py:707-713`:

```text
N_bar = F cos θ = 127.597 kN
V_bar = F sin θ = 127.597 kN
T_bar_demand = max(T_ult, N_bar) = 182.282 kN
```

`verify.py:471-476` only proves `N_bar² + V_bar² = F²` for `(F cos θ, F sin θ)`. The pair that actually enters `bar_mat_inter` (`verify.py:722-727`) is `(T_ult, F sin θ)`:

`hypot(182.282, 127.597) = 222.504 kN ≠ 180.45 kN`.

Two consistent free bodies exist. The code uses one component from each.

- Axial tie already solved at `verify.py:695-699`. The bar force is pure tension `T`. Shear on a cut normal to the bar is 0. Horizontal equilibrium is `T cos θ + μ N_up = F`. Pryout sees `T cos θ`.
- Vector resolution of `F` onto the bar, friction not in the bar: axial `F cos θ` and transverse `F sin θ`, resultant `F`. At 45° that pair is exactly `(127.60, 127.60) kN`.

Gating `T = 182.28 kN` and `V = 127.60 kN` counts the chord force twice: once as an axial tie enlarged by friction, and again as full transverse dowel shear. `V_bar_with_pad_friction = V_pry sin θ = 91.141 kN` (cert `91.14`) is printed and asserted (`tests/test_physical_hardening.py:93,107,113`) and is not the force in `pass_mat`.

Limits that do check out: `θ → 90°` gives `V_bar = F = 180.45 kN`, `τ = 299.16 MPa`, `mat_inter_sq = 37.6581`, cap `29.41 kN`. The old `V_guil = 0` bypass below 89° is gone for the bar force. Concrete demands still jump at the pre-existing `theta_deg < 89` branch (`verify.py:695` vs `704-705`).

## 3. CFRP ILSS numbers are arithmetically true and model-dependent

Gross area `A_g = π·8²/4 = 50.2655 mm²`. `φ_V = n · 0.65 · A_g · 75 MPa`.

| Group | `V = F sin θ` | `φV` | `V/φV` | `τ = V/(n A_g)` | cert `mat_inter_sq` | §17.8 |
|---|---|---|---|---|---|---|
| 2×8 mm bare CFRP | `15.51 kN` | `4.901 kN` | `3.166` | `154.32 MPa` | `10.0263` | `0.5616` pass |
| 12×8 mm bare CFRP | `127.60 kN` | `29.405 kN` | `4.339` | `211.54 MPa` | `18.8391` | `1.0266` fail |

`φT` at `f = 4018.74 MPa` is `1818 kN` (12 bars), so the quadratic is almost pure shear. The 12×8 interaction failure stands even if shank shear is set to zero. The ILSS failure does not: it exists for `V = F sin θ` (`127.60 > 29.41`) and also for the unused `V_pry sin θ` (`91.14 > 29.41`, and `11.08 > 4.90` on the stitches). It disappears if the bar is the axial tie implied by `verify.py:695-699`.

## 4. Class 8.8 — `0.6 f_u` is present; `A_se` is a round 0.75 `A_g`

`verify.py:722` uses gross area. `verify.py:863` passes `f_eff = 600`, `τ_eff = 360`.

`600 = 0.75 · 800` and `360 = 0.6 · 600`, so

`φN = 0.75 · A_g · 600 = 0.75 · (0.75 A_g) · f_uta`

`φV = 0.65 · A_g · 360 = 0.65 · 0.6 · (0.75 A_g) · f_uta`

That is ACI 318-19 §17.6.1.2 / §17.7.1.2 with ductile `φ` (`0.75` tension, `0.65` shear) and the `0.6 f_uta` shear factor, if `A_se = 0.75 A_g`. ISO 898-1 supplies `f_u,min = 800 MPa` and the tensile stress area; the `0.6` factor is the ACI/EN shear coefficient, not an ISO 898-1 clause. `1.9 f_y = 1216 MPa > 800` and `800 MPa < 125 ksi`, so the `f_uta` cap is satisfied by the input.

M8×1.25 nominal tensile area is not `0.75 A_g`:

- `d2 = 7.188 mm`, `d3 = 6.466 mm`, `A_s = 36.609 mm²`
- `A_s/A_g = 0.7283` (`0.75` is 3.0% high)
- Per bar, code vs `A_s`: `φT 22.619 vs 21.965 kN`, `φV 11.762 vs 11.422 kN`

Under the current (inflated) demand the 14×8 gate still passes on true `A_s`: `mat_inter = 0.9881`, `127.60 < 159.9 kN`. It does not flip this certificate. It is still the wrong area for a threaded shear plane.

Certified steel results, which match `φ` on `0.75 A_g`:

| Check | 2×8 mm stitches | 14×8 mm end group |
|---|---|---|
| `φN_ag` | `34.18 kN` ≥ `T = 22.16` | `228.07 ≥ 182.28 kN` |
| `φV` bar | `23.52 ≥ 15.51 kN` | `164.67 ≥ 127.60 kN` |
| §17.8 | `0.5616` | `0.7959` |
| `mat_inter_sq` | cert **`0.675`** | cert **`0.9317`** |
| `all_ch17_gates_pass` | true | true |

`0.6747` does not appear. Four-decimal rounding of the executed demand is `0.675`. README:28, CHANGELOG:7, and HANDOFF:23 all say `0.9318`. Unrounded reconstruction on the rounded force `180.45 kN` is `0.93176`; the certificate value produced by `round(..., 4)` is `0.9317`. The prose is one unit in the last place above the artifact `verify.py` checks.

Epoxy in the certificate is internally consistent: `1545.6 + 759.3 + 50.0 = 2354.9 mL`, `2354.9/2400 = 98.12%` (README `98.1%`). End holes went `24 → 28` (`14` per end × 2). `φN_stirrups` in the README is `494.6 kN`; the certificate field is `494.55`.

## 5. SymPy, must-fails, tests

Five identities are live (`tests/test_verify_O_safety.py` sabotages indices 1–5): cracked-section axis, truncated cone, `∂N_ag/∂d_a = −N_ag/d_a`, Pythagorean split of `F`, and `V_pry + μ N_up = F`. Identity 4 does not describe the `(T_ult, V_bar)` pair inside the material gate.

Must-fails #13 and #14 reject correctly under this model (`V_bar > 4 φV` and `interaction_5_3 > 1` with the 14×8 group passing). They lock the mixed demand in; they do not recompute the legacy `77.34 kN` inside the predicate. The `128.89` assertion is in `tests/test_physical_hardening.py:92`.

## Required before approval

1. At `verify.py:710-713` and `722-727`, gate one free body. Either shank shear is 0 and `T = F/(cos θ + μ sin θ)`, or the bar force is a single vector whose axial and shear parts satisfy the SymPy identity. Delete `T_bar_demand = max(T_ult, F cos θ)` combined with `V = F sin θ`.
2. Rewrite the ILSS “proof” in README:27, CHANGELOG:7, and HANDOFF:23 so it matches that free body. Keep the pryout fix and the `1.0266` §17.8 failure either way.
3. Quote `mat_inter_sq` as certified `0.9317`, and the stitch material interaction as `0.675`.
4. For M8 threads, use `A_s = 36.6 mm²` in `φN_sa` and `φV_sa`, or show the shear plane is unthreaded and gross area applies. Do not call `0.75 A_g` the ISO 898-1 tensile area.

The friction correction, the 14/14 control run, and the green `v0.3.1` certificate comparison can stay. The 45° material interaction cannot be certified as exact until the demand pair is one equilibrium projection.
