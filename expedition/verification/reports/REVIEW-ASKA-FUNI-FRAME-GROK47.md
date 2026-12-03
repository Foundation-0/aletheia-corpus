# External Structural/Thermal/Thermodynamic PR Review Report: `aska-physical/funi-frame` (`HEAD b2bc674a`)

- **Report ID:** `REVIEW-ASKA-FUNI-FRAME-GROK47`
- **Date (UTC):** `2026-11-25T09:30Z`
- **Reviewer Provenance:** xAI **Grok 4.7 Build Fast** (`grok-4.7-build-fast` via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-funi-frame-physical-fix` (`HEAD b2bc674a9fe64372a9b70409b09af2c82cbaa70c` vs `origin/main`, `4 files, +461/-55`)
- **Cross-Family Companion Review:** `REVIEW-ASKA-FUNI-FRAME-GLMFLASH.md` (`APPROVE`, code/R4 leg) — **OVERRIDDEN BY GENUINE HEAT-EXCHANGER PHYSICS CATCH BELOW**
- **Verdict:** **`REQUEST_CHANGES`** (1 genuine thermodynamic blocker: NTU steady-flow effectiveness misapplied as latent-inventory derating fraction at fixed 10 MW rate)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**REQUEST_CHANGES.** One new equation is physically wrong: the HS24 skid treats steady-flow effectiveness as a stored-energy fraction and still discharges that fraction at full IT power. The roof virtual-work model, the wall film ODE, and `COP_ads(T_a)` check out. Seven tests passed in 14.6 s; `git status --porcelain` is empty.

## Blocking

`verify.py:379-384` sets `eps = 1 - exp(-NTU)`, then

```python
  eps_pcm = 1.0 - math.exp(-ntu)
  v_pcm, v_wat = 2500.0 / 30.0, 2500.0 / 11.5
  v_pcm_derated = v_pcm / eps_pcm
  pcm_usable_kWh = 2500.0 * eps_pcm
  pcm_usable_min = (pcm_usable_kWh / 1000.0) / P_it * 60.0
```

`ε = 1 - exp(-NTU)` is the right `C_r → 0` effectiveness for an isothermal salt-hydrate exchanger. It scales heat-transfer rate, `Q = ε ṁ c_p ΔT`. It does not destroy a fraction of the latent inventory, and it does not stay constant if only the PCM volume changes (`NTU = UA / (ṁ c_p)`).

Live cross-check at `NTU = 1.5`:

| Quantity | Value |
|---|---|
| `ε` | 0.77686984 → certificate 0.7769 |
| Code path | 1,942.17 kWh, **11.653 min** at 10 MW, **107.27 m³** for 15 min |
| Isothermal HX | rate **7.769 MW**; full 2,500 kWh lasts **19.31 min** at that rate |

`README.md:25` states the 11.65 min / 1,942.17 kWh / 107.27 m³ / −50.66% volume figures as the verified ride-through. `must_fail_09` (`verify.py:468-472`) and `must_fail_16` (`verify.py:502-508`) lock that mapping in. Extra cubic metres at fixed `NTU = 1.5` do not restore a 10 MW, 15 min duty. Fix the duty definition, then regenerate `results/certificate.json`, `README.md:25`, and those two controls together.

## Roof virtual work — holds

`_solve_parabolic_tied_arch_virtual_work` (`verify.py:120-179`) matches linear two-hinged parabolic flexibility.

- `y = 4fx(L−x)/L²`, `ds = √(1+y′²) dx` (`verify.py:147-150`). Arc length at 8,000 steps is 24,200.99 mm; the shallow series `L(1+(8/3)(f/L)²)` is 24,202.50 mm.
- `M = M₀ − Hy`, `N = H cosθ + V sinθ` with signed `sinθ = y′/√(1+y′²)`. On the right half both `V` and `sinθ` flip, so `N` stays compressive.
- `M₀ = (wL²/(8f)) y` to 1e−6 N·mm, so a parabola under uniform load is funicular.
- Redundant (`verify.py:162`): `H = (∫ y M₀/EI ds − ∫ cosθ·V·sinθ/EA ds + P_sma L/EA) / (∫ y²/EI ds + ∫ cos²θ/EA ds + L/EA)`. The `P_sma L/EA` term is the correct lack-of-fit for constrained Fe-SMA recovery. Compatibility residual at 8,000 steps is 7e−12 mm.
- Tie virtual work (`verify.py:174`) is `h_virt (H − P_sma) L/EA`. Cut-tie (`h_virt = 0`) and tied (`h_virt = L/(4f)`) crown deflections agree to 3e−11 mm. `EA × 10⁹` recovers `H/H_funicular = 1` and `δ = 1.5e−7` mm.

Receipts (`q_dead = 2.150834 kPa`, `σ_SMA = 423.472 MPa`, `P_sma = 1,947.970 kN`):

| Case | `H` (kN) | Crown `δ` (mm) | `L/δ` | Tie elongation `(H−P)L/EA` (mm) |
|---|---|---|---|---|
| Service + Fe-SMA | 2,178.905 | 34.964 | 686.4 | 4.046 |
| Unprestressed service | 2,161.209 | 152.152 | 157.7 | 37.86 |
| Live 11.5 kPa only | 1,820.688 | 128.179 | 187.2 | 31.89 |

`f_c = 10.751 MPa` (`H/A = 8.545 MPa` plus `M_net = 7.059 kN·m`) against 24.75 MPa. Quadrature at 400 vs 8,000 steps changes `δ` by 0.0001 mm. Linear split `δ(dead+P) + δ(live) = −93.215 + 128.179 = 34.964` mm (error 4e−12 mm). Published `34.96 / 152.15 / 128.18` and `H = 2,178.90 kN` are the rounded certificate values.

`README.md:16` calls 152.15 mm and 128.18 mm “tie elongation.” Those are crown deflections. The tie itself lengthens 37.86 mm and 31.89 mm. The `L/360` comparison is still on the correct vertical quantity (`L/360 = 66.67 mm`).

`must_fail_01` (`verify.py:455`) accepts the net 34.96 mm. That net is the stress-free geometry after a **−93.2 mm** prestress camber, then a **128.18 mm** live downward move (`L/187.2`). `must_fail_15` (`verify.py:497-501`) and the same README sentence already record the live-load miss. Keep that distinction visible so control 1 is not read as an IBC live-load `L/360` pass. A 33% swing between the linear Betti factor `L/(4f) = 4.444` and the shallow arc-length factor `3L/(16f) = 3.333` does not flip either conclusion relative to 66.7 mm.

## Wall film ODE — holds

`verify.py:273-283` is the lumped solution of `C dT/dt = Q − hA max(0, T−T_pc)`, split at `T_pc`.

`A = 5,215 m²`, `Q = 750 kW`, `C = 7,278.284 kJ/K`.

- Flux `750000/5215 = 143.816 W/m²` → 143.82.
- `T_eq = 28 + 143.816/8 = 45.977 °C` → 45.98 °C.
- `h_min = 143.816/7 = 20.545 W/(m²·K)` → 20.55.
- `t₁ = 38.818 s` (24→28 °C, PCM idle), `τ = 174.456 s`, `t₂ = 86.057 s`, total **2.081 min** → 2.08 min.

`README.md:19` calls the 1.14% figure “latent utilization.” `verify.py:301` divides PCM heat absorbed before 35 °C by sensible **plus** latent capacity: **1.139%**. Latent heat alone would be **1.350%**. At `h = 25`, `T_eq = 33.75 °C` and the ride-through equals the ideal bucket, 28.30 min, utilization 100%.

## Sorption COP — holds

`_cop_rev` (`verify.py:341-350`) is `(T_c/(T_a−T_c))·((T_h−T_a)/T_h)` in kelvin. `η_II` is anchored at 30 °C (`verify.py:372`): `0.62 / 2.051487 = 0.302220` → 0.3022.

| `T_a` | `COP_rev` | `COP_ads` | `α*` | `Q_drive` |
|---|---|---|---|---|
| 30 °C | 2.051487 | 0.6200 | 0.6173 | 2.419 MW |
| 40 °C | 0.7194 | 0.217403 | 0.821421 | 6.900 MW |
| 45 °C | 0.423323 | 0.127937 | 0.886575 | 11.725 MW |

Self-cooling needs `COP ≥ 1.5/8.5 = 0.176471`. Closed form and a 60-step bisection both give **42.036 °C** → 42.04 °C. The reversible ceiling of `COP = 0.62` is **41.458 °C** → 41.46 °C (`verify.py:396-400`). At 45 °C, `α* = 0.8866 > 0.85` and `Q_drive = 11.725 > 8.5`, so self-cooling fails. Constant `η_II` is stated as an assumption (`README.md:28`).

## Theorems, controls, AST, tests

`verify_symbolic_theorems` (`verify.py:84-116`) returns eight identities, including `df/dL|_S = −3L/(16f)` and the film ODE. `build_certificate` accepts all of them.

`literal_certificate_fields()` (`verify.py:35-58`) matches `declared_inputs` with an empty symmetric difference on all five domains. Eleven controls are marked partly declared and control 10 is declared-only, matching `README.md:36`. All **16/16** must-fail booleans are true, including the retargeted convection control (`verify.py:460-465`).

`[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python -B -m unittest tests/test_physical_hardening.py tests/test_verify_o_mode.py` under `PYTHONDONTWRITEBYTECODE=1`: **Ran 7 tests, OK** (14.566 s). `git status --porcelain` produced no lines. The hardening test only brackets crown deflection (`tests/test_physical_hardening.py:55-62`, 30–40 mm, >140 mm, >115 mm). The certificate equality check in `tests/test_verify_o_mode.py:38-43` is what pins 34.96 / 152.15 / 128.18.

The NTU rate-versus-inventory fix is the change that blocks approval.
