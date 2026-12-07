# External Aerospace/Composite-Structures PR Review Report: `aska-physical/cfrp-masts` (`HEAD a22d002e`)

- **Report ID:** `REVIEW-ASKA-CFRP-MASTS-GROK47`
- **Date (UTC):** `2026-11-25T09:38Z`
- **Reviewer Provenance:** xAI **Grok 4.7** (`grok-4.7`, `--reasoning-effort medium`, via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-cfrp-masts-physical-fix` (`HEAD a22d002efaf5baa151bb7632797f79813a200884` vs `origin/main @ 1ace3e2`, `4 files, +230/-12`)
- **Cross-Family Companion Review:** `REVIEW-ASKA-CFRP-MASTS-GLMFLASH.md` (`APPROVE`) -> **DUAL CROSS-FAMILY `APPROVE`**
- **Verdict:** **`APPROVE`**
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**APPROVE.** Commit `a22d002efaf5baa151bb7632797f79813a200884` versus `origin/main` (`1ace3e2`) is a clean four-file change (`+230/−12`). The three-mode cap is numerically faithful to pin-ended Euler, a 350 MPa compressive allowable, and the isotropic NASA SP-8007 knockdown. Tests and `verify.py` both passed, and `git status --porcelain` was empty before and after.

## Receipts

- Unit tests: `Ran 7 tests` … `OK` (`UNITTEST_EXIT:0`).
- `verify.py`: `[PASS] … (7/7 controls): OK` (`VERIFY_EXIT:0`).
- Working tree stayed clean.

`results/certificate.json` cable-pretension window, reproduced by `evaluate_local_strut_compression` on the 5 m K13D2U strut (`A = 1.2175488571×10⁻⁴ m²`, `L = 0.103553 m`, `E1 = 562.4 GPa`, `η = 0.80`, `K = 1`):

| Quantity | Live value | Certificate |
|---|---|---|
| Governing mode | `kink_band_compression` | same |
| `P_Euler` | `2,781,767.05 N` (22.847 GPa) | `2781767.05 N`, `22.85 GPa` |
| `P_kink` | `42,614.21 N` (350 MPa) | `42614.21 N` |
| `P_shell` | `931,177.35 N` (7.648 GPa knocked down) | `931177.43 N` (round-to-cent) |
| `γ` | `0.88812342` | `0.8881` |
| `R_mid/t` | `4.5` exactly | not stored |
| SF at `3×` pretension | `803.541` | `803.54` |

`T_pre = 50/(2√2) = 17.6777 N` (certificate `17.678`). `3T = 53.033 N`. `42614.21 / 53.033 = 803.54`. Prior Euler-only SF of `52,453.5×` on `2,781.77 kN` is retained as `local_tube_euler_elastic_N` and is no longer the allowable.

Section: `R_out = 10.376 mm`, `t = 2.075 mm`, `R_mid = 9.338 mm`, `L/ρ = 15.59`. `I` matches `π/4 (R_out⁴ − R_in⁴)` to `6×10⁻¹⁶` relative. `A = 2π R_mid t` to `4×10⁻¹⁶` relative.

## Equation audit

**Euler (`verify.py:70–72`, call at `:249` with `K_eff=1`).** `I = A²(1+η²)/(4π(1−η²))` and `P = π² E1 I / (K L)²`. That is the pin-ended column. `K = 1` matches the previous `π²EI/L²` path. Elastic tube-to-solid gain `(1+η²)/(1−η²) = 4.555…` at `η = 0.80`.

**Kink cap (`verify.py:74`, `:95–96`).** `P_kink = σ_kink A` with `σ_kink = 350 MPa`. It binds first: `42.61 kN` versus Euler `2,781.77 kN` and shell `931.18 kN`. Allowable stress is `350.0 MPa`. The docstring at `verify.py:51` calls this a Budiansky–Fleck limit; the code is a prescribed allowable, not a misalignment/shear kink-band solution. README line 28 states the 350 MPa cap directly, and the certificate uses it for the safety factor.

**SP-8007 (`verify.py:86–91`).** `φ = √(R_mid/t) / 16`, `γ = 1 − 0.901(1 − exp(−φ))`. For this strut `R_mid/t = (1+η)/(2(1−η)) = 4.5`, `φ = 0.132583`, `γ = 0.888123`. Classical orthotropic stress is `σ_cl = √(E1 E2) (t/R_mid) / √(3(1−ν12 ν21))` with `ν21 = ν12 E2/E1 = 0.004267`. Isotropic reduction `E1 = E2`, `ν21 = ν12` recovers `E t / (R √(3(1−ν²)))`. `E2 = 8 GPa` and `ν12 = 0.30` enter only there. `φ` has no `(E_L/E_T)` factor; it is the isotropic SP-8007 (1968) geometric curve. A later composite extension `φ ← φ (E2/E1)^{1/4}` would move this strut from `931.2 kN` to `1,006.2 kN` (`γ = 0.960`). Kink still governs.

**`η = 0.99` switch (`verify.py:253–255`, test `tests/test_physical_hardening.py:42–48`).** Same `A` and `L`: `R_mid/t = 99.5`, `φ = 0.623436`, `γ = 0.582026`, `σ_cl = 389.46 MPa`, knocked-down stress `226.68 MPa`, `P_allow = 27,598.83 N`. Mode is `sp8007_local_shell_buckling`. Elastic gain is `99.503`; effective gain is `0.6476` (below 1). The orthotropic-`φ` counterfactual is still shell: `321.49 MPa` and `39,142.7 N`, still under `350 MPa` and under `P_kink`.

**Slender check (test `:50–53`).** `A = 1×10⁻⁵ m²`, `L = 2 m`, `E = 195.8 GPa`, `η = 0.50`, `σ_kink = 1500 MPa`. `R_mid/t = 1.5`, mode `euler_column_buckling`, `P_allow = P_Euler = 6.40754 N`, gain `5/3 = 1.6667`.

**Fail-closed inputs (`verify.py:26–68`).** Bool, NaN, Inf, non-positive area/length/moduli/kink stress, and `η ∉ [0, 1)` raise `CheckFailure`. `η = 0` skips the shell formula (`γ = 1`, `P_shell = +∞`) and returns a dummy `R_mid/t = 0.5` (`verify.py:76–80`). That path is not written into the certificate.

## Honesty and merge

README line 28 matches the certificate: unphysical `22.85 GPa` Euler stress, kink governing at `42.61 kN`, SF `803.54×`, `7/7` controls. `local_tube_buckling_N` changed meaning from Euler load to `P_allow`; Euler, kink, and shell now have their own keys (`verify.py:298–306`). The two new controls reject only when kink actually governs and when the `η = 0.99` shell cap cuts effective gain below 1 (`verify.py:268–280`).

The 15 m T1100G path is still global Haringx inside `evaluate_incentre_mast`. The three-mode local cap is applied to the 5 m pretension strut only, which is the case README quantifies.

Non-blocking notes, not merge conditions:

- `tests/test_physical_hardening.py:7–8` says `η = 0.98`, `R_mid/t = 99`, and elastic gain `49.5×`. The test body uses `η = 0.99`. At `η = 0.99`, `R_mid/t = 99.5` and elastic gain is `99.50`. The `49.5` figure is `R_mid/t` at `η = 0.98`. `verify.py:253` is the correct statement.
- Baseline shell output is outside the thin-wall range (`R_mid/t = 4.5`, classical stress `8.611 GPa`). It does not govern. The certificate stores `931177.43 N` and `γ = 0.8881` without `R_mid/t`.
- `350 MPa` is an explicit allowable, not a computed Budiansky–Fleck stress (`verify.py:51`).
