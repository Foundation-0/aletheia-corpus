# External Composite-Mechanics PR Review Report: `aska-physical/fibral-rigidity` (`HEAD 4202f7e7`)

- **Report ID:** `REVIEW-ASKA-FIBRAL-RIGIDITY-GROK47`
- **Date (UTC):** `2026-11-25T09:34Z`
- **Reviewer Provenance:** xAI **Grok 4.7** (`grok-4.7`, `--reasoning-effort medium`, via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-fibral-rigidity-physical-fix` (`HEAD 4202f7e793196844b5aa1a3014f09e2565c4bc2c` vs `origin/main @ d66ea4f`, `5 files, +300/-7`)
- **Verdict:** **`REQUEST_CHANGES`** (Algebra, SP-8007 mechanics, `effective_tube_gain=1.0x`, and `strict_finite_min` all hold; 3 crisp README/test/epistemic-honesty blockers caught)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**REQUEST_CHANGES.** The Euler / kink / shell algebra in `evaluate_tubular_compressive_limit` is right, the 5% tube gain really is 1.0× for all five grades, and the tests match the certificate. The new headline claim does not: it quotes a tensile stress the checker does not compute, labels unsourced kink allowables `PROVEN`, and leaves the benchmark table on the old tensile crossover.

HEAD `4202f7e793196844b5aa1a3014f09e2565c4bc2c` vs `origin/main` (`d66ea4f`), 5 files, +300/−7. `git status --porcelain` empty. `unittest discover -s tests`: 8 tests OK. `python -I -B verify.py`: `[PASS] … Controls (8/8)`.

## Algebra that checks out

Pin-jointed solid circle, `K = 1`, `r_g = r/2`:

`σ_E = π² E (r_g /(K L))²` ⇒ `r/L = (2K/π) √(σ/E)`.

At `K = 1` that is `(2/π) √(σ/E)`. `verify.py:806-808` and `verify.py:838` implement that, with `σ` and `E` both in GPa (`MPa/1000`). Same section as the old tensile line `√(4σ/(π² E))` at `verify.py:973`.

Same-area circular tube: `I/A = r_o²(1+η²)/4`, so the Euler multiplier is `(1+η²)/(1-η²)` (`verify.py:823`). `η = 0.80` → `1.64/0.36 = 4.555556`, matching every `hollow_tube_eta08_buckling_gain`.

Mid-radius shell slenderness `R_mid/t = (1+η)/(2(1-η))` (`verify.py:829`). `η = 0.99` → `99.5`.

Classical orthotropic axisymmetric stress (`verify.py:833`):

`σ_cl = √(E_L E_T) · (t/R) / √(3(1−ν₁₂ν₂₁))`, with `ν₂₁ = ν₁₂ E_T/E_L` (`verify.py:831`).

Isotropic reduction is the standard `E (t/R) / √(3(1−ν²))`. `×1000` takes GPa to MPa. NASA SP-8007 knockdown `γ = 1 − 0.901(1 − e^{−√(R/t)/16})` (`verify.py:830`) is the usual Weingarten `φ`.

Independent K13D2U receipts (`E₁ = 562.4 GPa`, `E₂ = 8`, `ν₁₂ = 0.30`, `L = 2(√2−1)`, cell volume 8), aligned with `results/certificate.json`:

| Quantity | Independent | Certificate |
|---|---|---|
| `η=0.80` `γ` | 0.88812 | 0.888123 |
| `η=0.80` `γ σ_shell` | 7648 MPa | 7647.97 |
| Euler tube at `ρ̄=5%` | 69109 MPa | 69108.53 |
| Solid compressive `ρ̄_crit` | 0.001154 | 0.001154 |
| Tube compressive `ρ̄_crit` | 0.000253 | 0.000253 |
| `η=0.99` `γ σ_shell` | 226.68 MPa | 226.68 |

At `ρ̄ = 5%`, tube Euler is 17.1–69.1 GPa and `η=0.80` shell is 3.8–7.6 GPa, all above the kink caps (1200, 1470, 1500, 750, 350 MPa). Allowable is the kink stress, so `effective_tube_gain = σ_kink/σ_kink = 1`. Hollowing does not raise `P/A` once kink governs. `η=0.99` shell 226.68 MPa is below 350, gain `226.68/350 = 0.648`. At `ρ̄ = 0.0005`, T1100G Euler (~241 MPa) is below both caps, so the full 4.556× geometric gain returns. That split is what `verify.py:849-856` and `verify.py:1049-1059` encode.

`strict_finite_min` (`verify.py:91-99`) runs every argument through `strict_finite` (`verify.py:56-77`), which rejects bool, NaN, Inf, and overflow before the comparison. Python `min` is not used on this path. Zone-B tests passed, and `verify.py` accepted `results/certificate.json` unchanged.

## What blocks the claim

1. **Wrong tensile number.** README line 28 and `tests/test_physical_hardening.py:6` say K13D2U tensile **2,346 MPa**. The checker’s own ROM value is **2,225.54 MPa** (`sigma_tensile_CFRP_Vf60_MPa` in the certificate). Nothing in the diff computes 2346. The test only checks `350 < 0.20 × tensile`, so CI stays green. The same comment (`test_physical_hardening.py:54`) says T1100G tensile 4,209 MPa; the certificate has **4,230.25 MPa**.

2. **`PROVEN` is the wrong label** (README line 17 vs line 28). The `K=1` crossover is an identity. The kink table `verify.py:784-790` (350 MPa for K13D2U and the other four grades) is an uncited literal, not a datasheet field and not a proof. The 227 MPa shell figure additionally assumes one `E₂ = 8 GPa`, `ν₁₂ = 0.30` for every grade (`verify.py:800-801`), including pitch fiber, and it is the axisymmetric classical stress times the **isotropic** SP-8007 `γ`. `G_LT` never enters, so for `E₁/E₂ ~ 70` that 227 MPa is not a lower bound. Call the envelope `VERIFIED` arithmetic and the allowables `KNOWN` only with a citation.

3. **The visible benchmark is still the tensile crossover.** README lines 41–45 still list hollow-tube `ρ̄_crit` as 0.62%, 0.87%, 0.88%, 0.30%, **0.16%**. Those are `hollow_tube_eta08_critical_rho_bar` from tensile strength (`verify.py:973-976`). Compressive `ρ̄_crit` for K13D2U `η=0.80` is **0.025%** (`0.000253`). At the table’s `ρ̄=5%` the compressive gain is 1.0×. README lines 53 and 63 still say **7** controls; the run prints **8/8**.

Code nits, not the blocker: return keys say `*_5pct` even when `rho_bar` is not 0.05 (`verify.py:868-873`); the certificate writes `"K_eff_pin_jointed": 1.0` as a literal (`verify.py:972`) instead of the value the function returns; `η = 0` uses a `1e12` MPa shell sentinel (`verify.py:826`).
