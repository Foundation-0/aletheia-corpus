# External R2 Structural/ACI PR Review Report: `aska-physical/funi-floors` (`HEAD ff1a5fae`)

- **Report ID:** `REVIEW-ASKA-FUNI-FLOORS-GROK47-R2`
- **Date (UTC):** `2026-11-25T09:34Z`
- **Reviewer Provenance:** xAI **Grok 4.7** (`grok-4.7`, `--reasoning-effort medium`, via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-funi-floors-physical-fix` (`HEAD ff1a5fae8c54575c33fc4bd6fe776eaf37b105f3` vs `origin/main @ ae324547`, `5 files, +359/-24`)
- **Prior Rounds:** `REVIEW-ASKA-FUNI-FLOORS-GLMFLASH.md` (`APPROVE`), `REVIEW-ASKA-FUNI-FLOORS-GROK47.md` (`REQUEST_CHANGES` — 3 structural/ACI blockers)
- **Verdict:** **`APPROVE`** (**DUAL CROSS-FAMILY `APPROVE`** complete — all 3 prior structural/ACI blockers independently verified closed!)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**APPROVE.** All three prior structural/ACI blockers are closed at `ff1a5fae` versus `origin/main` (`ae324547`): 5 files, +359/−24. Unittest 10/10 OK, `verify.py` prints `13/13 controls: OK`, and `git status --porcelain` is empty before and after.

### Blocker 1 — half-bay quarter-span kern and consistent H — closed
`verify.py:158-184` and `verify.py:226-233`. Service pattern thrust and moment use the same compatible H, not service H.

Independent receipt (`q_dead = 1.91347 kPa`, `w_dead+sdl = 8.74042 kN/m`, `w_live = 45 kN/m`, `L = 9 m`, `f = 0.285 m`):

- `M_beam(L/4) = (3/32)·w_dead·L² + (1/16)·w_asym·L² = 294.185 kN·m`
- `H_pattern = 1,141.77 kN` (rigid average-load thrust `1,109.86 kN`, then the same χ–P_SMA compatibility)
- `z(L/4) = 0.75f = 0.21375 m` → `M = 294.185 − 1,141.77·0.21375 = 50.132 kN·m`
- `e = 50.132/1,141.77·1000 = 43.91 mm`

Kerns: shell `55/6 = 9.17 mm`; rectangular rib `115/6 = 19.17 mm` (not `380/6`). T-section from the top fiber: `A = 180,600 mm²`, `ȳ = 32.467 mm`, `I = 9.340×10⁷ mm⁴`, `c_bot = 82.533 mm` → lower kern `I/(A·c_bot) = 6.27 mm`. Booleans are `e <= kern` → `within_shell_kern=False`, `within_local_rib_kern=False`. README section 2 states the same four numbers and the tension-reinforcement finding.

### Blocker 2 — ACI 318-19 §8.4.2.3.2 and §8.4.4.2.3 — closed
`verify.py:447-453` and the stress block in `evaluate_punching_shear_collar`. No §8.10.7.2 and no `L³`.

- `ℓ_n = 9.0 − 0.5 = 8.5 m`, `ℓ_2 = 9.0 m`
- `M_sc = 0.07·(0.5·1.6·15)·ℓ_2·ℓ_n² = 0.07·7803 = 546.21 kN·m` (dead cancels on equal spans; `q_Lu` is factored)
- `b1 = b2 = 835 mm`, `b0 = 3,340 mm`, `γ_v = 2/5 = 0.40`
- `J_c = d·b1³/6 + b1·d³/6 + d·b2·b1²/2 = 1.352528651×10¹¹ mm⁴`
- `v_u,conc = 2,208.02×10³/(3340·335) = 1.9734 MPa`
- `Δv_u = 0.40·546.21×10⁶·417.5/J_c = 0.6744 MPa`
- `v_u = 2.6478 > 2.4635 MPa` → utilization `1.0748 (107.48%, FAIL)`. Concentric collar stays `2,208.02/2,756.40 = 80.11% PASS`.

### Blocker 3 — six SymPy theorems — closed
`verify.py:28-82` runs six `require`s, and `results/certificate.json` `symbolic_theorems` records all six, including `octagonal_45deg_truss_projection` (`2·Ad·ffd·sin(π/4) == √2·Ad·ffd`). `gamma_v_expr.subs(b2, b1) - 2/5` is at `verify.py:71` and simplifies to 0 (square `γ_v = 2/5`). `verify.py` exits 0 only if those identities hold.

### CFRP, certificate, tree
ACI 440.2R-17 §11.4.1.2 cap is `min(0.004, ε_fe)` at `verify.py:199-206`. `φV_c = 22.503 kN` and `φV_f = 215.985 kN` → **`238.49 kN > 185.60 kN`**. `ε = 0.0065` still clamps to `0.004` (the old `373.48 kN` path is gone). Live `solve_funicular_cassette` / `evaluate_punching_shear_collar` match `results/certificate.json` on `H`, `M`, `e`, both kerns, both booleans, `M_sc`, `Δv_u`, `v_u`, and `φV`. README cites `238.49 kN`, the kern fail, and the `107.48%` pattern-moment fail, and says six theorems and `13/13` controls.

Non-blocking: `verify.py:29` still says “four” theorems. The function checks and returns six, and the README and certificate both say six.
