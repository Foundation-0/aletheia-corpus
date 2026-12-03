# REVIEW-ASKA-CFRP-TRUSS-GROK47-R2 — Cross-Family R2 Structural/ACI/Composite-Mechanics Review of `aska-physical/cfrp-truss`

- **Review ID:** `REVIEW-ASKA-CFRP-TRUSS-GROK47-R2`
- **Timestamp:** `2026-11-25T10:09Z`
- **Reviewer Provenance:** xAI **Grok 4.7** (`grok-4.7`, `--reasoning-effort medium`, via `grok 1.0.92`, `--no-subagents --disallowed-tools search_replace`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Repository & Target Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-cfrp-truss-physical-fix/` — branch `fix/physical-truss-hardening` @ `125486fd1fd36815580c171e780896523c0694bd` vs `origin/main` (`8 files, +405/-41`)
- **Post-Review Repo Hygiene:** `git status --porcelain` verified empty (`HEAD 125486fd1fd36815580c171e780896523c0694bd` untouched)
- **Verdict:** **`REQUEST_CHANGES`** — **Blockers 1 & 2 (all solver physics, unmixed free bodies A & B, true ISO 898-1 `A_se = 36.609 mm²`, and live `results/certificate.json`) are 100% CLOSED.** Remaining blocker is strictly documentation/test sync (`HANDOFF.md:13-14` still publishes stale pre-fix `0.947 <= 1.0` pass on bare `12×8` and `0.518` on `2×8`, plus `494.55`, `228.07`, `22.16 <= 43.93` and literal checks missing across `CHANGELOG.md`, `HANDOFF.md`, and `tests/test_physical_hardening.py`).

---

## Independent Verbatim Reviewer Output

**REQUEST_CHANGES.** Blockers 1 and 2 are closed in the solver and in the live certificate. Blockers 3 and 4 are not: `HANDOFF.md` still publishes the pre-fix pass numbers, and `CHANGELOG.md`, `HANDOFF.md`, and `tests/test_physical_hardening.py` do not lock the full numeral set.

HEAD `125486fd1fd36815580c171e780896523c0694bd` vs `origin/main`: 8 files, `+405/−41`. `git status --porcelain` is empty. `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`.

Live receipts:
- `python -I -B verify.py` → `[PASS] cfrp-truss v0.3.1 … (14/14 controls): OK`
- `python -I -O -B verify.py` → same `14/14` PASS
- `python -B -m unittest discover -s tests` → `Ran 19 tests … OK`

### Blocker 1 — closed

`verify.py:697-716` keeps two free bodies apart. Free Body A is the pad-friction tie: `T = F / (cos θ + μ sin θ)`, `N_up = T sin θ`, `V_pry = T cos θ`, with the runtime check `V_pry + μ N_up == F` at `verify.py:703-705`. Free Body B is only `(N_bar, V_bar) = (F cos θ, F sin θ)` at `verify.py:715-716`. SymPy identity 4 is `N_bar² + V_bar² − F² == 0` at `verify.py:471-475`; identity 5 is the pad-friction balance at `verify.py:478-482`. There is no `max(T_ult, F cos θ)` and no `V_bar_with_pad_friction_kN`.

§17.8 uses only Free Body A (`verify.py:718-721`). The bar check is `T_ult <= φT` at zero shank shear, AND the conjugate pair with `(N_bar/φT)² + (V_bar/φV)²` (`verify.py:730-731`). Those demands are not mixed into one non-conjugate pair.

At 45°, μ = 0.40, `F = 180.449 kN`: `T_ult = 182.28 kN`, `N_up = V_pry = 128.89 kN`, and `128.89 + 0.40×128.89 = 180.449`. Certificate `results/certificate.json:136-156`: `interaction_5_3 = 1.0266`, `tension_shear_interaction_17.8 = false`, `N_bar = V_bar = 127.6` (2 d.p. of `127.60`), `hypot = F`. Hand check of §17.8 with `φN_ag = 195.76`, `φN_st = 445.1`, `φV_cpg = 421.63` gives `0.9311^(5/3) + 0.3057^(5/3) = 1.0265`.

### Blocker 2 — closed

`verify.py:870-879` sets `A_se_ratio = ((8 − 0.938194×1.25)/8)² = 0.728303` and calls the group with `f_uta = 800 MPa`, `τ = 480 MPa = 0.6×800`. `A_se = (π/4)×6.8272575² = 36.609 mm² = 0.7283 A_g`, not `0.75 A_g`. `φ = 0.75` on tension and `φ = 0.65` on shear are at `verify.py:727-728`. Certificate: 14×8 `φT = 307.51`, `φV = 159.91` (`certificate.json:233-234`); 2×8 `φT = 43.93`, `φV = 22.84` (`certificate.json:81-82`). Tests pin `A_se_bar_mm2 == 36.609` at `tests/test_physical_hardening.py:117-118`.

### Blockers 3 and 4 — not closed

`results/certificate.json` matches the required set: bare 12×8 `§17.8 = 1.0266`, `mat_inter_sq = 18.834`; bare 2×8 `mat_inter_sq = 10.0236`; steel 14×8 `φN_stirrups = 494.55`, `φN_ag = 228.07`, `φT = 307.51`, `§17.8 = 0.7959`, `V_bar = 127.6 ≤ 159.91`, `mat_inter_sq = 0.8089`; steel 2×8 `T_ult = 22.16 ≤ 43.93`, `V_bar = 15.51 ≤ 22.84`, `§17.8 = 0.5616`, `mat_inter_sq = 0.586`.

`README.md:27-28` carries that full set.

These do not:

| Required numeral | CHANGELOG.md | HANDOFF.md | tests/test_physical_hardening.py |
|---|---|---|---|
| `1.0266`, `18.834`, `10.0236` | present (`:7`) | present (`:23`) | absent (`:95-112` only checks `> 1` and `V > 4 φV`) |
| `494.55`, `228.07` | absent | absent | absent |
| `22.16 ≤ 43.93` | absent | absent | absent |
| `0.5616`, `15.51 ≤ 22.84`, `307.51`, `127.60 ≤ 159.91` | present (`:7`) | present (`:23`) | absent as literals (`:120-125` locks only `0.586`, `0.7959`, `0.8089`, plus `T ≤ φT` and `V < φV`) |

`HANDOFF.md:14` still certifies the pre-fix 12×8 end anchorage as a pass: `T_dowel = 182.28 ≤ 195.76` and `interaction = 0.947 ≤ 1.0`. The live record for that geometry is `interaction_5_3 = 1.0266` with `tension_shear_interaction_17.8: false` (`certificate.json:152-156`). `0.947` is the old pryout (`V_pry ≈ 77.34 kN`). `HANDOFF.md:13` still says the 2×8 stitch interaction is `0.518`; the certificate value is `0.5616` (`certificate.json:40` and `:76`). `README.md:26` rounds that same interaction to `0.562`, which is consistent.

To close 3 and 4: replace `HANDOFF.md:13-14` with the v0.3.1 certificate (`1.0266` fail on bare 12×8; `0.5616` on the 2×8 stitch; 14×8 Class 8.8 as the passing end group), and put `494.55`, `228.07`, and `22.16 ≤ 43.93` into `CHANGELOG.md`, `HANDOFF.md`, and literal assertions in `tests/test_physical_hardening.py` next to the numbers already pinned at `:117-123`.
