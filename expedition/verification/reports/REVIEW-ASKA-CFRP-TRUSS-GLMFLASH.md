# External Code/Test/R4 PR Review Report: `aska-physical/cfrp-truss` (`HEAD ae3bea38`)

- **Report ID:** `REVIEW-ASKA-CFRP-TRUSS-GLMFLASH`
- **Date (UTC):** `2026-11-25T09:40Z`
- **Reviewer Provenance:** Zhipu **GLM 5.3 Flash** (`zai-glm-5-3-flash` via Mistral Vibe CLI `3.1.4`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-cfrp-truss-physical-fix` (`HEAD ae3bea3846150d6d3c469d9aea3a1ec093c8b9e9` vs `origin/main`, `8 files, +376/-41`)
- **Cross-Family Status:** Leg 1 (`APPROVE`) — awaiting structural/ACI/mechanics leg `REVIEW-ASKA-CFRP-TRUSS-GROK47.md`
- **Verdict:** **`APPROVE`** (notes minor prose-only last-digit rounding `0.9318` vs cert `0.9317`)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

## Review: `aska-physical/cfrp-truss` @ `ae3bea3` vs `origin/main` (8 files, +376/−41)

All checks executed read-only (`PYTHONDONTWRITEBYTECODE=1`, `-I` isolated, no `-c` file writes); `git status --porcelain` empty before and after; `results/certificate.json` sha256 unchanged across all runs.

### Executive verification matrix

| Gate | Result |
|---|---|
| `verify.py` `-I -B` | PASS, `14/14 controls` (rc=0) |
| `verify.py` `-I -O -B` | PASS, identical output (rc=0) |
| `verify.py` `-I -B -W error` | PASS, zero warnings escalated (rc=0) |
| Certificate parity | Byte-exact: `verify.py:959-963` compares `render_certificate_bytes(run_verification())` against the checked-in file; also asserted JSON-equal in `tests/test_verify_O_safety.py:63-69` |
| Bare `assert` gates | Zero — grep on all tracked `*.py`, plus three independent AST guards (`tests/test_physical_hardening.py:29-41`, `test_verify_O_safety.py:29-33`, `test_nan_and_zone_b_hardening.py:53-56`) |
| Raw `min`/`max` | Zero builtin calls in `verify.py` (AST-enforced); only NaN-safe `finite_min`/`finite_max` helpers (`verify.py:51,58,78`). One raw `max()` exists off the verification path in `studies/volkersen-anchor-audit/volkersen_anchor_audit.py:246,359` — acceptable, not certificate-critical |
| `unittest discover -s tests` | 19/19 OK under `-I -B`, `-I -O -B`, and `-I -B -W error` |
| Must-fail controls | 14 controls, all `rejected: true`, independently proven live by sabotage tests (`test_verify_O_safety.py:71-89, 124-166`) |

### Physics review of the two fixes

1. **Bar-axis ILSS, `verify.py:705-712`** — the `V_guil = 0` bypass is fully removed: `V_bar = F_horiz_ult·sin(θ)` and `N_bar_proj` are now computed for every `θ ∈ (0, 90]`, and `pass_mat` (`verify.py:723-727`) adds both the shear gate and a quadratic axial-shear interaction. Continuity across the old 89° cliff is explicitly regression-tested at 88.9°/89.0° (`test_physical_hardening.py:79-90`), and monotone `V_bar` growth with `θ` at 15°–90° (`:42-62`). New parameters `f_dowel_tens_MPa`/`tau_dowel_shear_MPa` (`verify.py:627`) are fail-closed validated (`:637-641`) and default to legacy CFRP values, so existing callers are unaffected.
2. **Single-counted pad friction, `verify.py:694-702`** — `V_pry = T_ult·cosθ` with a runtime equilibrium guard `|V_pry + μ·N_up − F_horiz| ≤ 1e-9·max(1, F_horiz)`; SymPy identity `V_pry + μ·N_up − F_cr ≡ 0` added (`verify.py:470-480`, 5 identities total). The test sweeps θ×μ ∈ {30–75°}×{0–0.60} including the historically sign-flipping μ·tanθ > 1 case (`test_physical_hardening.py:94-105`) and pins 128.89 kN vs. legacy 77.34 kN.
3. **Steel alternative** — README figures cross-check against the certificate: 128.89, 15.51/23.52, 127.6/164.67, 29.41, 0.7959, 1.0266, 110.23, 2,354.9 mL, 4×600 cartridges (98.1% = 2354.9/2400 arithmetic ✓); 4.90 kN and 164.67 kN are correctly derived capacities, not stored values. One last-digit prose drift: README/CHANGELOG/HANDOFF cite `dowel_material_interaction_sq = 0.9318` while the certificate stores `0.9317` (README, v0.3.1 findings section; CHANGELOG 0.3.1 entry) — a ≤1e-4 rounding-presentation difference in prose only; the underlying gate (≤1.0) and verify↔certificate byte parity are unaffected. Similarly `494.6` kN vs stored `494.55` is correct round-half-up. Cosmetic, non-blocking.

### Verdict

**APPROVE.**

Every acceptance criterion is met with executed evidence: byte-exact certificate parity in all three interpreter modes, zero `-O`-strippable safety checks (the `require`/`ValueError` discipline is sabotage-tested, `test_verify_O_safety.py:36-41`), zero raw `min`/`max` on the verification path, clean worktree at `ae3bea3`. The single follow-up for a future commit is aligning the `0.9318` prose figure in README.md/CHANGELOG.md/HANDOFF.md with the certificate's `0.9317` — no code change required.

One assumption I did not independently validate: the Class 8.8 steel figures (`f_eff = 600 MPa`, `τ_eff = 360 MPa` from `f_uta = 800`, `A_se/A_g = 0.75`) are taken as given from the README's ISO 898-1 derivation; a materials-level spot check of `A_se/A_g` for threaded rods would be worthwhile before fabrication use.
