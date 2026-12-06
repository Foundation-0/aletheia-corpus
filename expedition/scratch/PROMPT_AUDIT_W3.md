# Adversarial Audit: Mission W3 (Isolated Copy)
You are auditing an isolated copy of Mission W3 in CWD (`w3_micro_braid.py`, `test_w3_micro_braid.py`, `w3_results.json`).
DO NOT touch any files outside CWD. Write your concise audit report to `AUDIT_W3.md` in CWD (`<=50` lines) and finish promptly.

Check thoroughly:
1. **Mathematical Rigor & Oracle Independence:** Verify the exact `Fraction` oracle for `ProbFormer Eq.(33)` shift-invariance (`0` vs `133722607/694575`), `HBRI` read-null invariance (`0/0`), band-weight quadrature (`mean == 1`), and antipodal pole-shift involution, plus the dense `torch.autograd.grad` differential check in `test_w3_micro_braid.py`.
2. **`SOP-22b` Matrix & Honesty:** Verify the 8-arm `SOP-22b` matrix (`B0`, `A1..A3`, `P12/P13/P23`, `FULL_BRAID`), the `16,384`-draw float64 Monte Carlo calibration, the `total_field` residual-variance calibration, the honest split verdict (`matches_or_beats_all: false` on spread), and all `12` R5 negative controls.
3. **Portability & Engineering Hygiene:** Check `select_cpu_wheel()` for portability traps (what if UV CPU wheel cache is absent on another host?), bare `assert`s, host-path literals, or hidden RNG seeding issues.
4. Classify findings strictly as `P0` / `P1` / `P2` with `file:line`, and give an honest Law-4 verdict (`PROMOTED` / `PARTIAL` / `FALSIFIED`) + novelty (`N0` / `N1`).
