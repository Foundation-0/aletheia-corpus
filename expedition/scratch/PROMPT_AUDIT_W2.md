# Adversarial Audit: Mission W2 (Isolated Copy)
You are auditing an isolated copy of Mission W2 in CWD (`w2_lora_surgery.py`, `test_w2_lora_surgery.py`, `HALO_WS_SURGERY_MEMO.md`, `w2_results.json`).
DO NOT touch any files outside CWD. Write your concise audit report to `AUDIT_W2.md` in CWD (`<=50` lines) and finish promptly.

Check thoroughly:
1. **Mathematical Rigor & Oracle Independence:** Verify the constrained rank-$r$ solver `Y = C U' + J N + [(I-J)N]_{r-t}`, the `TwoSided-SVD` readout-anchored formulation, the `Fraction` exact oracle (0 shared code with NumPy/PyTorch), and the Law-5 principal-angle energy identity `||Q U_r||_F^2 = k_r - sum(c_i^2)`.
2. **Baselines & Negative Controls:** Verify `LinearAvg`, `TIES`, `DARE`, `MatchedRandomNull`, `OrthNull-SVD`, `TwoSided-SVD`, and all `10` R5 negative controls are fair, non-tautological, and fail-closed.
3. **Portability & Memo Honesty:** Check `select_cpu_wheel()` / PyTorch loading in `w2_lora_surgery.py` for portability traps (e.g., what if CPU wheel cache is absent on another host?), and verify `HALO_WS_SURGERY_MEMO.md` makes zero overstated claims about live 31B HALO performance.
4. Classify findings strictly as `P0` / `P1` / `P2` with `file:line`, and give an honest Law-4 verdict (`PROMOTED` / `PARTIAL` / `FALSIFIED`) + novelty (`N0` / `N1`).
