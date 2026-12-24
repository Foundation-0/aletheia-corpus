Fast clean-room exact-Q mathematical tomography of **Looped LM Contraction-Halting Obstruction & Period-3 Cesaro Cancellation** (motivated by public `arXiv:2612.looped-language-models-reasoning` — 100% clean-room exact `int`/`Fraction` derivation, zero floats, zero bare `assert`s, zero external code). MUST finish in < 120s.

Write `./verify_loop_halting_operators.py` using ONLY Python stdlib `int`/`fractions.Fraction` (deterministic JSON `./LOOP_HALTING_CERT.json`), verifying 4 exact theorems:
1. **Contraction-Halting Amplification & False-Halt Witness (`contractive_step_vs_fixed_point_error`):**
   For an affine contraction $h_{t+1} = \rho h_t + (1 - \rho) h^*$ ($\rho \in (0, 1) \cap \mathbb{Q}$):
   - Exact identity for ALL $t \ge 0$: $\|h_t - h^*\| = \frac{1}{1 - \rho} \|h_{t+1} - h_t\|$, and $\|h_{t+1} - h^*\| = \frac{\rho}{1 - \rho} \|h_{t+1} - h_t\|$!
   - Constructive false-halt witnesses over exact `Fraction` (e.g. $\rho = 19/20, 49/50, 99/100$): at step $t$ where relative step change $\delta_t = \|h_{t+1} - h_t\| / \|h_t\| < 1/20$ (`< 5%` halting threshold!), the true remaining distance $\|h_t - h^*\|$ STILL exceeds the readout argmax margin $\Delta_{\text{margin}}$, so halting at $\delta_t < 5\%$ locks in the WRONG top-1 class while continuing to $2t$ flips to the CORRECT top-1 class!
   - Also verify the **Wrong-Attractor Contraction Obstruction**: when $h^*$ itself lies in the wrong argmax cone, $\delta_t \to 0$ exponentially while accuracy stays `0%` for ALL $t \ge 0$ (zero correlation between small $\delta_t$ and correctness!).
2. **Exact Period-3 Cycle & 3-Loop Cesaro Cancellation (`period3_cesaro_exact_annihilation`):**
   Consider the exact rational $2 \times 2$ companion matrix of the period-3 cyclotomic polynomial $\Phi_3(x) = x^2 + x + 1$:
   $$R = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$$
   - Verify exact matrix identities over `int`/`Fraction`: $R^3 = I_2$, $I_2 + R + R^2 = 0$, and for ANY affine period-3 recurrence $h_{t+1} = R(h_t - h^*) + h^*$ ($h_0 \neq h^*$):
     - Single-step residual $\|h_{t+1} - h_t\|$ NEVER decays (constant nonzero period-3 orbit!).
     - **3-Step Cesaro Average** $\bar{h}_t = \frac{1}{3}(h_t + h_{t+1} + h_{t+2}) = h^*$ **EXACTLY FOR EVERY $t \ge 0$** (completely annihilates the period-3 limit cycle in one 3-loop window, and more generally for $h_{t+1} = \alpha R(h_t - h^*) + h^*$ shrinks cyclic error by factor $\frac{1 - \alpha^3}{3(1-\alpha)}$ vs $\alpha$)!
3. **Exact Non-Final Loop KV-Sharing Bias vs Depth Tradeoff (`intermediate_kv_vs_final_kv`):**
   On a 2-channel linear state decomposition $h_t = h_t^{\text{curr}} + h_t^{\text{fut}}$ where current-token subspace converges fast ($\rho_c = 1/4$) while future-token subspace drifts/rotates late ($\rho_f = 9/10$ or period-3), verify in exact `Fraction` that sharing an intermediate loop $t^* = \lceil T/2 \rceil$ preserves current-token readout margin (`100%` top-1 match on current token) while avoiding late-loop drift / period-3 phase mismatch!
4. Run 3x `-I -B`, `-I -O -B`, `-I -B -W error` bit-exact parity checks on `./verify_loop_halting_operators.py`, write `./LOOP_HALTING_CERT.json`, `./LOOP_HALTING_SUMMARY.md` (<= 25 lines), and `./portal682_loop_halting_receipt.txt` (<= 20 lines with `CHECKS_PASSED`, `CERT_SHA256`, `FALSE_HALT_WITNESSES`, `PERIOD3_CESARO_EXACT`, `INTERMEDIATE_KV_VERIFIED`, `VERDICT=PASS`).
