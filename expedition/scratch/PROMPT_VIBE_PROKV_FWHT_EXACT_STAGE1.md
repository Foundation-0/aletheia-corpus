Build a clean, self-contained, 100% deterministic exact-Z/Q mathematical certification & quantization benchmark suite in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact/` verifying the exact algebraic unification of Pre-RoPE Offset Removal (`PRO-KV`, arXiv:2612.19709) with Sylvester-Hadamard incoherence (`FWHT`) vs Post-RoPE centering nulls.

Strict requirements:
- Pure Python stdlib ONLY (`int`, `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`). ZERO third-party imports.
- ZERO floating-point arithmetic anywhere in algebraic proof identities or exact rational quantization benchmarks (use `fractions.Fraction` and `int` everywhere; exact uniform symmetric/asymmetric b-bit rounding via exact rational midpoints / nearest-integer rounding).
- ZERO bare `assert` statements (use explicit helper `check(cond, label)` incrementing `total` and `failures`, so `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` execute every single check identically!).
- Write deterministic `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact/PROKV_FWHT_CERT.json` (sorted keys, exact rational strings/integers, zero timestamps).

Verify all 4 pillars with exact zero-shared-code cross-checks:

### Pillar 1 — Exact Rational Pythagorean RoPE Group & Pre-RoPE vs Post-RoPE Variance Separation
- Define exact 2D rational rotations $R(u, v) = \frac{1}{u^2+v^2}\begin{pmatrix}u^2-v^2 & -2uv \\ 2uv & u^2-v^2\end{pmatrix} \in SO(2, \mathbb{Q})$ for integer pairs $(u, v) \ne (0,0)$, plus exact $90^\circ$ ($R_4^t$) and arbitrary rational angle powers $R^t$ ($R_s^\top R_t = R_{t-s}$).
- Verify exact orthogonality $R^\top R = I_2$, $\det R = 1$, group law $R(u_1,v_1) R(u_2,v_2) = R(u_1 u_2 - v_1 v_2, u_1 v_2 + v_1 u_2)$, and norm preservation $\|R_t x\|_2^2 = \|x\|_2^2$ across a broad grid of Pythagorean pairs and $d$-dimensional block-diagonal RoPE matrices ($d \in \{4, 8, 16\}$).
- Verify the exact RoPE-centering non-commutativity & variance-inflation identity for pre-RoPE keys $k_t = c + \delta_t$ ($t = 0, \dots, T-1$):
  - Pre-RoPE centered rotated key: $y_t^{\mathrm{pre}} = R_t(k_t - c) = R_t \delta_t$.
  - Post-RoPE mean: $\bar{k}^{\mathrm{post}} = \frac{1}{T}\sum_{t=0}^{T-1} R_t k_t = \bar{R} c + \bar{\delta}^{\mathrm{post}}$ where $\bar{R} = \frac{1}{T}\sum_{t=0}^{T-1} R_t$.
  - Exact Pythagorean Variance Identity (when $\bar{\delta}^{\mathrm{post}} = 0$ and cross-term $\sum_t \langle R_t c - \bar{R} c, R_t \delta_t \rangle = 0$):
    $$\frac{1}{T}\sum_{t=0}^{T-1} \|R_t k_t - \bar{k}^{\mathrm{post}}\|_2^2 - \frac{1}{T}\sum_{t=0}^{T-1} \|R_t(k_t - c)\|_2^2 = \|c\|_2^2 - \|\bar{R} c\|_2^2 \ge 0.$$
  - General exact algebraic decomposition (no orthogonality assumption): verify exact identity relating post-RoPE centered energy, pre-RoPE centered energy, $\|c\|_2^2 - \|\bar{R}c\|_2^2$, $\|\bar{\delta}^{\mathrm{post}}\|_2^2$, and exact cross-term!
  - Fast-RoPE annihilation witness ($\bar{R} = 0$, e.g. $T=4$ quarter-turn cycle or exact balanced orbit): post-RoPE centering removes ZERO percent of DC energy $\|c\|_2^2$!
  - Slow/zero-frequency control ($\theta = 0 \implies R_t = I \implies \bar{R} = I$): verify $\|c\|_2^2 - \|\bar{R}c\|_2^2 = 0$, proving pre-RoPE and post-RoPE centering coincide identically when RoPE is trivial (exact negative control!).

### Pillar 2 — Exact Sylvester-Hadamard (`FWHT`) Orthogonality, Inner-Product Preservation & Peak-to-RMS Collapse
- Construct exact Sylvester-Hadamard matrices $H_d \in \{-1, +1\}^{d \times d}$ for $d \in \{2, 4, 8, 16\}$ and verify $H_d^\top H_d = d I_d$, exact Parseval identity $\|H_d x\|_2^2 = d \|x\|_2^2$, and exact fused attention-score invariance (ZERO inverse FWHT needed per key!):
  $$\langle q_s, R_t k_t \rangle = \frac{1}{d} \langle H_d q_s, H_d R_t(k_t - c) \rangle + \langle R_t^\top q_s, c \rangle.$$
- Verify exact peak-to-RMS (coherence) collapse on 1-sparse coordinate outlier $e_i$:
  - Before FWHT: $\|e_i\|_\infty^2 / (\|e_i\|_2^2 / d) = d$ (worst-case $d\times$ range inflation).
  - After normalized FWHT ($\tilde{H}_d = H_d / \sqrt{d}$, verified in squared rational form without square roots): $\|H_d e_i\|_\infty^2 / (\|H_d e_i\|_2^2 / d) = 1$ (exact $d\times$ reduction!).
- Verify exact matched null / worst-case adversary for FWHT: for $x = H_d e_1 = (1, 1, \dots, 1)^\top$, $H_d x = d e_1$ INCREASES peak-to-RMS from $1$ to $d$! (Honest Law-3/4 sharpness witness showing FWHT helps sparse spikes and is reversible on flat vectors).

### Pillar 3 — Exact Rational 3-bit & 4-bit Multi-Band RoPE KV Quantization Benchmark (4-Way Ablation + Kill Gates)
- Construct deterministic exact-$\mathbb{Q}$ multi-band RoPE key sequences ($d=8$ and $d=16$, $T=16$ and $T=32$) combining:
  - Fast-RoPE 2D bands ($\bar{R} = 0$ exact $90^\circ$ / exact rational cycles), medium-RoPE bands (Pythagorean rational rotations), and slow-RoPE bands;
  - Shared pre-RoPE DC offset $c$ holding $55\%$–$80\%$ of total key energy (matching the empirical `53–78%` regime in arXiv:2612.19709) PLUS sparse channel spikes in residual $\delta_t$.
- Quantize with exact rational uniform symmetric $b$-bit quantizers ($b \in \{3, 4\}$, integer grid $\{-Q, \dots, Q\}$ where $Q = 2^{b-1}-1$, exact rational scale $\Delta = \|x\|_\infty / Q$ per vector/group) and measure **EXACT rational key-reconstruction MSE** and **EXACT rational attention-logit MSE** across ALL 4 regimes:
  1. `raw` (uncentered post-RoPE)
  2. `post_rope_centered` (Post-RoPE mean subtraction null)
  3. `pre_rope_only` (`PRO-KV` $R_t(k_t - c)$ + exact add-back $R_t c$)
  4. `fwht_post_rope_only` (`FWHT` on post-RoPE centered keys, no pre-RoPE offset removal)
  5. `prokv_plus_fwht` (`PRO-KV` $H_d R_t(k_t - c)$ + exact fused add-back $\langle R_t^\top q_s, c \rangle$)
- Verify Kill Gates with exact rational ratios:
  - `pre_rope_only` beats `post_rope_centered` by `>= 2x` (in fact typically `>= 4x–10x`) key MSE on fast-RoPE bands AND on overall multi-band key MSE and attention-logit MSE!
  - `prokv_plus_fwht` strictly dominates BOTH `pre_rope_only` AND `fwht_post_rope_only` AND `post_rope_centered` when residual $\delta_t$ contains sparse coordinate outliers!
  - Exact negative control (`c = 0`, zero DC offset): `pre_rope_only == raw` identically; Exact negative control (`R_t = I`, zero-frequency RoPE): `pre_rope_only == post_rope_centered` identically!

### Pillar 4 — Exact Mutation / Tamper Negative Controls
- Verify sign-flipped / wrong-sign add-back ($\langle q_s, R_t(k_t - c)\rangle - \langle R_t^\top q_s, c\rangle$) and position-agnostic constant add-back ($\langle q_s, R_t(k_t - c)\rangle + \langle q_s, c\rangle$, i.e. SageAttention-style static shift without $R_t$) strictly FAIL exact attention reconstruction (proving the position-dependent $R_t c$ obstruction!).

Execute and verify:
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact/verify_prokv_fwht_exact.py`.
2. Run all 3 R4 parity modes from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact/`:
   - `python3 -I -B verify_prokv_fwht_exact.py`
   - `python3 -I -O -B verify_prokv_fwht_exact.py`
   - `python3 -I -B -W error verify_prokv_fwht_exact.py`
   Confirm all 3 exit 0, identical total check count, `failures=0`, and identical `PROKV_FWHT_CERT.json` SHA-256.
3. Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact` (must PASS, 0 leaks, 0 bare asserts).
4. Write concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact_receipt.txt` summarizing:
   - Total checks (`N/N`, `failures=0`) across all 3 `-I` modes
   - `PROKV_FWHT_CERT.json` SHA-256
   - `audit-check` result
   - Exact rational MSE table (key MSE & attention-logit MSE & speedup ratios across all 5 ablations + negative controls)
   - Exact Pure-Init Lean v4.36.0 `[]`-axiom theorem blueprint ready for `Moissanite-Labs/siliquant`.
