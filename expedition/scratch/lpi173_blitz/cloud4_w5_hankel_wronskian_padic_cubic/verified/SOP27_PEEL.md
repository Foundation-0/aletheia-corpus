# SOP-27 Peel — Four-Orbit Super-Vandermonde Factorization & All-Depth $p$-Adic Lifting (`cloud4_w5`)

## Core Mechanism
- **Exact factorization (`step`, `cols`, `rows`, `factor`):** `liftRow` pulls out $q^{10} a b c d$ across the four rows, and reducing the remaining matrix `red q x` extracts the Vandermonde $\Delta(X)$ times an explicit positive residual $R_q(X)$ linear in $q$.
- **Affine $q$-dependence & quadratic jet (`jet`, `law`, `allDepths`):** Writing $R_q(X) = R_0(X) + S(X) q$, the jet congruence $g^2 \mid R_q(gX) - L_q(gX)$ pins $S(pX) \equiv 2 \pmod p$. For every odd prime $p = 1 + 2m$, $p \mid 1 + m S(pX)$ forces $v_p(S) = 0$, making `root F m` a linear Hensel lift across all depths $p^k$.

## SOP-27 Peel Findings
1. **General positive ordered & Hankel specialization (`order_pos`, `orbit_lt`, `hankel_pos`):**
   - The base Lean file stated positive Hankel positivity in prose (`PART1_LEAN.md` item 8) without a named theorem.
   - Because $f_q(x) = q x (1 + x) \ge 2x > x$ on $\mathbb{Z}_{>0}$, every positive orbit is strictly increasing $0 < x < f_q(x) < f_q^{\circ 2}(x) < f_q^{\circ 3}(x)$, forcing $V > 0$, $B > 0$, $R > 0$, and hence `0 < hank D q x` unconditionally for all $q, x > 0$.
2. **Prime $p = 3$ wall check (`prime_three`, `allDepths_three`, `sharp_three`):**
   - No parity lifting wall exists at $p = 3$: $3 = 1 + 2(1)$ is odd, so `allDepths` applies directly with $m = 1$ ($r_{j+1} = r_j + R_{r_j}(3X)$) to all depths $3^k$.
   - The cubic jet wall ($k = 3$ vs $2 v_3(g) = 2$) is sharp in BOTH directions on $p = 3$ Hankel orbits, matching the $p = 5$ wall:
     - $(q, u_0) = (1, 12)$: $(v_3(B), v_3(D), v_3(L)) = (17, 19, 3)$ ($v_3(R) = 2 < 3 = v_3(L)$).
     - $(q, u_0) = (1, 48)$: $(v_3(B), v_3(D), v_3(L)) = (17, 20, 2)$ ($v_3(R) = 3 > 2 = v_3(L)$).
3. **Prime $p = 2$ parity wall discovered and completely resolved (`residual_even`, `two_adic_slope_mod32`, `two_adic_jet_boost`, `liftLawPow`, `allDepths_two`, `allDepths_two_quartic`, `sharp_two_nodes`):**
   - **Universal 2-divisibility:** $2 \mid R_q(a, b, c, d)$ holds identically on ALL of $\mathbb{Z}^5$ (not just even nodes!) via exact mod-2 reduction of the complete homogeneous polynomial terms.
   - **Exact slope wall & mod-32 cancellation:** On even nodes $(2a, 2b, 2c, 2d)$, the $16(a+b+c+d)$ contribution from $L_1 - L_0$ cancels mod $32$ with the quadratic jet term, giving $S(2X) \equiv 2 \pmod{32}$ (sharp mod $64$, attaining both $2$ and $34$). Hence $v_2(S) = 1$, which is the exact algebraic obstruction blocking unshifted `allDepths` at $p = 2$.
   - **Extra 2-adic jet factor:** On even nodes, $8 \mid R_q(2X) - L_q(2X)$ (one power of 2 beyond $g^2 = 4$), sharp at mod $16$ in both directions via $(q, a, b, c, d) = (3, 2, 2, 2, 4)$ ($v_2(R)=5, v_2(L)=3$) and $(3, 2, 2, 4, 4)$ ($v_2(R)=3, v_2(L)=6$).
   - **Shifted quartic-rate 2-adic lifting:** Peeling off the universal factor of $2$ via $R_q(2X) = 2 R^*_q(X)$ yields halved slope $S^* \equiv 1 \pmod{16}$, restoring exact shifted all-depth 2-adic lifting (`allDepths_two`) AND proving quartic-rate 4-bits-per-step convergence `2^(n + 1 + 4k) ∣ D_q(2X) ↔ 2^(4k) ∣ q - root Rhalf (-1) k` (`allDepths_two_quartic`).

## Remaining Frontier Walls
- Higher-order Casoratian/Hankel determinants ($m \ge 5$) of $f_q(x) = q x (1 + x)$ (where $R_q$ becomes nonlinear in $q$, requiring true Newton/Hensel lifting instead of affine lifting) and $q$-dependent Hankel curve lifting $X = X(q)$ remain open.
- **LPI174_ESCALATE: YES** — the universal 2-divisibility + mod-32 cancellation + quartic-rate shifted 2-adic lifting + general Hankel positivity genuinely elevate the base theorem, and the nonlinear $m = 5$ residual / Hankel curve lifting is a strong follow-up target.
