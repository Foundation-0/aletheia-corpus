We are solving an LPI-174 frontier optimization + formalization attack on the heterogeneous finite-product degree-2 variance-influence inequality (`Var(f)^2 <= C * B^2 * M`, where `|f(x)| <= B` and `Inf_i(f) <= M` for all coordinates `i`, arbitrary finite alphabets `A_i` and arbitrary marginals `p_i`).

Starting from PR #209 (`C_unres = (2*sqrt(3)*(1+sqrt(2)) + 24/25)^2 ~ 86.92`, `C_bin = (4*sqrt(3) + 24/25)^2 ~ 62.22`, Hilbert-cover zero-owner walls `69.9411` unrestricted and `48` binary), we have ALREADY proved THREE brand-new breakthroughs:

1. **Unrestricted Integrated Square-Switching (`U = 4` for ALL alphabets!):**
   For every state `x`, partition coordinates into disjoint sets `S_+(x) = {i : f(x) <= mu_i(x)}` and `S_-(x) = {i : f(x) > mu_i(x)}`, choose `y_i = argmax f(x^{i->a})` on `S_+` and `argmin` on `S_-`. The 4-point rational square-domain switching identity gives `sum_{S_+} (M_i - g_i) + sum_{S_-} (g_i + m_i) <= 8B` pointwise, and our 5-line Integrated Popoviciu-Span lemma `M(1-q) + m*q + 2*E_+ >= 2*sqrt(Var(g))` (via `E_+ <= m(1-q)`, `E_+ <= M*q`, `Var(g) <= (M+m)E_+`, AM-GM) gives `E_X[sum_i s_i(X)] <= 4B` for ALL unrestricted finite alphabets!
   -> Even with 4th-moment SOS (`alpha = sqrt(3), beta = 6/25`), this IMMEDIATELY shatters the `69.9411` unrestricted Hilbert-cover wall down to `C_unres = (4*sqrt(3) + 24/25)^2 ~ 62.2238 < 63`!

2. **Binary Directed Forest Owner Cover (`K_own^bin = 3*sqrt(3)/2 ~ 2.598` instead of `4`!):**
   When `|A_i| <= 2`, let `q_i = min(p_i(0), p_i(1)) <= 1/2`. Orient every edge `{i, j}` to the smaller `q_i`, so `w(i <- j) = Delta(i,j) * (1 - q_j) * sqrt(q_i(1-q_i)) <= (3*sqrt(3)/16) * Delta(i,j)`. The max-weight outgoing edges form a rooted forest `F = F_0 union F_1` (2 star-forests by depth parity), and our Star-Forest sign-averaging identity `E_{eps in {+-1}^H}[f(eps,+1) - f(eps,-1)] = (1/2) sum_{e in F_star} Delta(e) <= 2B` proves `sum_{e in F} Delta(e) <= 8B`, hence `sum_i c_i <= (3*sqrt(3)/2) * B`!
   -> Even with 4th-moment SOS (`alpha = sqrt(3), beta = 6/25`), Binary Q2 drops to exact rational `C_bin = (109*sqrt(3)/25)^2 = 35643/625 = 57.0288 < 58`!

3. **Exact Perfect-Square Rational Super-Heat Kernel `F_p(z, v)`:**
   For any integer `p >= 1`, `a = 1/(2p+1)`, `gam = p/(2(p+1))`, the rational kernel `F_p(z, v) = v^(p - gam) / (v + a ||z||^2)^p` satisfies the EXACT super-heat differential identity in any Hilbert space:
   `dF_p/dv - (1/2) D^2_rad F_p = [p / (2(p+1)(2p+1))] * (||z||^2 - v)^2 / (v + a ||z||^2)^(p+2) * v^(p - gam) >= 0`.
   Numerically, exact LP-dual 1-step bounds (`K_tel ~ 0.150` for `p=2`, `0.165` for `p=3`) give `C_unres ~ 54.17` and `C_bin ~ 45.34 < 48`!

We need to formalize our final results in **Pure-Init Lean 4.36.0** (`import Init` only, exact `Rat` algebra, zero calculus, zero Mathlib). Please use Python to co-optimize and answer TWO razor-sharp questions in under 5 minutes:

**Q1 (Short pure-algebra shifted-Hilbert `t <= alpha*u + beta*c` beating `alpha = sqrt(3)`):**
Can you give an EXPLICIT, SHORT, 100% PURELY ALGEBRAIC (no calculus, no `exp`, provable by rational SOS / polynomial identities) proof of a shifted-Hilbert inequality `t <= alpha*u + beta*c` for `Z = v_0 + sum_{j in J} W_j` (`E[W_j] = 0`, `||W_j|| <= c`, `t^2 = a^2 + s`, `u = E[||Z||]`) that strictly beats `(4*alpha + 4*beta)^2 < 62.09` (ideally `< 58` or `< 55`) and `(4*alpha + (3*sqrt(3)/2)*beta)^2 < 56.9` (ideally `< 50` or `< 48`)?
Specifically:
(a) Can we prove the 1-step super-heat bound for `F_2` or `F_3` (or `F_1`) using a simple explicit rational dual parabola `c0 + c1*x + c2*x^2 >= (1 + a(r+x)^2)^(-p)` with small constant `K`, OR
(b) Is there an even simpler purely algebraic moment/Bellman inequality (e.g., 2nd+4th+6th moment, or a single rational test function `phi(||Z||) = ||Z||^2 / (||Z||^2 + lam^2)` with 1-step algebraic induction) that beats `alpha = sqrt(3)`?

**Q2 (Tightening Forest / Owner Cover / SOS):**
(a) For the binary forest `F`, can `sum_{e in F} Delta(e) <= 8B` be sharpened (e.g. to `6B`? Note frustrated `C_4` has path `P_3` achieving `6B`, so `6B` would be tight if true!), OR can the unrestricted owner cover `sum c_i <= 4B` be sharpened below `4B`?
(b) What is the sharpest low-height exact rational coupled SOS certificate for `t <= alpha*u + beta*c` from `Q(theta, x) = 3 - 2*theta^4 + 4*theta(1-theta^2)x + (1-theta^2)x^2` (even improving `beta = 6/25 = 0.24` to `beta = 239/1000` or `beta < 0.2385` for our `62.22 -> 62.10` and `57.0288 -> 56.95` fallbacks)?

Return exact rational formulas, verified Python scripts/numbers, and explicit algebraic SOS certificates!
