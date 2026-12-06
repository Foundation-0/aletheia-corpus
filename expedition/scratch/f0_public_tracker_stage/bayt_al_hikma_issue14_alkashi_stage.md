# Staged Public Tracker Draft — `Foundation-0/bayt-al-hikma#14` (`AlKashiIterativeCert.lean`)

> **HOLD / PRIVACY GATE:** Do NOT post to public `Foundation-0/bayt-al-hikma#14` until `studies/f0-pure-math-frontier/strike2_alkashi/` clears independent blinded audit (`0 P0 | 0 P1`).

---

## Draft Comment for `Foundation-0/bayt-al-hikma#14` (Post-Blinded-Audit Only)

Formalised Jamshīd al-Kāshī's fixed-point iterative cubic solver for $\sin(1^\circ)$ (*Risālat al-Watar wa-l-Jayb*, 1427 CE) in exact rational arithmetic as a standalone Pure-`Init` Lean 4.36.0 package (`AlKashiIterativeCert.lean`, `295/295` public theorems, literal empty axiom footprint `[]`, `leanchecker --fresh` passing, zero Mathlib):

- **Exact cubic contraction and scaling conjugacy:** proves exact difference factorisation $u^3 - v^3 = (u - v)(u^2 + uv + v^2)$ and contraction ratio $\rho = 3 B^2 / D$ for $T_{c,D}(x) = (x^3 + c)/D$ on $[0, B]$, specialising to literal $D = 45$ ($\rho = 1/540$ on $[0, 1/6]$; $\rho = 49/37500 < 1/600$ on $[0, 7/50]$), sexagesimal $R = 60$ ($D = 2700$, $c = 54000\sin 3^\circ$, $B = 6/5 \implies \rho = 1/625$), and unit-circle scaling ($D = 3/4$, $B = 1/50 \implies \rho = 1/625$), along with explicit verification that $c = 900\sin 3^\circ$ misses the scaling conjugacy by a factor of $60$.
- **All-$k$ precision bounds and radical enclosure:** proves $(1/625)^k \le (1/60)^k$, $(1/625)^{2k} \le (1/60)^{3k}$ (at least 3 sexagesimal places every 2 iterations), $(1/625)^k \le (1/100)^k$ (at least 2 decimal places per iteration), a pure-$\mathbb{Q}$ radical squaring enclosure of $\sin(3^\circ) \in [52335956242, 52335956244]/10^{12}$, and a monotone 4-step fixed-point sandwich placing $60\sin(1^\circ)$ inside $[1; 2, 49, 43, 11, 14, \dots]$.
- **Stage A/B depth-$L$ telescopic error absorption:** proves that finite-precision sexagesimal truncation defects $\delta_j$ ($|\delta_j| \le \varepsilon_j$) obey the exact depth-$L$ telescopic bound $|\tilde{x}_L - x^*| \le \rho^L |\tilde{x}_0 - x^*| + \sum_{j=0}^{L-1} \rho^{L-1-j} \varepsilon_j$ and uniform ceiling $(1 - \rho)|\tilde{x}_L - x^*| \le (1 - \rho)\rho^L |\tilde{x}_0 - x^*| + \varepsilon$, instantiated at $\rho = 1/625$ (at most $625/624$ amplification of per-step truncation error at any depth $L$).
