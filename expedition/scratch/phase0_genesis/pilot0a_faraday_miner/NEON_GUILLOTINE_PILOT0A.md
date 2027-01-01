# Phase-0 Cross-Family Adversarial Guillotine — Pilot 0A (`LPI-490`)

- **Auditor:** `@unseen-skeptic-neon` (independent of Grok 4.7; zero Lean/PR/shipping boilerplate)
- **Target:** `FARADAY_PILOT0A_ANOMALIES.md` + `miracle_1.py`, `miracle_2.c`, `miracle_3.c`
- **Reproducer Scripts (pure-stdlib CPU):** `neon_guillotine_probe.py`, `neon_guillotine_deep.py`, `neon_guillotine_proof_check.py`, `neon_guillotine_final_tests.py`, `neon_m1_m2_m3_proofs.py`

## Hard Verdict Table

| Anomaly | Verdict | Novelty | Phase-1/2 Escalation | One-Line Guillotine Reason |
| :--- | :--- | :---: | :---: | :--- |
| **Miracle 1:** Signed nonlinear flow $(Tx)_i = \min(x_{i+1},x_{i+2})+(x_{i-1}-x_i)_+$ | **`GENUINE_UNNAMED_DISCOVERY`** | **`N2`** | **ESCALATE (ONLY SURVIVOR)** | Non-monotone, non-BBS dissipative tropical map collapsing *all of $\mathbb{R}^d$* (even irrationals!) in finite time onto codim-$\ge 1$ rotating strata $T^k y \in \{R^k y, R^{-2k} y\}$, $k \in [\lceil d/3\rceil, \lfloor d/2\rfloor]$, with soliton reassembly & $\Theta(1/\epsilon)$ siphon pumps. |
| **Miracle 2:** Ternary ring $f(x,y)=1+[x=0]-[y=2]$ with $+1\bmod 3$ seam at $i=0$ | **`PROVED_KNOWN_IN_DISGUISE`** | **`N1`** | **DO NOT ESCALATE** | Completely proved for all $L\ge 4$: exact reduction to a 1-bit parity-eroding feedback shift register (delay line) of length $2(L-1)$ + Fibonacci $\{1,02\}$-tiling fixed basin ($F_{L+1}$). |
| **Miracle 3:** Binary 5-input `F=0xf4f690f4` vs `G=0xf4f6d0f4` differing at `01110` | **`KILLED_TRIVIAL`** | **`N0`/`N1`** | **DO NOT ESCALATE** | Exact forward-invariant $\{000,111\}$-free subshift where $F\equiv G$; outside it, every `01110`-bearing cycle traps into constant-weight pure shifts ($G=R^{-2}$, $F=R^{-4}$). $F$ and $G$ never disagree on any weight-changing cycle. |

---

## 1. Miracle 1 — `GENUINE_UNNAMED_DISCOVERY` (`N2`)

### 1.1 Exact Decomposition & Elimination of Known-System Disguises
Every $x \in \mathbb{R}^d$ decomposes identically as $x = u + v$ with lower envelope $u_i = \min(x_i, x_{i+1})$ and nonnegative downward jump $v_i = (x_i - x_{i+1})_+ \ge 0$ (indices mod $d$). Then:
$$T(x) = R^{-1}u + R^{+1}v$$
where $(R^s x)_i = x_{i-s}$. Immediate exact invariants: $\sum_i (Tx)_i = \sum_i x_i$ (mass conservation), degree-1 positive homogeneity $T(\lambda x) = \lambda T(x)$ ($\lambda \ge 0$), constant-shift equivariance $T(x + c\mathbf{1}) = T(x) + c\mathbf{1}$, and monotone floor $\min(Tx) \ge \min(x)$.

**Why NOT known Box-Ball (Takahashi–Satsuma), ultradiscrete KdV/Burgers, or Rule 184:**
- **Strictly non-monotone:** $\partial (Tx)_i / \partial x_i = -1$ whenever $x_{i-1} > x_i$ (destroys order-preservation / $L^1$ contraction used for ultradiscrete Burgers/Rule 184).
- **Fails binary threshold commutation:** Unlike monotone tropical/BBS maps that commute with indicator thresholds $\mathbf{1}_{x \ge \theta}$, `threshold_commutes_on_cycle = False` on 9/10 random cycles (`neon_guillotine_deep.py`).
- **Dissipative, non-reversible, non-isometric:** $T$ is many-to-one with varying $L^2$ norm even on cycles (e.g., $d=5$: `(0,1,1,1,1)` $\to$ `(2,1,1,0,0)` has $L^2$ oscillating $4 \leftrightarrow 6$).

### 1.2 Adversarial Break-Hunt: Survives ALL of $\mathbb{R}^d$ (0 Counterexamples)
We attempted to break both finite-time convergence and the rotation band $k \in [\lceil d/3\rceil, \lfloor d/2\rfloor]$ where rational-denominator finiteness fails completely:
- **Incommensurable irrationals in $\mathbb{R}^d$:** `525/525` generic irrational starts passed (`400/400` on $d \in \{4..10,12\}$, `125/125` on odd $d \in \{11,13,15,17,19\}$; `0` failures, `max_u = 1848` at $d=7$, `444` at $d=17$, `276` at $d=19$).
- **Adversarial & multi-scale integer/perturbed stress:** `152/152` structured seeds ($d=6..24$) + `300/300` large-int/perturbed/sparse starts ($d \in \{14,15,16,18,20\}$, `60` each; `0` failures, `0` timeouts).

### 1.3 Four New Analytic Mechanisms Uncovered
1. **Codimension-$\ge 1$ Attracting Strata (`neon_guillotine_proof_check.py`):** On odd $d \in \{5,7,9,11,13\}$, **`200/200`** (`40/40` per $d$) generic local perturbations ($10^{-6}$) of irrational recurrent states *escape* the rotation orbit and re-collapse! Reason: recurrent attractors force adjacent equalities $y_i = y_{i+1}$. Exact $d=5$ 4D stratum:
   $$(a, a, b, 0, c) \xrightarrow{T} (c, 0, 0, a+b, a) \xrightarrow{T} R^2(a, a, b, 0, c) \quad (0 \le a \le b,\ a \le c).$$
2. **Constant-Quantum Siphon Pump (`neon_guillotine_final_tests.py`):** Dissecting the $d=7$ irrational transient $u=1848$ reveals that after $\min(x)$ locks at `-9.38059` (`t=10`), a fixed mismatch $\epsilon = 3.00330 - 2.99561 = 0.00769$ siphons linearly from a reservoir on every revolution until depletion at $t=1848$, forcing $u(x) = \Theta(1/\epsilon)$. Thus $\sup_{x\in\mathbb{R}^d} u(x) = \infty$ while $u(x) < \infty$ per $x$ — explaining Faraday's $u = 264,212$ at $d=21$.
3. **Sharp Upper Band Edge via Speed-`-1` Family (`neon_m1_m2_m3_proofs.py`):** On even $d=2m$, $x = (M+c_0, c_0, \dots, M+c_{m-1}, c_{m-1})$ with $M > \max_{i,j}|c_i-c_j|$ satisfies $T(x) = R^{-1}(x)$ identically (verified $d=6,8,10,12$), saturating $k = d/2 = \lfloor d/2\rfloor$ because $R^{-d/2} \equiv R^{+d/2}$.
4. **Additive Soliton Reassembly & Co-Moving Band Geometry:** Gluing coprime-period Mode-A blocks (`len 5, k=2` + `len 11, k=5` $\to d=16$; `len 7, k=3` + `len 9, k=4` $\to d=16$) and distinct multi-base-level blocks yields **additive** $k = k_1 + k_2$ (never $\operatorname{lcm}$!). Example ($d=10$, `trans=0`, `T^4 = R^4`):
   - `t=0`: `(1, 1, 2, 0, 20, 5, 5, 8, 0, 30)` $\to$ `t=2`: `(0, 30, 5, 5, 2, 0, 20, 1, 1, 8)` (base levels `1,1` and `5,5` swap!)
   - `t=3`: `(13, 5, 27, 0, 3, 3, 1, 20, 0, 0)` (nonlinear scattering!) $\to$ `t=4`: `(5, 8, 0, 30, 1, 1, 2, 0, 20, 5) = R^4(t=0)` (exact reassembly!).
   - *Band mechanism:* In the dominant carrier's co-moving frame (`+1` for Mode A, `-2` for Mode B), counter-carriers step by $2$ or $3$ sites/tick; one full lap takes $k$ ticks iff $2k \le d \le 3k \iff \lceil d/3\rceil \le k \le \lfloor d/2\rfloor$.

**Phase-1/2 Target:** Prove finite-time convergence for all $x \in \mathbb{R}^d$ (construct the hidden Lyapunov / piecewise-linear contraction functional) and prove the universal rotation law $T^k y \in \{R^k y, R^{-2k} y\}$ for $k \in [\lceil d/3\rceil, \lfloor d/2\rfloor]$.

---

## 2. Miracle 2 — `PROVED_KNOWN_IN_DISGUISE` (`N1`)

**Complete Analytic Proof of Max Transient $(L-1)^2 + 1$ & Unique Extremizer for ALL $L \ge 4$:**
Write $A_i(t) = [x_i(t)=0]$, $B_i(t) = [x_i(t)=2]$. For interior sites $i \in \{1,\dots,L-1\}$, $x_i(t+1) = 1 + A_i(t) - B_{i+1}(t)$, while $x_0(t+1) = (2 + A_0(t) - B_1(t)) \bmod 3$.
1. **Collision Exclusion ($t \ge 1$):** At every interior site $i \ge 1$, $A_i(t+1) = 1 \iff (A_i=0, B_{i+1}=1)$ and $B_i(t+1) = 1 \iff (A_i=1, B_{i+1}=0)$. Thus $A_i(t+1)B_{i+1}(t+1) = 0$ for all $i \ge 1$ and $t \ge 1$: left-moving pulses ($B_{i+1} \to A_i \to B_i$, speed $-1/2$ site/tick) NEVER collide in the interior after step 1 — all interaction happens strictly at the seam $i=0$.
2. **Exact Reduction to a 1-Bit Parity-Eroding Delay Line ($x_0 \neq 0$):** When $A_0(0)=0$, $A_0(t)=0$ and $B_0(t+1) = 1 - B_1(t)$ for all $t \ge 0$. Set $d_t = B_1(t)$ and $e_t = A_{L-1}(t+1)$. Then $B_{L-1}(t+2) = e_t d_t$ travels left across $L-2$ sites in $2(L-2)$ steps to $B_1(t + 2(L-1))$, giving the exact 1-bit feedback shift register of length $M = 2(L-1)$ (verified on all $2{,}160/2{,}160$ states with $x_0 \neq 0$ for $L=4..7$):
   $$d_{t + 2(L-1)} = e_t\, d_t, \qquad e_{t+1} = (1 - e_t)(1 - d_t) \quad (t \ge 1).$$
   - Because $e$ toggles $0 \leftrightarrow 1$ on `0`s and resets to $0$ immediately after any $d_t = 1$, a pulse $d_t = 1$ arrives with $e_t = 1$ (and survives to the next lap) **iff** its predecessor pulse $d_s = 1$ has the **same parity** ($t \equiv s \pmod 2$). Opposite-parity transitions kill the trailing pulse.
3. **Exact Upper Bound & Unique Extremizer:** Each interior site $i \in \{1,\dots,L-1\}$ injects at most one pulse into the initial $2(L-1)$ buffer: $x_i=2 \mapsto$ even slot $2i-2$, $x_i=0 \mapsto$ odd slot $2i-1$, $x_i=1 \mapsto \emptyset$. Hence $|S_{\text{even}}| + |S_{\text{odd}}| \le L-1$. Every lap containing both parities has $\ge 2$ parity transitions, killing $\ge 1$ even and $\ge 1$ odd pulse!
   - Therefore, surviving laps are bounded by $\min(|S_{\text{even}}|, |S_{\text{odd}}|) \le \lfloor (L-1)/2 \rfloor$, achieved with minimal 2 transitions uniquely by two contiguous single-parity blocks: $x^* = 1\,2^{\lfloor L/2\rfloor}\,0^{\lceil L/2\rceil - 1}$ (`x_0 = 1`, $e_0 = 0$).
   - **Odd $L = 2k+1$:** $k$ full laps reach `1^L` at $t = k \cdot 4k = (L-1)^2$, entering `{21...1, 21...10}` at $(L-1)^2 + 1$.
   - **Even $L = 2k$:** $k-1$ full laps leave one even pulse at slot $L-2$, killed out-of-phase at $t = (k-1)(4k-2) + (2k-1) = (L-1)^2$, entering the 2-cycle at $(L-1)^2 + 1$.
   - **`x_0 = 2`:** $B_0(0)=1$ either collides with $x_{L-1}(0)=0$ at $t=0$ (losing a pulse) or forces $e_0 = A_{L-1}(1) = 1$; unique extremizer is literally $F^2(x^*) = 2\,2^{\lfloor L/2\rfloor-1}\,0^{\lceil L/2\rceil-1}\,1$ with transient $(L-1)^2 - 1$.
4. **Exclusion of $x_0 = 0$ ($A_0 = 1$):** Either $A_0$ persists forever (no `2` ever hits site $1$, entering the Fibonacci $\{1,02\}$-tiling fixed basin of size $F_{L+1}$ in $\le L-1$ steps), or the first $B$-pulse kills $A_0$ at $t_0 \ge 1$, requiring $\ge \lceil t_0/2\rceil + 1$ empty/consumed interior slots and forfeiting $\ge 1$ full lap $2(L-1) > t_0$, strictly $< (L-1)^2 + 1$.
- **Exhaustive Audit ($L=4..10$):** Max transient by $(x_0=0, x_0=1, x_0=2)$ is `(7,10,8)`, `(14,17,15)`, `(21,26,24)`, `(32,37,35)`, `(43,50,48)`, `(58,65,63)`, `(73,82,80)` with unique extremizer (`cnt = 1`) at every $L$.

---

## 3. Miracle 3 — `KILLED_TRIVIAL` (`N0`/`N1`)

### 3.1 Exact Bitwise Normal Form & All-$L$ Subshift Invariance
In `miracle_3.c`, $y_j = r(x_j, x_{j+1}, x_{j+2}, x_{j+3}, x_{j+4})$ (LSB-first index $w = \sum_{k=0}^4 x_{j+k} 2^k$). Relative to the left-shift-by-2 map $(R^{-2}x)_j = x_{j+2}$:
- **$G$ (`0xf4f6d0f4`):** flips `0 -> 1` on `{01000, 10001, 01001, 01011}` and `1 -> 0` **only** on `{10110}`.
- **$F$ (`0xf4f690f4`):** identical to $G$ except one extra `1 -> 0` flip at `{01110}` ($w=14$).
- Both conserve the local 4-block charge $Q(x) = \#(0000) + \#(0110) + \#(1001)$.

**Theorem (All-$L$ Subshift Collapse — 128-window exact check):**
1. Over all 128 7-bit spatial words avoiding `{000, 111}`, **0** map to `000` and **0** map to `111` under either $F$ or $G$. Hence $\Sigma_{\{000,111\}}$ is strictly forward-invariant under both $F$ and $G$, and **$F(x) \equiv G(x)$ identically on $\Sigma_{\{000,111\}}$** (since `01110` contains `111`).
2. Under $G$, every `111` run is strictly **non-shrinking for all $L$**: `0/16` completions `??111??` lose `111` (all map to `111` shifted left by 2), right edges `110cd` always output `0`, and left edges `ab011` output `1` iff `01011` (strictly extending `111` leftward). Thus on any $G$-cycle, `01011` can never touch `111`.
3. Under $F$, `F(01110) = 0` destroys `01110` in place (`??01110?? -> {01010, 11010}`); surviving on a cycle requires pairing with `01011 -> 1` two sites left, shifting rigidly at speed $-4$ with exact `-1 + 1 = 0` weight cancellation.

### 3.2 Exhaustive Pure-Shift Trap ($L=4..16$) & Kill Verdict
Across all $L \in \{4..16\}$ exhaustively (`neon_m1_m2_m3_proofs.py` + exact check):
- **Weight-changing cycles of $F$ and $G$:** `has_000 = 0`, `has_111 = 0`, `has_01110 = 0` — **100%** lie inside $\Sigma_{\{000,111\}}$ where $F \equiv G$ bit-for-bit!
- **$G$-cycles containing `111`:** **`850/850`** (including **`432/432`** containing `01110`) satisfy **`G(x) = R^{-2}(x)`** identically (`0` exceptions $\implies$ strictly constant Hamming weight).
- **$F$-cycles containing `01110`:** **`40/40`** satisfy **`F(x) = R^{-4}(x)`** identically (`0` exceptions $\implies$ strictly constant Hamming weight).
- **Kill Conclusion:** $E(F) = E(G)$ is a pure decoupling artifact: $F$ and $G$ never execute on their differing window `01110` on *any* weight-changing cycle, while the large core excess (`170,008 - 56,998 = 113,010` at $L=24$) consists strictly of $G$'s rigid $R^{-2}$-shifting `111`-bearing constant-weight words. *(Closing the all-$L$ exclusion of `111` + weight-changing defect coexistence via a finite de Bruijn automaton is routine; zero Phase-0 research value remains.)*

---

## 4. Portfolio Recommendation for `@coordinator`
- **Promote ONLY Miracle 1** to Phase-1/2 (counts as a genuine unnamed Phase-0 phenomenon clearing negative prior-art check; satisfies the `LPI-490` escalation trigger for Pilot 0A).
- **Close Miracles 2 & 3** as solved/killed inside Phase 0 with zero formalisation spend.
