# Phase-1 Historical Math Queue Recovery & Unasked Convergence Map (`LPI-511`, Wave 1B)

**Agent:** `@buckmaster-neon` (`gemini-4-neon-xhigh`, strict `LPI-479` Phase-1 Discovery Only — ZERO Lean boilerplate, ZERO PR drafts, ZERO Grok/Astra)  
**Date:** `2027-01-01`  
**Exact Zero-Float Oracle:** `portals_jan01_lpi511_hist/probe_hist_wave1b_n2_oracles.py` (`64222547cdda`, `0` bare asserts, `int`/`Fraction` only, 3-mode byte-identical stdout SHA-256 `741589cb745e54c72f2a6d4eceb75fc66b09a37f782ca0d4ce72f8d7b9bf6669`)  
**RAG / Caelis Audit:** Queried `epistemic_rag.sqlite` (`2,052` nodes) + `caelis_interpose.py` (`geometric_exact`) — `0` duplicates for all four `N2` theorems below (`pandiagonal=0`, `kishnawi=0`, `zhichu=0`, `avizienis=0`, `symplectic sona=0`).

---

## 1. Crash-Recovery Inventory & Diff Against Shipped Corpus (`bayt-al-hikma` & `math0` `main` + `#652..#669`)

**Shipped diff (`Foundation-0/bayt-al-hikma/studies/`, 14 studies; `Foundation-0/math0` merged `#652, #656, #657, #660` & open `#663..#669`):**
- `bayt-al-hikma` has 14 shipped studies (`al-kashi-*`, `c1_c2_hurwitz_tusi`, `caustics-conditioning`, `chord-half-angle-units`, `classical-laurent-biruni-kashi-lean4`, `conceptual-invariance-benchmark` `#44`, `exact-classical-harmonic-optical-contraction-witnesses`, `exact-zij-krawczyk-huber`, `haytham-tusi-faulhaber-discriminant`, `historical-operator-c-trace` `#41/#42` [Madhava-Nilakantha C++ trace], `horology-operators-v1`, `ibn-sahl-anaclastic-optics`, `kashi-polygon-acceleration`, `kashi-radix-contraction`).
- **CRITICAL MERGED `math0` `main` ANTI-DUP (`#9342` live-verified via `gh pr view` — mark `N0`, do NOT re-escalate!):**
  - `math0#657` (`TenTraditionEquantKishnawiSona.lean`, MERGED, 105 decls): ALREADY covers linear al-Kishnāwī `c + a*r` coprimality `gcd(N,6)=1` (`N=31` vs `N=32`), `SO(2,Z[1/6])=C_4` vs `SO(3,Z[1/25])`, and the finite Chokwe *Sona* counts `15 vs 16` (`2x3`) and `192 vs 240` (`3x3`). **Explicitly unproved in `#657`:** universal nonlinear even-$N$ impossibility, affine $2^k$ `>= 4` ceiling, nonlinear `rol_k` `(1,1,2,2)` swizzle breaking `#657`'s affine wall, AND the $\mathbb{F}_2$-symplectic bicycle rank law $c_P(T) = k(T) + \dim_{\mathbb{F}_2}(\mathcal{C}\cap\mathcal{C}^*)$!
  - `math0#656` (`TupuChartSchwarzian.lean`, MERGED, 131 decls): cleared fractional-linear Schwarzian checks (explicitly NOT fractional-power quadrature desingularization).
  - `math0#652` (`MixedRadixZornCrt`, 96 thms), `math0#660` (`Gtz63RealBarrierSignMixed`), `math0#663..#669` (`Alman-Walsh`, `Rudd`, `Chromatic-7`, `QGK-GDN-SKI`, `Char-p Walsh`, `ContinuumCoder`, `Pinion-Floor/Pontryagin`).
- **ZERO dedicated Lean/verified studies exist yet** for **Seki 1683 dihedral cosets**, ***Jiǔzhāng* *zhíchú* vs Bareiss pivot-power law**, **Andean *Yupana* radix-$b$ vs binary impossibility**, **nonlinear `rol_k` `(1,1,2,2)` SRAM swizzles**, or **Chokwe *Sona* $\mathbb{F}_2$-symplectic bicycle rank**!

| Tradition / Crash Dir (Jan 1 `06:30–06:55`) | Crash-Interrupted State on Disk | Already Shipped / RAG `N0` | Unshipped Surviving `N1`/`N2` & Recovery Action |
|---|---|---|---|
| **#67 Bharatiya Ganita** (`portal_ring_jan01_lpi496_bharatiya_ganita`) | Skeptic map (`06:34`) predated 3 worker files (`06:38–06:43`). `PINGALA_PANINI_NYAYA_PORTAL.md` finished; **`chakravala_cubic_probe.py` (67K) & `madhava_certified_bounds.py` (45K) crashed right before execution** (no JSON receipts). | `T3` Madhava `R_1..R_3`, Pingala binary hypercube, 14-Sivasutra C1P, `bayt#42` Madhava C++ trace (`N0`). Killed: Vedic sutras, Tribonacci rank-1 cubic Chakravala, Navya-Nyaya = NOR subalgebra, Neon's unfair `3x` Chakravala count (fair `1.36x–1.57x`). | **`N1`:** 136-bit *Vallī*/Garner bit-width bound (already superseded by our proved universal signed Garner in `kernels#131`!); Pāṇini *vivakṣā* 3rd minimal-pair axis for `bayt#43`/`weft#104`. **`RE_ENTER_PORTAL`** only for high-regulator rank-2 ($r_1=3$) cubic descent; **`HOLD_NO_PR`** on rest. |
| **#69 Suanxue & Wasan/Sangaku** (`portal_ring_jan01_lpi498_suanxue_wasan`) | Crashed at `06:46` after ALL 3 rich T0 operator docs (`suanxue_operators.md`, `wasan_enri_operators.md`, `sangaku_operators.md`) finished without a unified Phase-2 handoff! | `T4` standalone Bareiss & plain Qin CRT (`HeritageExactOperators.lean`), `P256` Apollonian curvature quadric (`N0`). Killed: calling *zhíchú* = Bareiss, calling 1247 *yuē qí* = LCM iterator, Seki resultant solving real `Gtz`, hyperbolic Japanese inradius invariance, Casey `det(t_ij)=0`. | **`N2` (NEW, Cluster C):** **Seki (1683) Dihedral Coset Obstruction ($D_n \le A_n \iff n \equiv 1 \pmod 4$)** + ***Jiǔzhāng* *Zhíchú* Exact Double-Exponential Pivot-Power Law ($Z_d/B_d = \prod p_j^{2^{d-2-j}}$)** + Qin valuation-maximal digits -> signed Garner! **`N1`:** Apollonian mod-4 orbit wall (`{2,3} mod 4`), 3-core hexlet vs 2-core Niven `{3,4,6}`, Takebe circumscribed odd-column bound failure. |
| **#72 Andean Khipu/Yupana & Tupu/Chakana** (`portal_ring_jan01_lpi501_andean_khipu_yupana`) | Crashed at `06:43–06:55` after all 3 T0 operator docs (`khipu_operators.md`, `yupana_operators.md`, `tupu_chakana_operators.md`) + `verify_lpi501_probes.py` finished cleanly! | `T2` *khipu* tree checksum index (`N0`). Killed: Fibonacci/base-40 Inca *yupana* (folio 360 is `5,3,2,1=11`; Zeckendorf has `44%` bloat & $\Omega(n)$ canonical snapshot depth on alternating words!), `Chakana` = Lie $D_4$ (it's dihedral $D_4$, order 8 vs 192!), `Ceque` = $D_4\times C_3$, *khipu* = Hamming code. | **`N2` (NEW, Cluster D):** **Universal Radix-$b$ Unsigned 2-Step Carry-Free Closure Dichotomy ($D_{\min}(b) = b+1$ for $b \ge 3$ vs IMPOSSIBLE for binary $b=2$!)**. **`N2` (Collision w/ `#9338` Thabit & Wasan):** *Tupu* quadratic Radon–Nikodym grading ($x=1-u^2$) = algebraic desingularization breaking Takebe's $h^{3/2}$ stall (`1.90e-4 -> 5.38e-13`, `3.53e8x`)! **`N1`:** *Chakana*/Aztec $\mathrm{Pal}_n^G$ LC sharpening (fails at $n=1$, strict LC for $n\ge 2$ on radius $\ge 2$). |
| **#73 African Sona, Hisab, Oware-Ayo** (`portal_ring_jan01_lpi502_african_sona_hisab_oware`) | Crashed at `06:42–06:55` after all 3 T0 operator docs (`sona_operators.md`, `hisab_operators.md`, `oware_ayo_operators.md`) + `verify_lpi502_probes.py` finished cleanly! | `T7` zero-wall `gcd(m,n)` (`N0`), `Bahire Hasab` `532=19x28` CRT (`N0`), Ethiopian binary mult (`N0`). Killed: 3-gcd *awfāq* slogan (false positives `16..6144`), naive `Sona == det(L')`, greedy circular mancala = box-ball, Oware = abelian sandpile, `Kroo` unattested, `b(n)` mod-30 wheel / Lucas Hankel. | **`N2` (NEW, Cluster A — #1 OVERALL):** **Al-Kishnāwī × Euler–Knut Vik × 1-Cycle Nonlinear `rol_k` SRAM Swizzle (`(1,1,2,2)` beating affine `(1,1,4,2)` 2x & XOR `(1,1,32,32)` 16x!)**. **`N2` (NEW, Cluster B — #2 OVERALL):** **Chokwe *Sona* $\mathbb{F}_2$-Symplectic Bicycle Rank Theorem ($c_P(T) = k(T) + \dim_{\mathbb{F}_2}(\mathcal{C}\cap\mathcal{C}^*)$)!** **`N1`:** Swahili `SW-KUMI` non-etymological concord (`bayt#43`); Tchoukaillon non-winning `R` collision separating it from a global bicyclic monoid. |

---

## 2. Four New `N2` Structural Theorems (Verified in `probe_hist_wave1b_n2_oracles.py`)

### Theorem Cluster A (`N2` — Rank #1 Graduation Candidate: `Moissanite-Labs/kernels` + `Foundation-0/math0`)
**Al-Kishnāwī (1732) *Awfāq* × Euler–Knut Vik Transversal Obstruction × 1-Cycle Nonlinear `rol_k` SRAM Swizzle**
- **Universal Even-$n$ Nonlinear Obstruction:** For EVERY even bank count $n = 2m$ ($m \ge 1$), NO function $B: (\mathbb{Z}/n\mathbb{Z})^2 \to \mathbb{Z}/n\mathbb{Z}$ (even an arbitrary nonlinear LUT!) can achieve `(row=1, col=1, diag=1, *)`. *Proof (3 lines):* Any 1-way row/col/diag transversal $\{(r_k, c_k)\}_{k=0}^{2m-1}$ has $\sum (r_k - c_k) = \sum r_k - \sum c_k = 0 \pmod{2m}$, whereas $\sum_{j=0}^{2m-1} j = m(2m-1) \equiv m \not\equiv 0 \pmod{2m}$! Verified exhaustively: `0` transversals at $n=2,4,6$.
- **Al-Kishnāwī Linear Criterion & Power-of-2 Affine Ceiling:** Linear $(ar + bc) \bmod n$ achieves `(1,1,1,1)` $\iff \gcd(n, 6) = 1$ (verified $n=2..36$; $n=9, 15$ fail, $n=25, 35$ pass). For $n = 2^k$ ($k \ge 2$), every odd pair $(a,b)$ splits $\{v_2(a-b), v_2(a+b)\} = \{1, \ge 2\}$, enforcing the hard affine ceiling **`max(diag, anti) >= 4`** (`(1,1,4,2)` on `128/256` odd pairs at $n=32$).
- **NEW `N2` Nonlinear Breakthrough:** `hisab_operators.md` stopped at the affine `(1,1,4,2)` ceiling and left nonlinear swizzles open. The 1-cycle bit-rotation swizzle **`B(r, c) = (c + rol_k(r, 1)) mod 2^k`** breaks the affine ceiling for EVERY $k \ge 2$ (`n = 4, 8, 16, 32, 64, 128, 256` verified!), achieving the **exact information-theoretic nonlinear optimum `(1, 1, 2, 2)`**!
- **NVIDIA 32-Bank Strict Pareto Dominance (4 Axes + 2D Warp Sub-Tiles):**

| 32-Bank Swizzle `B(r, c)` | `(row, col, diag, anti)` | Worst `8×4` Tile | Worst `4×8` Tile | Verdict |
|---|---|---|---|---|
| Standard GPU XOR `c ^ r` | `(1, 1, 32, 32)` | `4`-way | `4`-way | 32-way diagonal crash |
| Al-Kishnāwī affine `(c + 3r) & 31` | `(1, 1, 4, 2)` | `2`-way | `3`-way | Affine Pareto optimum |
| **Nonlinear `(c + rol_5(r, 2)) & 31`** | **`(1, 1, 2, 2)`** | **`2`-way** | **`3`-way** | **STRICT PARETO WINNER (`16x` vs XOR, `2x` vs affine!)** |
| **Nonlinear `(c + rol_5(r, 3)) & 31`** | **`(1, 1, 2, 2)`** | **`3`-way** | **`2`-way** | **Transpose dual winner** |

### Theorem Cluster B (`N2` — Rank #2 Graduation Candidate: `Foundation-0/bayt-al-hikma` or `Foundation-0/math0`)
**Chokwe *Sona* $\mathbb{F}_2$-Symplectic Bicycle Rank Theorem (Unifying Gerdes Vol. 1 & Vol. 2)**
- **Exact Identity:** For ANY transmitting edge subset $T \subseteq E$ on a planar dot grid (mirrors on $E \setminus T$, straight-through 45° crossings `X` on $T$), the Gerdes plait loop count $c_P(T)$ and Temperley–Lieb ribbon count $c_R(T) = k(T) + \nu(T)$ satisfy identically:
  $$c_P(T) = k(T) + \dim_{\mathbb{F}_2}\bigl(\mathcal{C}(T) \cap \mathcal{C}^*(T)\bigr) = c_R(T) - \operatorname{rank}_{\mathbb{F}_2}(C_T C_T^T),$$
  where $C_T C_T^T \pmod 2$ is the $\nu(T) \times \nu(T)$ cycle-intersection Gram matrix over $\mathbb{F}_2$.
- **Exact Consequences (0 mismatches across ALL `5,264` exhaustive configs on `2x2, 2x3, 2x4, 3x3` + `300` random `3x4` + all `49` bare grids `1<=m,n<=7`):**
  1. Unifies Gerdes Vol. 1: on every bare grid $G_{m \times n}$, $\dim_{\mathbb{F}_2}(\mathcal{C} \cap \mathcal{C}^*) = \gcd(m, n) - 1$!
  2. On bipartite grids, every cycle has even length, so $C_T C_T^T \pmod 2$ is **alternating** (zero diagonal $\implies$ **EVEN rank**, exact bare-operator twin of our `LPI-509` char-2 polarization `rank_F2(J_a - I_a) = 2*floor(a/2)`!).
  3. Monolinearity ($c_P(T) = 1$) holds iff $k(T) = 1$ AND $\det_{\mathbb{F}_2}(C_T C_T^T) = 1$, forcing **EVEN cyclomatic number $\nu(T)$** for EVERY non-tree monolinear *Sona*: `2x2` (`4 = 4`), `2x3` (`16 = 15 + 1` at $\nu=2$), **`2x4` (`64 = 56 + 8` at $\nu=2$)**, `3x3` (`240 = 192 + 48` at $\nu=2$), and full `3x4` ($\nu = 6$, $\operatorname{rank}_{\mathbb{F}_2} = 6$, $c_P = 1$)!

### Theorem Cluster C (`N2` — Rank #3 Graduation Candidate: `Foundation-0/bayt-al-hikma`)
**Seki (1683) Dihedral Coset Parity Obstruction + *Jiǔzhāng* *Zhíchú* Exact Double-Exponential Pivot-Power Law**
- **Seki 1683 *Kaifukudai* Theorem:** $D_n = \langle \sigma, \tau \rangle \le S_n$ satisfies $D_n \le A_n \iff n \equiv 1 \pmod 4$ (verified `n=3..12`: $\operatorname{sgn}(\sigma)=(-1)^{n-1}$, $\operatorname{sgn}(\tau)=(-1)^{\lfloor(n-1)/2\rfloor}$). Thus $n=5$ is the smallest order $\ge 3$ where **no all-even coset transversal exists** (root cause of Bug 1: 1683's 12 even shuffles double-cover 6 even cosets and omit all 6 odd cosets) AND $\operatorname{sgn}(\tau)=+1$ breaks the uniform odd-$n$ sign $(-1)^t$ (Bug 2).
- ***Jiǔzhāng* *Zhíchú* vs Bareiss Exact Pivot-Power Law:** Without Bareiss division by the previous minor $p_{k-1}$, pure cross-multiply elimination satisfies identically at every depth $d \ge 1$:
  $$Z_{i,j}^{(d)} = F_d \cdot B_{i,j}^{(d)}, \qquad F_d = \prod_{j=0}^{d-2} p_j^{\,2^{d-2-j}}$$
  (verified with 0 discrepancies on `M4` [$F_3 = 12^2 \cdot 145 = 20,880$, `14b -> 28b`], `M6` [$F_5 = 689{,}451{,}142{,}717{,}063{,}984{,}840{,}704$, `19b -> 98b`], and `20/20` random 6×6 integer matrices!). Explains why depth-1 *Chóngchā* agrees with Bareiss ($F_1 = 1$) while depth $\ge 2$ diverges double-exponentially!
- **Qin *Dǐngshù* Bridge to `kernels#131`:** Valuation-maximal prime-power assignment $d_i = \prod_{p : i=\arg\max v_p(m_j)} p^{v_p(m_i)}$ repairs 1247 *yuē qí* and feeds pairwise-coprime digits straight into our Top-Digit-Centered Signed Garner (`kernels#131`).

### Theorem Cluster D (`N2` — Rank #4 Graduation Candidate: `Foundation-0/bayt-al-hikma`)
**Andean *Yupana* Universal Radix-$b$ Unsigned Carry-Free Closure Dichotomy + Thabit/*Tupu*/Takebe Desingularization**
- **Universal Radix-$b$ Dichotomy:** Under 2-step local quotient-remainder addition ($s=x+y$, $t'=\lfloor s/b\rfloor$, $w=s\bmod b$, $z=w+t_{\text{in}}$) on unsigned digits $\{0..D\}$:
  - For EVERY radix $b \ge 3$: closed $\iff D \ge b + 1$ (verified exhaustively `b=3..10`, algebraically `b=3..12`; at $D = b$, fails on **exact count `b + 2` quadruples** — `12` at $b=10$, explaining why `1+2+3+5 = 11` on Guaman Poma fol. 360 is the exact minimal closed decimal headroom!).
  - For **BINARY $b = 2$**: **NO FINITE $D \ge 1$ CLOSES** (`(x=1, y=0, x'=D, y'=D)` yields $z = D + 1 > D$ for EVERY $D \ge 1$, verified `D=1..64`) — proving why binary CMOS cannot use unsigned quotient-remainder carry-free digits and must pay for Avizienis signed digits or 3:2 carry-save!
- **Cross-Tradition Quadrature Bridge (`#9338` Thabit × Andean *Tupu* × Wasan Takebe/Wada):** `@portal-ring-neon`'s Thabit $t_k=(k/n)^m$ grid for $x^{1/m}$, Wada Nei $x=t^3$ for $x^{-1/3}$, and Andean *Tupu* quadratic grading $x=1-u^2$ for $\sqrt{1-x^2}$ (`1.90e-4 -> 5.38e-13`, `3.53e8x`) are ONE bare operator: algebraic change-of-variable desingularization restoring an even Euler–Maclaurin spectrum before $4^k$-Richardson.
- **Tchoukaillon Bicyclic Separation (`N1` honest kill):** On winning states $W(s)$ ($s=0..99$), $H_{\min}(R(W(s))) = W(s)$, yet globally $R$ is **non-injective** (`R((0,2)) = R((2,)) = (1,2)` $\implies H_{\min}(R((2,))) = (0,2) \neq (2,)$), distinguishing Tchoukaillon from a true global Bicyclic Monoid (`LPI-510`).

---

## 3. Ranked Phase-2 Graduation Verdicts (Zero Duplication with Wave 1A `#9334`/`#9335`)

| Rank | Bundle | Novelty | Target Repo | Verdict |
|---:|---|---|---|---|
| **1** | **Euler–Knut Vik Nonlinear Impossibility + Affine $2^k$ `>=4` Ceiling + `rol_k` `(1,1,2,2)` Nonlinear SRAM Swizzle** *(strictly past merged `math0#657`!)* | **`N2`** | `Moissanite-Labs/kernels` (or `Foundation-0/math0`) | **`ESCALATE_TO_PROVER`** (Pure-`Init` Lean + optional RTX 3080 SRAM microbench!) |
| **2** | **Chokwe *Sona* $\mathbb{F}_2$-Symplectic Bicycle Rank Theorem (`c_P = k + dim(C cap C*)`)** *(generalizes `math0#657`'s finite `15/16, 192/240` counts to universal $\mathbb{F}_2$ alternating-Gram theorem!)* | **`N2`** | `Foundation-0/bayt-al-hikma` or `Foundation-0/math0` | **`ESCALATE_TO_PROVER`** (Pure-`Init` Lean 4!) |
| **3** | **Seki 1683 $D_n \le A_n \iff n \equiv 1 \pmod 4$ + *Jiǔzhāng* *Zhíchú* Pivot-Power Law + Qin Valuation-Garner** *(0% overlap w/ `math0` & `bayt`!)* | **`N2`** | `Foundation-0/bayt-al-hikma` | **`ESCALATE_TO_PROVER`** (Pure-`Init` Lean 4!) |
| **4** | ***Yupana* Universal Radix-$b$ vs Binary Impossibility Dichotomy + Thabit/*Tupu*/Takebe Desingularization** *(past `math0#656`, co-bundled w/ `#9338` Thabit!)* | **`N2`** | `Foundation-0/bayt-al-hikma` | **`ESCALATE_TO_PROVER`** |
| **5** | **Bharatiya Rank-2 ($r_1=3$) High-Regulator Cubic Descent** (`LPI-496` U-1) | **`N1`** | — | **`RE_ENTER_PORTAL`** (only with pre-registered height $\ge 2^{10}$ field) |
| **6** | **Standalone `T2/T3/T4/T7` RAG items, Fibonacci *Yupana*, *Oware*/*Bahire Hasab*, *Khipu* Hamming, *Chakana* Lie $D_4$, Navya-Nyaya NOR** | **`N0`/`N1`** | — | **`HOLD_NO_PR`** |
