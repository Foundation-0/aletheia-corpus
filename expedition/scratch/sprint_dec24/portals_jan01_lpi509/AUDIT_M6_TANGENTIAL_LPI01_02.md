# Phase-1 Adversarial Audit & `SOP-27` Peel: `M6_FLASH_TANGENTIAL_LPI01_02.md` (`LPI-01` Horology & `LPI-02` Pontryagin Covectors)

- **Auditor:** `convergence-weaver` (`gemini-4-carbon-high`) · **Date:** `2027-01-01` (`#9315`)
- **Target Audited:** `portals_jan01_lpi509/M6_FLASH_TANGENTIAL_LPI01_02.md` (`probe_tangential_lpi01_02.py`, `608b370b7973`)
- **Independent Exact Falsifier (`0` floats, `0` bare asserts):** `portals_jan01_lpi509/raw_t0/tangential_audit/probe_audit_m6_lpi01_02.py` (`d97c02d348da`) & `.txt` (`9387876bc434`)
- **Discipline:** Strict `LPI-479` Phase-1 Wall (`0` Lean/PR/`apros` boilerplate, `0` GPU, `0` Grok, `0` Astra, `WEIGHTS=0`, Law 2 + Law 3 + Law 5).

---

## Executive Audit Verdict

| Target Slice | Flash `M6` Claim & Grade | Audited Verdict | Exact Diagnosis |
|---|---|---|---|
| **Flash `A1–A3, C1–C3, B1–B2`** | Graded **`N2` (`ESCALATE_TO_PROVER`)** | **`HOLD_NO_PR` (`N0` Duplicate)** | **Already proved & shipped in our own repos** (`Foundation-0/ground0` `HorologyOperators.lean` [`240/240 []` thms], `F1HypercarOperators.lean` [`243/243 []` thms], `Foundation-0/math0` `golden-return-grids` / `eim1_metallic_clock_smith_factors`) + classical Simson (1753) / Pontryagin (1962) Ex. 1. (`A4` $U_r \mid g_{2r}$ is a true `N1` 3-line corollary of $V_r = mU_r + 2U_{r-1}$.) |
| **Flash `A7` (`29/18` & `233/144` gear trains)** | Graded **`N2`** ("cap 6/8 gives `29/18`; cap 12 recovers `233/144`") | **`REFUTED` (Code/Physics Bug)** | `probe_tangential_lpi01_02.py:287` constrained **only denominator $q$**, ignoring numerator $p$! **`29` and `233` are prime**, so $(a_1 a_2)/(b_1 b_2)$ has **`0` realizations for ALL multipliers $c \ge 1$** at cap $\le 12$. True `[1,cap]^2` optima on $q\mid 144$ are **`5/3` (cap 6, 8, 10) and `77/48` (cap 12)**; off-grid are **`8/5`, `49/30`, `81/50`**. |
| **Flash `A5+A5b` (Stride & smooth gear claim)** | Graded **`N2`** ("even $m$ stride $s=2$; smooth gears run on metallic recurrence") | **`REFUTED_AS_STATED`** | **(a)** Even $m=2k$ has $D=4(k^2+1)$ non-squarefree; reduced $\mathbb{Z}[\sqrt{k^2+1}]$ has stride **$s=1$** (Flash's $s=2$ missed **all** norm-$-1$ Pell units $1/1, 7/5, 41/29$ of $\sqrt{2}$). **(b)** By **Carmichael's Primitive Divisor Theorem (1913)**, $\le 12$-smooth $\varphi$-convergents $F_{n+1}/F_n$ **die forever at $8/5$ ($n=5$)**; optimal compound trains (`81/50`) jump **off** all convergents & semiconvergents! |
| **Flash `B1/B3` ($H\equiv 0$ flow & binary gate)** | $H\equiv 0 \leftrightarrow$ skip-DAG flow; binary $u^*=\operatorname{sign}(\sigma)$; singular arc deferred | **`KILLED` ($H\equiv 0$ bridge) + `REPAIRED`** | Non-autonomous $H_t = [\frac{59}{12}, -\frac{3}{16}, \frac{7}{8}]$ is **not** conserved ($H\equiv 0$ is Noether free-time autonomy, NOT graph flow!). The **true exact matrix identity** is **$(I-J)^\top p = \nabla_x \ell$**, and Kamm $\ell_2$ grip obeys spherical $u^* = R\,p/\|p\|_2$ (vs $\|(1,1)\|_2^2 = 2R^2$ binary overload). |
| **New `N2` Survivors (`SOP-27` Peel)** | *(Missed by Flash `M6`)* | **`ESCALATE_TO_PROVER` (`2` genuine `N2` theorems)** | **(1) Pinion-Floor Multiplier Duality (`[1,t_{\max}]^w` GCD zero-rescue vs `[t_{\min},t_{\max}]^w` $c>1$ rescue + off-convergent synthesis)**; **(2) Discrete $(I-J)^\top p = \nabla_x\ell$ Adjoint + Bang-Singular Ternary $1/6$ vs Binary $1/6 + 1/(24N^2)$ Chattering Theorem**. |

---

## 1. Detailed Adversarial Kills & Code-Level Bug Receipts (`Law 3` + `Law 5`)

1. **Steelman of What Passed in Flash `M6` (`Law 2`):**
   - Flash properly killed `A6` (`Q1` `27` vs two-wheel smoothness), killed `C4` (friction circle $\neq$ spectral gap), and kept `Tourbillon <-> RNS` at `N1` structural contrast.
   - `A4` ($U_r \mid g_{2r} \iff r \text{ even} \lor U_r \in \{1,2\}$) is **100% true for all $m, r \ge 1$**, with an instant 3-line algebraic proof from our shipped `math0` `g_{2r}` formula: for even $r$, $g_{2r} = \gcd(m,2)U_r$; for odd $r$, $g_{2r} = V_r = mU_r + 2U_{r-1}$, and $\gcd(U_r, U_{r-1}) = 1 \implies \gcd(U_r, V_r) = \gcd(U_r, 2) \in \{1,2\}$.
2. **Fatal Bug #1 (`A7` One-Sided Gear Train):**
   - A physical $w$-stage compound gear train realizes $\frac{p}{q} = \prod_{j=1}^w \frac{a_j}{b_j}$, requiring **both** driver teeth $a_j$ and driven teeth $b_j$ to lie in $[t_{\min}, t_{\max}]$.
   - Because `29` and `233` are prime ($29 > 8, 233 > 12$), `29 \mid 29c` and `233 \mid 233c$ force $\max(a_1,a_2) \ge 29$ (resp. $233$) for **every** cancellation multiplier $c \ge 1$. At `cap = 12`, max two-wheel numerator is $12^2 = 144 < 233$, so $q = 144$ cannot even exceed ratio $1.0$!
3. **Fatal Bug #2 (`A5` Unreduced Even-$m$ Discriminant & Carmichael Convergent Cliff):**
   - At even $m = 2k$, $\mu_{2k} = k + \sqrt{k^2+1} \in \mathbb{Z}[\sqrt{k^2+1}]$ already has **stride $s = 1$** ($D_0 = (m/2)^2 + 1$); using unreduced $D = 4D_0$ artificially forced $2 \mid y$ ($s = 2$), discarding every norm-$-1$ Pell unit. At odd $m$, $D = m^2+4 \equiv 5 \pmod 8$ has $(2)$ inert, so $\mu_m^2 = [(m^2+2)+m\sqrt{D}]/2 \notin \mathbb{Z}[\sqrt{D}]$ and $\mu_m^3 = [m(m^2+3)+(m^2+1)\sqrt{D}]/2 \in \mathbb{Z}[\sqrt{D}]$ ($[\mathcal{O}_K^\times : \mathbb{Z}[\sqrt{D}]^\times] = 3$).
   - Crucially, **factor-bounded compound gear trains do NOT live on the metallic recurrence**: for $m = 1$ ($\varphi = [1;1,1,\dots]$, which has **zero** proper semiconvergents!), $F_{12} = 144$ is $3$-smooth, **yet both neighbors $F_{11} = 89$ and $F_{13} = 233$ are prime**, and by Carmichael (1913) every $F_k$ ($k > 12$) has a primitive prime factor $\ge k - 1$. Thus **every $\le 12$-smooth convergent ratio $F_{n+1}/F_n$ terminates at $F_6/F_5 = 8/5$** ($|\text{err}| = 1.803 \times 10^{-2}$).
4. **Fatal Bug #3 (`B1` $H \equiv 0 \leftrightarrow$ Graph Flow False Analogy & Kamm $\ell_\infty$ Overload):**
   - On a 3-step discrete chain $x_{t+1} = a_t x_t + u_t$ with running loss $\frac{1}{2} c_t x_t^2$ (`Suite 3`), the discrete Hamiltonian takes values $H_t = [\frac{59}{12}, -\frac{3}{16}, \frac{7}{8}]$ — **neither zero nor constant** — killing the "$H \equiv 0 \leftrightarrow$ skip-DAG inflow=outflow" bridge.
   - At rational covector $p = (3, 4)$ on the Kamm circle $\|u\|_2 \le 1$, Cauchy–Schwarz selects **spherical radial alignment** $u^* = p/\|p\|_2 = (3/5, 4/5)$ ($\|u^*\|_2^2 = 1$), whereas independent coordinate binary gates $(\operatorname{sign} p_1, \operatorname{sign} p_2) = (1,1)$ violate tire capacity ($\|(1,1)\|_2^2 = 2 > 1$).

---

## 2. Two Genuine `N2` Discoveries Uncovered Underneath (`SOP-27` Why-Peel Survivors)

### Discovery 1 (`LPI-01`, `N2`) — Pinion-Floor Multiplier Duality & Off-Convergent Gear Synthesis
Let $\mathcal{R}_w(t_{\min}, t_{\max}) := \big\{ \frac{a_1 \cdots a_w}{b_1 \cdots b_w} \in \mathbb{Q}_{>0} : t_{\min} \le a_j, b_j \le t_{\max} \big\}$ be the exact rational set of $w$-stage compound gear trains:
1. **Theorem 1A (GCD Factor-Extraction Zero-Rescue at $t_{\min} = 1$):** For **every** $w \ge 1$, integer $p \ge 1$, and common multiplier $c \ge 1$, if $c p = a_1 \cdots a_w$ with $1 \le a_j \le t_{\max}$, recursive extraction $d_1 = \gcd(p, a_1) \le a_1 \le t_{\max}$ and $(p/d_1) \mid a_2 \cdots a_w$ yields $p = d_1 \cdots d_w$ with $1 \le d_j \le t_{\max}$ (`30,000/30,000` verified at $w=2$). **Corollary:** Without a pinion floor ($t_{\min}=1$), redundant arbor multipliers $c > 1$ **never** unlock new gear ratios!
2. **Theorem 1B (Pinion-Floor Multiplier Rescue at $t_{\min} \ge 6$):** Real clockwork (al-Bīrūnī, Antikythera, Huygens, Brocot) enforces $t_{\min} \ge 6$ (or $7$) to prevent pinion undercutting. Because $d_1 = \gcd(p, a_1)$ can fall below $t_{\min}$, **non-reduced multipliers $c > 1$ strictly enlarge $\mathcal{R}_w(t_{\min}, t_{\max})$**!
3. **Exact $\mathbb{Z}[\sqrt{5}]$ Champions Approximating $\varphi$ (`probe_audit_m6_lpi01_02.txt`):**
   - At `[1, 10]^2` & `[1, 12]^2`: global optimum is **`81/50 = (9 \cdot 9)/(5 \cdot 10)`** ($|\text{err}| = 1.966 \times 10^{-3}$, **`9.17\times` tighter than the last $\le 12$-smooth convergent `8/5`**!), with continued fraction `[1;1,1,1,1,1,2,2]` and Farey determinant $|81 F_{10} - 50 F_{11}| = 5 > 1$ (**off** the Stern–Brocot convergent/semiconvergent path!); on-grid $q \mid 144$ at `cap=12` is **`77/48 = (7\cdot 11)/(4\cdot 12)`**.
   - At realistic pinion floor `[6, 8]^2`: global optimum (both off-grid and $q \mid 144$) is **`14/9` realized ONLY at multiplier $c = 4$ as `(7\cdot 8)/(6\cdot 6) = 56/36`** (`0` realizations at $c=1$!). At `[6, 10]^2` & `[6, 12]^2`: global optimum is **`45/28` (`[1;1,1,1,1,1,1,3]`) realized ONLY at multiplier $c = 2$ as `(9\cdot 10)/(7\cdot 8) = 90/56`** (`81/50` is killed by $t_{\min}=6$ since $2 \cdot 81 = 162 > 12^2$, while `8/5` requires $c = 12 \to (8\cdot 12)/(6\cdot 10)$!).

### Discovery 2 (`LPI-02`, `N2`) — Exact $(I-J)^\top p = \nabla_x \ell$ Adjoint & Bang-Singular Ternary Chattering Law
1. **True Bare-Operator Identity (Pontryagin $\equiv$ `ScalingPC` $\equiv$ `GDN` Adjoint):** Across any discrete-time / DAG recurrence $\delta x = J\,\delta x + B\,\delta u$ ($J$ strictly block-lower-triangular, e.g. $A_t = (1-g_t)(I-\beta_t k_t k_t^\top)$ in `math0#666`), Pontryagin's costate satisfies **$(I - J)^\top p = \nabla_x \ell$** — **identical** to `ScalingPC`'s (`P22` `PcDagPhaseE8Core.lean`) block-unitriangular transpose operator $D^\top = (I - J)^\top$ (`4/4` verified on non-autonomous chains where $H_t$ fails conservation).
2. **Exact Bang-Singular Ternary Deadzone Theorem (`Suite 3`):** On $\min \int_0^2 \frac{1}{2} x(t)^2\,dt$ subject to $x' = u \in [-1, 1], x(0) = 1$:
   - Pontryagin's switching function $\sigma(t) = p(t)$ hits $\sigma \equiv \dot{\sigma} \equiv \ddot{\sigma} \equiv 0$ on $[1, 2]$ with strict Generalized Legendre–Clebsch second-order sign $-\frac{\partial}{\partial u}\ddot{\sigma} = -1 < 0$, selecting **ternary deadzone control $u^*(t) \in \{-1, 0, +1\}$** ($-1$ on $[0,1]$, singular $0$ on $[1,2]$) with exact global minimum **$\mathcal{J}^* = \frac{1}{6}$**.
   - **Every** $N$-cycle binary bang-bang schedule $u(t) \in \{-1, +1\}$ on $[1, 2]$ incurs exact excess chattering cost **$\mathcal{J}_{\mathrm{bin}}(N) - \mathcal{J}^* = \frac{1}{24 N^2} > 0$** (`N = 1..20` verified) — giving a clean variational proof of why ternary $\{-1, 0, +1\}$ deadzone gates (`Hone` `H6` / `Weft-Loom` $g_t = 0$ edge deletion) eliminate $O(1/N^2)$ Nyquist chatter inherent to binary $\{\pm 1\}$ sign gates!

---

## 3. Phase-2 Routing Verdicts

- **`HOLD_NO_PR`** on Flash `M6`'s `A1–A3, B1–B2, C1–C3` (`N0` duplicates of `ground0` `HorologyOperators.lean`, `F1HypercarOperators.lean`, and `math0` `golden-return-grids`) and on refuted `A7` (`29/18`, `233/144`), `A5` (unreduced even-$m$ / smooth-convergent claim), and `B1` ($H \equiv 0$ flow analogy).
- **`ESCALATE_TO_PROVER` (`N2`, High EV, Zero Overlap with `HorologyOperators.lean` / `F1HypercarOperators.lean`):**
  1. **`LPI-01` Compound Gear Pinion-Floor Duality (`bayt-al-hikma` / `math0`):** Formalize `t_min = 1` GCD factor-extraction zero-rescue vs. `t_min >= 6` multiplier rescue (`14/9` at $c=4$, `45/28` at $c=2$, `8/5` at $c=12$), off-convergent dominance of `81/50` over `8/5`, plus `A4`'s 3-line $U_r \mid g_{2r}$ helper.
  2. **`LPI-02` Discrete $(I-J)^\top p = \nabla_x\ell$ Adjoint & Bang-Singular Ternary $1/(24N^2)$ Chattering Theorem (`math0` / `hone`):** Formalize exact discrete Pontryagin $\leftrightarrow$ `D = I - J` adjoint equivalence, Kamm $\ell_2$ vs $\ell_\infty$ overload, and ternary $1/6$ vs binary $1/6 + 1/(24N^2)$ chattering excess.
