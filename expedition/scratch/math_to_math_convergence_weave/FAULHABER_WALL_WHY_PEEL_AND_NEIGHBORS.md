# `LPI-93` — Deep Recursive "Why?" Peeling, Epistemic Autopsy, Protocol Reform, and Nearby Hidden Walls of the $K = p - 1$ Faulhaber Wall

**Date:** `2026-12-15`  
**Scope / Protocol:** `LPI-93` (`SOP-12`, `SOP-25`, `SOP-27`, `SOP-28`, Laws 1–5)  
**Zero-Shared-Code Exact Verifier:** `scratch/math_to_math_convergence_weave/probe_faulhaber_wall_neighbors.py` (`sha256: b9f70d7bfc3775cb818a2ea5ab3632fef8a71cd44a187ca749175509dc83259d`, `0.18s`, `0` floats, `0` bare `assert`s, `3x -I` bit-identical)  
**Machine Certificate:** `scratch/math_to_math_convergence_weave/FAULHABER_WALL_NEIGHBORS_CERT_DEC15.json` (`sha256: 78d4bd087676d139f90469c8929ff6e74985172d824260a5ddac5dbbf4367d1f`, `30,265 B`, `all_checks_passed: true`)  
**Primary Ground Truth (`T^0`):** `E6_TROPICAL_CROSSING_PEEL.md`, `scratch/track1a_tate_twist_w4/FINDINGS.md`, `scratch/alphaxiv_allr_fcq_weierstrass/paper.md`, `scratch/math_to_math_convergence_weave/BRAID_MATRIX.md`, `cartography/UNLOCK_FRONTIER.md`.

---

## Executive Summary

Peeling the **Exact Newton-Polygon Proof of the $K = p - 1$ Faulhaber Wall** (`E6-T2`) through all five `SOP-27` layers down to algebraic bedrock reveals **why** an apparently minor finite-loss blemish (`11 vs 12` at $p = 5, K = 4$; `24 vs 25` at $p = 7, K = 6$) erupted into a cross-domain theorem, **what** it forces us to change in Aletheia's discovery methodology, and **six exact, machine-verified nearby hidden phenomena (`N1`–`N6`)**:

1. **Exact Newton-Polygon Divergence & Dwork/Artin–Hasse Slope (`N1`):** While $\log T(a)$ obeys $v_p([a^d]\log T(a)) = d - v_p(d)$ with asymptotic slope $1$ (chord $(p,p-1)\to(p^2,p^2-2)$ of slope $1 - \frac{1}{p(p-1)}$), exponentiation $T(a) = \exp(\log T(a))$ amplifies the single pole $L_p a^p$ via $\frac{(L_p a^p)^n}{n!}$ and Legendre's formula $v_p(n!) = \frac{n - s_p(n)}{p-1}$ to the vertex **$(p^2, p^2 - p - 1)$** (`(25, 19)` at $p=5$; `(49, 41)` at $p=7$), pinning the **exact second-face AND asymptotic slope of $\mathrm{NP}(T(a))$ to $\frac{p-2}{p-1} = 1 - \frac{1}{p-1}$** (`3/4` at $p=5$, `5/6` at $p=7$). It simultaneously generates an infinite Frobenius-coin staircase of **exponential-echo walls** in $T(a)$: first echo at **$K = p + 2$** ($d = p + 3$, deficit `-1` from $L_3 L_p$), isolated islands at $d \in \{p+1, p+2, p+4\}$, double wall at **$K = 2p - 1$** ($d = 2p$, deficit `-2`), triple wall at **$K = 3p - 1$** ($d = 3p$, deficit `-3`), and a $(p+1)$-unit cliff at $K = p^2 - 1$.
2. **The Orphaned Artin–Hasse Pole Theorem & Exact Cure (`N5`):** Every nonlinear odd mode $m \ge 3$ of $\log T(a)$ **already satisfies the Dieudonné–Dwork Frobenius congruence** $\frac{L_{pm}}{p^{pm-1}} - \frac{L_m}{p^m} \in p\mathbb{Z}_p$ (`PASS` across all $p \in \{5, 7, 11\}$). The **sole** reason $T(a) \notin \mathbb{Z}_p\llbracket p a \rrbracket$ is that $\log T(a) = F(2a) - 2F(a)$ killed the linear mode $a^1$ ($2^1 - 2 = 0$), **orphaning the entire Artin–Hasse tower** $L_{p^k} a^{p^k}$. Re-pairing it by either **(Cure 1a)** $\langle 4 \rangle^a T(a) = \exp(2\log_p(2) a) T(a)$, **(Cure 1b)** the **purely rational normalized central-binomial ratio** $\widehat{T}(a) = 4^{-(p-1)a} T(a) = \frac{\binom{-1/2}{pa}}{\binom{-1/2}{a}}$, or **(Cure 2)** the **Artin–Hasse orphan-removal twist** $T(a)\cdot\exp\!\left(\sum_{k\ge 1} \frac{(-2\log_p(2) a)^{p^k}}{p^k}\right)$ yields **`0` violations of $v_p \ge d$ through $d = 40$ ($p=5$), $d = 52$ ($p=7$), $d = 35$ ($p=11$)** — straight slope `1` — and **completely cures Wave 4's $K = p - 1$ wall** (`21 -> 22` at $p=5, K=4, r=5$; `24 -> 25` at $p=7, K=6, r=5$). Deleting ONLY $L_p a^p$ (`Cure A`) fails at $d = p^2$.
3. **New Second Wall & Exact Mod-$p$ Quadratic Congruence for Paper #3 (`N2`):** In Paper #3 (`all-r-fcq`), $\log H(w) = L(w)$ and $H(w)^{-p}$ satisfy an exact parallel vertical shift $\mathrm{NP}(H^{-p}) = \mathrm{NP}(L) + (0, +1)$ with asymptotic slope $-\frac{2}{p-1}$ ($|z|_p < p^{-1/(p-1)}$ for $w=z^2$). Beyond Paper #3's first wall $M_1 = \frac{p-1}{2}$ ($\Psi_{p,M_1} \equiv -p L_{M_1} \pmod{p^2}$), a **brand-new second wall opens at $M_2 = p - 1$ (weight $2(p-1)$)**: von Staudt–Clausen ($v_p(B_{2p-2}) = -1$) and $v_p((2p-2)!) = 1$ stack to $v_p(L_{p-1}) = -2$, breaking $p$-integrality of $H(w)^{-p}$ purely in the constant term $q^0$ ($v_p = -1$ vs $q^{\ge 1}$ staying $p$-integral at $v_p = 0$), and yielding the **exact mod-$p$ congruence** verified for all $p \in \{5, 7, 11, 13\}$:
   $$\Psi_{p, p-1}(q) \;\equiv\; -p\, L_{p-1}(q) \;+\; \frac{p^2}{2}\, L_{(p-1)/2}(q)^2 \pmod{p}.$$
   This immediately explains Paper #3's composite table failures (`k = 15` at $\ell = 3, 5$; `k = 21` at $\ell = 7$) as post-wall crossings past $M_1$ and $M_2$.
4. **Kummer Irregular-Prime `+1` Upward Antipode (`13 vs 12` at `p = 37, K = 4, r = 3`) (`N3`):** For every irregular pair $(p, 2k)$ ($p \mid \mathrm{num}(B_{2k})$) tested — `p=37 (B_32)`, `p=59 (B_44)`, `p=67 (B_58)` — both $H_{p-2-2k}$ (`2->3`) and $H_{p-1-2k}$ (`1->2`) jump by `+1`, producing a **global `+1` upward notch in $\log T(a)$ at degree $d = p - 2k$** (`d=5` at `p=37`, `d=15` at `p=59`, `d=9` at `p=67`). Direct exact-integer evaluation of Wave 4's $D_4 D_3 (T(p^{r-1}) - 1)$ at `K = 4, r = 3` (naive bound `12`) produces the exact mirror-image triad: **`11`** at `p = 5` (von Staudt–Clausen pole), **`12`** at regular primes `p = 7, 11, 13`, and **`13`** at **`p = 37` (Kummer irregular zero)**! In sharp contrast, Paper #3's $L_m(q)$ shows the irregular upward notch **only in $q^0$** ($v_p(q^0)=1, v_p(q^1)=0$) because $B_{2m}$ cancels out of $E_{2m}(q) - 1$. We also verified the exact sign of the Wolstenholme congruence $H_2 \equiv +\frac{2}{3} p B_{p-3} \pmod{p^2}$ across all `17` primes $5 \le p \le 67$ (correcting a sign slip).
5. **Four Honest Falsifications / Subtleties Caught by Exact Oracles (`SOP-25` + Law 3):**
   - `v_5([a^1]F(a)) = 5` vs `v_7 = v_11 = v_13 = 3` **falsified** the tempting Wilson-prime hypothesis (`p = 13` is a Wilson prime yet stays at `3`): the true cause is the unique `p = 5` triple-collision $p - 2 = 3$ where the lower-degree von Staudt–Clausen pole $B_{p-1} a^1$ (`N4`) drops to valuation `3` and cancels `b = 1, 2`.
   - `Cure A` (deleting only $L_p a^p$) cures $d = p$ and $d = 3p$ but **fails at $d = p^2$** (`(25, 23)` at $p=5$, `(49, 47)` at $p=7$), proving the full Artin–Hasse tower $p^k$ is structurally required.
   - Paper #3 Remark 7.1 (`p = 23` depth-vs-derivative gap `3 vs 2`) is **not** a Kummer irregular prime (`v_{23}(B_{2k}) = 0` for all $2k \le 20$); it is a basis-dependent $W_1$ cancellation lift in the `E_2 = 0` projection, structurally analogous to Track 1A's Regime A/B split and our newly spotted accidental $W_2$ cancellation at **`p = 11, d = 9`** (`v_{11}(L_9 + L_3^3/6) = 11`, cascading to `d = 20` deficit `0`).
   - Under `Law 5`, `M10` (3-charge / Kuramoto) and `S105` ($A_{5,17}$ $q$-incidence matroid) are explicitly **rejected** as vocabulary smuggling (`N6`).

---

## Part 1: Deep `SOP-27` Recursive "Why?" Peeling (Layers 1 $\to$ Bedrock)

### Why #1 — Why Does $K = p - 1$ Appear Inside a Pure Binomial-Sum Congruence?

Start from Wave 4's exact unit-product logarithm (`FINDINGS.md` Eq. (5)/(68); `E6_TROPICAL_CROSSING_PEEL.md` §2A):
$$F(a) = \sum_{b \ge 1} \frac{(-1)^{b-1} p^b H_b}{b}\, S_b(a), \qquad H_b = \sum_{t=1}^{p-1} t^{-b}, \qquad S_b(a) = \sum_{i=0}^{a-1} i^b = \frac{1}{b+1}\sum_{j=0}^{b} \binom{b+1}{j} B_j\, a^{b+1-j},$$
with $\log T(a) = F(2a) - 2F(a)$ and $T(a) = \binom{2pa}{pa}/\binom{2a}{a} = \exp(\log T(a))$.

Because $(i, t) \mapsto (-1-i, p-t)$ leaves the unit product $\prod_{t=1}^{p-1}(1 + \frac{pi}{t})$ invariant, $F(-a) = -F(a)$ identically (all even powers $a^{2k}$ vanish already in $F(a)$, verified through $d \le 52$), and $2^1 - 2 = 0$ kills the linear term $a^1$ in $\log T(a)$. Now track the valuation of $[a^d] F(a)$ term by term:

1. **Below the threshold ($3 \le d < p$, odd):** Every $b < p - 1$ has $v_p(b) = v_p(b+1) = 0$, every Bernoulli number $B_j$ for $j < p - 1$ is $p$-integral by von Staudt–Clausen, and power-sum congruences force $v_p(H_b) \ge 1$ for even $b < p - 1$ (and $\ge 2$ for odd $b < p - 2$). Hence the leading contribution at degree $d$ comes from $b = d - 1$ (even):
   $$v_p\bigl([a^d] F(a)\bigr) = (d - 1) + v_p(H_{d-1}) + 0 \ge d \qquad (3 \le d < p,\ \text{odd}),$$
   with equality $v_p([a^d]\log T(a)) = d$ whenever $p \nmid \mathrm{num}(B_{p-d})$.
2. **Exactly at $d = p$ ($b = p - 1$, Fermat $\times$ Faulhaber collision):** Two independent characteristic-$p$ events fire simultaneously at $b = p - 1$:
   - **Fermat's Little Theorem:** $t^{-(p-1)} \equiv 1 \pmod p$ for all $t \in \mathbb{F}_p^\times \implies H_{p-1} \equiv p - 1 \equiv -1 \pmod p$, so $v_p(H_{p-1})$ drops from $\ge 1$ to **`0`**.
   - **Faulhaber leading denominator:** $S_{p-1}(a) = \frac{1}{p} a^p - \frac{1}{2} a^{p-1} + \dots + B_{p-1} a$ introduces the **first $1/p$ pole** right at $a^p$ (and at $a^1$ via von Staudt–Clausen $v_p(B_{p-1}) = -1$).
   Multiplying $p^{p-1} \cdot H_{p-1} \cdot \frac{1}{p} a^p$ gives $v_p([a^p] F(a)) = (p - 1) + 0 - 1 = p - 2$. Passing to $\log T(a)$ multiplies by $(2^p - 2)$, which has $v_p(2^p - 2) = 1$ for every non-Wieferich prime ($5, 7, 11, 13, \dots$), giving:
   $$v_p\bigl([a^p]\log T(a)\bigr) = p - 1 < p.$$
3. **Why this forces $K = p - 1$:** Applying $\prod_{j=3}^K D_j$ ($D_j = 1 - p^j L$) to a pure eigen-mode $c_{K+1} p^{(K+1)(r-1)}$ leaves the exact valuation $(K+1)r - \binom{K-1}{2} - [(K+1) - v_p(c_{K+1})]$. For every $K < p - 1$, $v_p(c_{K+1}) \ge K + 1$ (`0/1,090` drops in Wave 4). The **first** $K$ whose leading unannihilated mode $a^{K+1}$ hits the bent vertex $(p, p - 1)$ is **$K + 1 = p \iff K = p - 1$**, dropping the bound by exactly `1` (`11 vs 12` at $p=5$, `24 vs 25` at $p=7$, `62 vs 63` at $p=11$).

---

### Why #2 — Why Does $\mathrm{NP}(\log T(a))$ Differ Dramatically from $\mathrm{NP}(T(a))$ for $d > p$, and Is This the Shadow of Artin–Hasse?

Comparing $\mathrm{NP}(\log T(a))$ and $\mathrm{NP}(T(a) = \exp(\log T(a)))$ side by side (`N1` + `N5` in `probe_faulhaber_wall_neighbors.py`) answers this **completely and quantitatively**:

1. **Inside $\log T(a)$:** Across all odd $3 \le d \le d_{\max}$ ($d_{\max} = 40, 52, 35$ for $p = 5, 7, 11$), the coefficients obey the exact law
   $$v_p\bigl([a^d]\log T(a)\bigr) = d - v_p(d).$$
   Thus the lower convex hull of $\log T(a)$ has vertices $(3, 3) \to (p, p - 1) \to (p^2, p^2 - 2) \to \dots$, with chord slope $(p,p-1)\to(p^2,p^2-2)$ equal to $1 - \frac{1}{p(p-1)}$ (`19/20` at $p=5$, `41/42` at $p=7$) and **asymptotic slope $1$** (because $v_p(d) = O(\log_p d)$).
2. **Inside $T(a) = \exp(\log T(a))$ — Exponentiation Amplification & Legendre Steepening:**
   Because $[a^p]\log T(a) = L_p$ has valuation $p - 1$, its $n$-th exponential power $\frac{(L_p a^p)^n}{n!}$ drives **every** multiple $d = np$ down to valuation
   $$v_p\bigl([a^{np}] T(a)\bigr) = n(p - 1) - v_p(n!) = n(p - 1) - \frac{n - s_p(n)}{p - 1}.$$
   - At $n = 2, \dots, p - 1$, $v_p(n!) = 0$, giving intermediate slope $\frac{p - 1}{p}$ (`4/5, 6/7, 10/11`), ALREADY beating $\log T(a)$ at $d = 3p$ (`12 vs 14` at $p=5$, `18 vs 20` at $p=7$, `30 vs 32` at $p=11$).
   - At **$n = p$ ($d = p^2$)**, Legendre's formula fires $v_p(p!) = 1$, dropping $T[p^2]$ from $p(p-1)$ to **`p^2 - p - 1`** (`(25, 19)` at $p=5$; `(49, 41)` at $p=7$)! The exact chord from $(p, p - 1)$ to $(p^2, p^2 - p - 1)$ has slope:
     $$\frac{(p^2 - p - 1) - (p - 1)}{p^2 - p} = \frac{p^2 - 2p}{p(p - 1)} = \mathbf{\frac{p - 2}{p - 1} = 1 - \frac{1}{p - 1}},$$
     which simultaneously equals the **exact asymptotic slope** $\lim_{n\to\infty} \frac{n(p-1) - v_p(n!)}{np} = \frac{p-1}{p} - \frac{1}{p(p-1)} = \frac{p - 2}{p - 1}$!
   - Equivalently, in the rescaled variable $x = pa$, $T(x/p)$ has $p$-adic radius of convergence **$r_p = p^{-1/(p-1)}$** — the **exact convergence radius of $\exp_p$**!
3. **Yes — It IS the Exact Shadow of the Artin–Hasse / Dieudonné–Dwork Barrier (`N5` Proof!):**
   By the **Dieudonné–Dwork Lemma**, a series $f(x) \in 1 + x\mathbb{Q}_p\llbracket x\rrbracket$ lies in $\mathbb{Z}_p\llbracket x\rrbracket$ (slope $\ge 1$ in $a = x/p$) if and only if $p\log f(x) - \log f(x^p) \in p\mathbb{Z}_p\llbracket x\rrbracket$. Setting $f(x) = T(x/p)$, this requires for every $d = pm$:
   $$\frac{L_{pm}}{p^{pm - 1}} - \frac{L_m}{p^m} \in p\mathbb{Z}_p.$$
   In `N1`, we verified that **every single nonlinear odd mode $m \ge 3$ already passes this Dieudonné–Dwork congruence automatically** (`p=5: m=3,5`; `p=7: m=3`; `p=11: m=3`). The **sole** failure is $m = 1$ ($d = p$): because $\log T(a) = F(2a) - 2F(a)$ annihilated $L_1 = (2^1 - 2) F_1 = 0$, the Dwork difference at $d = p$ is left **orphaned**:
   $$\frac{L_p}{p^{p-1}} - 0 \;\equiv\; \frac{2\log_p(2)}{p} \not\equiv 0 \pmod p \qquad (\text{for every non-Wieferich } p).$$
   - **Why `Cure A` (killing only $L_p a^p$) fails at $d = p^2$:** It repairs $m = 1$, leaving $m = p$ ($L_{p^2}/p^{p^2-1} - 0$) orphaned at $d = p^2$ (`(25, 23)` at $p=5$, `(49, 47)` at $p=7$).
   - **Why `Cure 1a`, `Cure 1b`, and `Cure 2` cure ALL orders $d \to \infty$ simultaneously:** Re-inserting $L_1 = 2\log_p(2)$ (`Cure 1a`: $\langle 4 \rangle^a T(a)$) or $L_1 = -(p-1)\cdot 2\log_p(2)$ (`Cure 1b`: $\widehat{T}(a) = 4^{-(p-1)a} T(a) = \binom{-1/2}{pa}/\binom{-1/2}{a}$, differing from `Cure 1a` by $\exp(-2p\log_p(2) a) \in \mathbb{Z}_p\llbracket pa \rrbracket$) restores Dwork's congruence at $m = 1$, forcing $\widehat{T}(a) \in \mathbb{Z}_p\llbracket pa\rrbracket$ to **all orders**! Equivalently, `Cure 2` multiplies $T(a)$ by the exact Artin–Hasse orphan-removal factor $\frac{E_p(-2\log_p(2) a)}{\exp(-2\log_p(2) a)} = \exp\!\left(\sum_{k\ge 1} \frac{(-2\log_p(2) a)^{p^k}}{p^k}\right)$, preserving $L_1 = L_2 = 0$ while restoring straight slope `1` across every $d \ge 3$!
   - **Corollary for Wieferich primes ($p \in \{1093, 3511, \dots\}$, where $v_p(2^p - 2) \ge 2$):** Because $v_p(2\log_p(2)) \ge 2$, the Dwork obstruction $\frac{2\log_p(2)}{p} \equiv 0 \pmod p$ vanishes automatically — **the $K = p - 1$ Faulhaber wall disappears for raw $T(a)$ at Wieferich primes!**

---

### Why #3 — Forensic Epistemic Autopsy: Why Did This Discovery Happen Somewhere So Unexpected?

Tracing the exact four-stage trajectory inside our own expedition logs exposes a sharp epistemic mechanism:

1. **Stage 0 (Blemish Normalization in Wave 4):** Track 1A Wave 4 recorded `11 vs 12` at `(p=5, K=4, r=3)` and `24 vs 25` at `(p=7, K=6, r=5)` and naturally filed them as **isolated finite-loss blemishes** ("naive triangular loss fails by 1 at $p=5, K=4$").
2. **Stage 1 (Cross-Track Braiding Hits an Impossibility Wall):** Braiding five pure-math tracks into `(R, T, C)` (`BRAID_MATRIX.md`) slammed directly into **Artin–Schreier Wall `W-I`** ($\mathbb{Q}_5$ admits no field order, blocking real SOS/LP cones).
3. **Stage 2 (Retrodictive Pivot to a Foreign Geometric Lens):** Asking *"Why does `W-I` block cones over $\mathbb{Q}_5$?"* forced the `E6` crossing: replace field ordering with **tropicalization $v_p$**, which turns $p$-adic valuations into a **Newton polygon / Legendre–Fenchel LP dual**.
4. **Stage 3 (Aiming the Foreign Lens Back at the Blemish):** Pointing the Newton-polygon microscope at the Wave 4 "blemish" immediately revealed `0 / 1,090` drops for $K < p - 1$ vs `762 / 1,240` at $K = p - 1$ — exposing Fermat + Faulhaber + von Staudt–Clausen + Artin–Hasse hiding inside a finite binomial recurrence.

**The Deep Structural Reason It Felt Unexpected — The Characteristic-$0$ Mirage:**
For **every** operator order $K < p - 1$, characteristic-$0$ formal algebra (polynomial recurrences, triangular loss $\binom{K-1}{2}$) and characteristic-$p$ arithmetic (Fermat $t^{p-1} \equiv 1$, von Staudt–Clausen $p \mid \mathrm{den}(B_{p-1})$, Artin–Hasse $x^p/p$, Hasse invariant $E_{p-1} \equiv 1$) are **100% mutually invisible**. Any benchmark, proof search, or empirical grid whose order $K$ remains below $p - 1$ sees `0 / 1,090` anomalies and confirms the characteristic-$0$ formula to arbitrary depth $r$. The moment $K$ reaches $p - 1$, characteristic-$p$ geometry punches straight through the characteristic-$0$ envelope — and in the raw lag basis (`T1`), it looks like an opaque, unbounded $O(r)$ Witt-carry failure (`\Delta_{\mathrm{lift}} = 2r - 4`) until factored into eigen-modes and logged into a Newton polygon.

---

### Why #4 — Five Concrete, Falsifiable Upgrades to Our Assumptions & Approach

Rather than generic advice, the autopsy implies **five hard operational rules** we should enforce immediately across our math, verification, and systems pillars:

1. **Rule U-1 — Mandatory Resonance-Threshold Probe Stencil (Kill the Small-Order Mirage):**
   Never extrapolate `0 / N` passes from $K < p - 1$. In every $p$-adic / mod-$p$ / finite-field probe, mandate an explicit stencil crossing **all primary and secondary resonance thresholds**:
   $$K \in \{p - 2,\; p - 1,\; p,\; p + 2,\; 2p - 1,\; p^2 - 1\} \quad \text{(and weight } 2m \in \{p-3, p-1, p+1, 2p-2, 2p\}\text{)}.$$
   Across other pillars, enforce the exact domain-native threshold analogue before claiming uniform scaling: alphabet/group order $q - 1$ in $\mathbb{F}_q$ codes, block/Hadamard dimension $B$ in quantization, and facet-codimension / rank-drop thresholds in spectral/matrix verification.
2. **Rule U-2 — The Log-Newton-Polygon Microscope (`SOP-25` Upgrade):**
   Whenever ANY combinatorial, modular, or matrix generating sequence exhibits a small `-1` order drop or sub-expected convergence rate, **do not patch the constant**. Take the **logarithm** (or cumulant / resolvent) of the generating operator and compute the exact lower convex hull of **both** $\log T$ and $T$: poles smeared across exponential convolutions in $T$ snap into isolated sharp vertices in $\log T$, and comparing $\mathrm{NP}(\log T)$ vs $\mathrm{NP}(T)$ immediately separates single-mode poles from Legendre/Artin–Hasse exponential amplification (`N1`/`N5`).
3. **Rule U-3 — Eigen-Mode / Factored-Basis Dissection Before Judging Tropicalization:**
   Raw coordinates (`\Delta_r, \Delta_{r-1}, \dots`) mask $W_0$ Newton-polygon bends under unbounded $O(r)$ Witt cancellations (`\Delta_{\mathrm{lift}} = 2r - 4`). Always diagonalize or factor the annihilator (`D_K \cdots D_3`) first to cleanly separate $W_0$ polyhedral geometry from $W_1..W_k$ residue cancellations — and similarly compare **multiple splittings** (e.g., Paper #3's derivative $\theta P$ vs depth $E_2 Q$ basis at $p = 23$) before attributing an extra valuation to an arithmetic invariant.
4. **Rule U-4 — Blemishes-as-Portals (`Law 1 × SOP-25` Trigger):**
   Promote every isolated single-unit exception (`11 vs 12`, `24 vs 25`, `p = 23` depth gap `3 vs 2`, `p = 11, d = 9` extra `+2` lift, `p = 5` `[a^1]F(a) = 5`) from "cleanup footnote" to **mandatory `SOP-19` cross-pillar portal trigger**. Every single one of those four footnotes in our own prior notes turned out to guard either a general theorem or a sharp falsification of an implicit assumption!
5. **Rule U-5 — Twin-Axis Screening (Denominator Poles AND Numerator Zeros):**
   Never scan only for downward drops (bound violations). Always pair every denominator-pole scan (von Staudt–Clausen / Faulhaber drops at $d = p, 2p, p^2$) with a **numerator-zero scan** (Kummer irregular primes `p = 37, 59, 67`, Wolstenholme primes `16843, 2124679`, Wieferich primes `1093, 3511`) that produce **upward Newton-polygon notches / phantom extra congruences** (`13 vs 12` at $p = 37, K = 4, r = 3$!).

---

### Why #5 — Bedrock Stop: One Single Irreducible Invariant Controls All Four Phenomena

Why does the threshold $p - 1$ recur identically across binomial sums, Bernoulli numbers, $p$-adic exponentials, and modular forms? Peel one final layer to irreducible algebraic bedrock:

$$\mathbf{|\mathbb{F}_p^\times| = p - 1} \qquad (\text{the exponent of the Teichmüller character } \omega : \mathbb{F}_p^\times \hookrightarrow \mathbb{Z}_p^\times).$$

This single finite group order simultaneously forces all four mechanisms:
1. **Fermat's Little Theorem:** $\sum_{t \in \mathbb{F}_p^\times} t^{-b} \equiv 0 \pmod p$ iff $(p - 1) \nmid b$; the first non-vanishing sum is $b = p - 1$ ($H_{p-1} \equiv -1 \pmod p$).
2. **von Staudt–Clausen:** $p \mid \mathrm{den}(B_n) \iff (p - 1) \mid n$, creating the first $1/p$ Bernoulli pole at $n = p - 1$ (firing both $S_{p-1}(a)$ and Paper #3's $L_{(p-1)/2}$).
3. **Legendre / $p$-adic $\exp_p$ Convergence Radius:** $v_p(n!) = \frac{n - s_p(n)}{p - 1}$ gives $\exp_p$ radius $p^{-1/(p-1)}$ — equivalently, $E_p(x) = \exp\bigl(\sum_{k \ge 0} x^{p^k}/p^k\bigr)$ cancels the exact slope $-\frac{1}{p-1}$ via Frobenius $x \mapsto x^p$ (since $p - 1$ is the degree jump $x \to x^p$).
4. **Hasse Invariant of Modular Forms:** $E_{p-1} \equiv 1 \pmod p$ (Swinnerton-Dyer / Serre filtration) is the first Eisenstein series whose $q$-expansion reduces to $1 \pmod p$, precisely because $p \mid \mathrm{den}(B_{p-1})$ clears the constant-term ratio $-\frac{2(p-1)}{B_{p-1}} \equiv 0 \pmod p$.

**Bedrock reached — STOP (`SOP-27` zero-metaphysics rule).**

---

## Part 2: Systematic Excavation — What Else Is Hiding Close By? (`N1`–`N6`)

Every number below is certified by `probe_faulhaber_wall_neighbors.py` (`3x -I` bit-identical, `FAULHABER_WALL_NEIGHBORS_CERT_DEC15.json`).

### `N1` — Exact Newton Polygons of $\log T(a)$ vs $T(a) = \exp(\log T(a))$ & Exponential-Echo Walls

| $p$ | $d_{\max}$ | $\mathrm{NP}(\log T(a))$ Hull & Slopes | $\mathrm{NP}(T(a))$ Hull & Slopes | $T[p^2]$ Val (Expected $p^2-p-1$) | Chord $(p,p-1)\to(p^2,p^2-p-1)$ | Dwork Frobenius Checks |
|---|---|---|---|---|---|---|
| `5` | `40` | `[(3,3),(5,4),(25,23),(35,34),(39,39)]`; slopes `1/2, 19/20, 11/10, 5/4` | `[(3,3),(5,4),(25,19),(40,31)]`; slopes `1/2, 3/4, 4/5` | `19` (`19`, deficit `6`) | **`3/4 = (p-2)/(p-1)`** | `m=3 (15): v=1>=1 PASS`; `m=5 (25): v=2>=2 PASS` |
| `7` | `52` | `[(3,3),(7,6),(49,47),(51,51)]`; slopes `3/4, 41/42, 2` | `[(3,3),(7,6),(49,41),(52,44)]`; slopes `3/4, 5/6, 1` | `41` (`41`, deficit `8`) | **`5/6 = (p-2)/(p-1)`** | `m=3 (21): v=1>=1 PASS` |
| `11` | `35` | `[(3,3),(11,10),(33,32),(35,35)]`; slopes `7/8, 1, 3/2` | `[(3,3),(11,10),(33,30),(35,33)]`; slopes `7/8, 10/11, 3/2` | *(d<121)* | *(intermediate plateau `10/11`)* | `m=3 (33): v=1>=1 PASS` |

**Exact Exponential-Echo Deficit Staircase $\delta_T(d) = d - v_p([a^d] T(a))$:**
Because $\log T(a)$ has odd support $\{3, 5, 7, \dots\}$ (whose additive semigroup excludes $\{1, 2, 4\}$), convolving $k$ copies of $L_p a^p$ (saving $k + v_p(k!)$) with the remaining degree produces the generic Frobenius-coin deficit law:
$$\delta_T^{\mathrm{gen}}(d) = \max\Bigl\{k + v_p(k!) \;\Big|\; k \ge 0,\; d - kp \in \{0\} \cup \{3, 5, 6, 7, \dots\}\Bigr\}.$$
- **Verified exact deficits for `p = 5` (`d = 3..16`):** `d=5(1), 6(0), 7(0), 8(1), 9(0), 10(2), 11(1), 12(1), 13(2), 14(1), 15(3), 16(2)`.
- **Verified exact deficits for `p = 7` (`d = 3..20`):** `d=7(1), 8(0), 9(0), 10(1), 11(0), 12(1), 13(1), 14(2), 15(1), 16(1), 17(2), 18(1), 19(2), 20(2)`.
- **Verified exact deficits for `p = 11` (`d = 3..28`):** Matches the Frobenius-coin law at every $d$ **except** our `SOP-25` spot-catch at **`d = 9`** (`delta = -2`, i.e., $v_{11}([a^9] T(a)) = 11$ even though $v_{11}(L_9) = 9$ — an accidental **$W_2$ cancellation** between $L_9$ and $\frac{1}{6} L_3^3$ mod $11^2$!), which cascades directly to $d = 20 = 11 + 9$ (dropping $\delta_T(20)$ from `1` to `0`)!
- **Falsifiable Prediction for Pure $T(a)$ Higher-$K$ Walls (and Scope Caveat for General `(s, m, n)`):** For pure $T(a)$ (`m = 0`), Wave 4's operator $\prod_{j=3}^K D_j$ hits its **first exponential-echo wall at $K = p + 2$** (`K = 7` at `p = 5`, drop `-1`), skips an isolated island at $K = p + 3$ (`K = 8` at `p = 5` because $4 \notin \langle 3, 5, 7, \dots\rangle$), and hits a **double wall at $K = 2p - 1$** (`K = 9` at `p = 5`, drop `-2`). *Scope caveat (`Law 4`):* For general Wave 4 parameters with $m \ne 0$, a nonzero $a^4$ mode is present, which fills the `rem = 4` gap and can activate a `-1` drop already at $K = p + 3$ (`K = 8` at `p = 5`).

---

### `N2` — Exact Cross-Pillar Bridge to Paper #3 (`all-r-fcq` Weierstrass–Eisenstein)

We first independently verified exact $q$-series equality between Paper #3's Weierstrass recursion $d_m \mapsto L_m = -d_m / (2m(2m-1))$ in $\mathbb{Q}[E_2, E_4, E_6]$ and the closed Eisenstein form $L_m(q) = \frac{B_{2m}}{2m(2m)!} E_{2m}(q) = \frac{B_{2m}}{2m(2m)!} - \frac{2}{(2m)!}\sum_{n\ge 1}\sigma_{2m-1}(n) q^n$ across $m = 1..6$ (`q^0..q^{10}`). Computing $\log H(w) = L(w)$ and $H(w)^{-p} = \sum \Psi_{p,m} w^m$ yields:

| $p$ | $M_1=\frac{p-1}{2}$ | $M_2=p-1$ | Parallel Shift $v_p(\Psi_m)=v_p(L_m)+1$ | $\mathrm{NP}(L(q))$ Hull & Slopes | $v_p(\Psi_{M_1}+pL_{M_1})$ | $v_p(\Psi_{(p+1)/2}+pL_{(p+1)/2})$ | **$M_2=p-1$: $v_p(\Psi_{M_2})$ (`q^0` / `q>=1`)** | **$M_2$ Error: lin only vs lin + $\frac{p^2}{2}L_{M_1}^2$** |
|---|---|---|---|---|---|---|---|---|
| `5` | `2` | `4` | `True` (`m=1..11`) | `[(1,0),(2,-1),(10,-6),(11,-4)]`; `-1, -5/8, 2` | **`2`** ($\bmod p^2$) | `1` ($\bmod p$) | **`-1` (`-1` / `0`)** | `0` $\to$ **`+1`** ($\bmod p$) |
| `7` | `3` | `6` | `True` (`m=1..15`) | `[(1,0),(3,-1),(15,-5)]`; `-1/2, -1/3` | **`2`** ($\bmod p^2$) | `1` ($\bmod p$) | **`-1` (`-1` / `0`)** | `0` $\to$ **`+1`** ($\bmod p$) |
| `11` | `5` | `10` | `True` (`m=1..14`) | `[(1,0),(5,-1),(10,-2),(14,-2)]`; `-1/4, -1/5, 0` | **`2`** ($\bmod p^2$) | `1` ($\bmod p$) | **`-1` (`-1` / `0`)** | `0` $\to$ **`+1`** ($\bmod p$) |
| `13` | `6` | `12` | `True` (`m=1..15`) | `[(1,0),(6,-1),(12,-2),(16,-2)]`; `-1/5, -1/6, 0` | **`2`** ($\bmod p^2$) | `1` ($\bmod p$) | **`-1` (`-1` / `0`)** | `0` $\to$ **`+1`** ($\bmod p$) |

**Three Structural Discoveries in `N2`:**
1. **Exact Parallel Shift & Shared $p$-adic Radius:** Unlike Track 1A where $\exp$ steepens $\mathrm{NP}(T)$ relative to $\mathrm{NP}(\log T)$, Paper #3's $L_m(q)$ already carries $1/(2m)!$ inside $\log H(w)$, so $\mathrm{NP}(H^{-p}) = \mathrm{NP}(L) + (0, +1)$ with asymptotic slope $-\frac{2}{p-1}$, matching the **exact same $p$-adic radius** $|z|_p < p^{-1/(p-1)}$ ($w = z^2$).
2. **New Second-Wall Theorem at $M_2 = p - 1$ (Weight $2(p-1)$):** At $M_2 = p - 1$, von Staudt–Clausen ($v_p(B_{2p-2}) = -1$) and $v_p((2p-2)!) = 1$ stack to $v_p(L_{p-1}) = -2$. Consequently, $H(w)^{-p}$ **loses $p$-integrality precisely at $m = p - 1$** ($v_p(\Psi_{p,p-1}) = -1$), with the $1/p$ pole confined purely to the constant term $q^0$ while every $q^{\ge 1}$ coefficient remains $p$-integral ($v_p = 0$), and satisfies the **exact quadratic congruence** $\Psi_{p,p-1}(q) \equiv -p L_{p-1}(q) + \frac{p^2}{2} L_{(p-1)/2}(q)^2 \pmod p$ (`v_p(\text{err}) = +1` across all 4 primes!). At $m = p$, Adams's theorem ($v_p(B_{2p}/(2p)) = 0$, verified for all 4 primes) cancels the $1/(2p)$ pole, keeping $v_p(L_p) = -2$.
3. **Explaining Paper #3's Composite Rows & Remark 7.1 (`p = 23`):** Paper #3's composite failures (`k = 15` at $\ell = 3, 5$; `k = 21` at $\ell = 7$, where $M = 10 > \ell - 1 = 6$) occur because $M$ has already crossed both $M_1$ and $M_2$ at $\ell$. Meanwhile, `p = 23` is **Kummer-regular** (`v_{23}(B_{2m}) = 0` for $2m \le 20$, `v_{23}(B_{22}) = -1`), proving Remark 7.1's `3 vs 2` gap is a **basis-dependent $W_1$ cancellation** in the `E_2 = 0` depth projection, not an irregular-prime zero.

---

### `N3` — Kummer Irregular-Prime Upward Notches (`p = 37, 59, 67`) & Wolstenholme Law

| Irregular Prime $p$ | Irregular $2k$ ($p \mid \mathrm{num}(B_{2k})$) | Paper #3 $L_k(q)$ (`q^0` vs `q^1`) | $H_b$ Notches ($b < p$) | $\log T(a)$ Odd Anomalies ($d \le p$) | Upward Notch Degree $d = p - 2k$ |
|---|---|---|---|---|---|
| `37` | `32` | `v_37(q^0) = +1`, `v_37(q^1) = 0` (`q^0` only!) | `(3: 2->3), (4: 1->2)` | **`(5, 6, +1)`**, `(37, 36, -1)` | **`d = 5`** |
| `59` | `44` | `v_59(q^0) = +1`, `v_59(q^1) = 0` (`q^0` only!) | `(13: 2->3), (14: 1->2)` | **`(15, 16, +1)`**, `(59, 58, -1)` | **`d = 15`** |
| `67` | `58` | `v_67(q^0) = +1`, `v_67(q^1) = 0` (`q^0` only!) | `(7: 2->3), (8: 1->2)` | **`(9, 10, +1)`**, `(67, 66, -1)` | **`d = 9`** |

**Direct Exact-Integer Wave 4 Antipode Test (`K = 4, r = 3`, Naive Bound `5r - 3 = 12`):**

| Prime $p$ | $v_p\bigl(D_4 D_3 (T(p^{r-1}) - 1)\bigr)\big|_{r=3}$ | $\Delta$ vs `12` | Exact Algebraic Mechanism |
|---|---|---|---|
| **`5`** | **`11`** | **`-1`** | Faulhaber / von Staudt–Clausen denominator pole ($5 \mid \mathrm{den}(B_4)$) |
| `7, 11, 13` | `12` | `0` | Regular ($p \nmid \mathrm{num}(B_{p-5})$, $p > 5$) |
| **`37`** | **`13`** | **`+1`** | **Kummer irregular numerator zero ($37 \mid \mathrm{num}(B_{32})$, $d = 37 - 32 = 5$)** |

**Wolstenholme Sign & Law (`17/17` Primes $5 \le p \le 67$):** Direct modular verification caught a sign mistake in our initial draft and proved across all `17` primes $5 \le p \le 67$ that:
$$H_2 \;\equiv\; +\frac{2}{3}\, p\, B_{p-3} \pmod{p^2}.$$
At Wolstenholme primes (`p = 16843, 2124679`, where $p \mid \mathrm{num}(B_{p-3})$), $v_p(H_2) \ge 2$ lifts the very first mode $d = 3$ of $\log T(a)$ from $v_p = 3$ to $v_p \ge 4$.

---

### `N4` — Complete $(b, d)$ Pole Map of $S_b(a)$ & Falsification of the Wilson-Prime Hypothesis on $[a^1] F(a)$

1. **Universal 7-Pole Pattern (`b = 1..2p`, verified identically at `p = 5, 7, 11`):** Every odd prime $p \in \{5, 7, 11\}$ has **exactly `7`** negative-valuation coefficients $[a^d] S_b(a)$ in $1 \le b \le 2p$, all with $v_p = -1$, at the universal parametric coordinates:
   - Leading $1/(b+1)$ poles (`2`): `(p - 1, p)` and `(2p - 1, 2p)`.
   - Lower-degree von Staudt–Clausen $B_{k(p-1)}$ poles (`5`): `(p - 1, 1)`, `(2p - 2, 1)`, `(2p - 2, p)`, `(2p - 1, 2)`, and `(2p - 1, p + 1)`.
   - None of the five lower-degree poles can bend $\log T(a)$: `d = 1` is annihilated by $2^1 - 2 = 0$; even degrees `d = 2, p + 1, 2p` cancel identically because $F(-a) = -F(a)$; and `(2p - 2, p)` sits at weight $p^{2p-2} \cdot p^{-1} = p^{2p-3} \gg p^{p-2}$.
2. **Solving `[a^1] F(a)` & Falsifying the Wilson-Prime Hypothesis:** In $F(a)$ itself, `p = 5` gave $v_5([a^1] F(a)) = 5$ while `p = 7, 11` gave `3`. Testing **`p = 13`** (the second Wilson prime, $v_{13}(W_{13}) = 1$) gave **`v_{13}([a^1] F(a)) = 3`**, immediately **falsifying** the Wilson-prime hypothesis! The exact mechanism is that `b = 1` and `b = 2` sum to $+\frac{1}{9} p^3 B_{p-3} \pmod{p^4}$ (`v_p = 3`), while the lower-degree von Staudt–Clausen term `(b = p - 1, d = 1)` has valuation $p - 2$: **only at $p = 5$** does $p - 2 = 3$ collide with `b = 1, 2`, cancelling through $5^4$ up to $v_5 = 5$.

---

### `N5` — Exact Artin–Hasse Cure Verification Table

| $p$ | $d_{\max}$ | `Cure 1a` ($\langle 4\rangle^a T$) viols / hull | **`Cure 1b` ($4^{-(p-1)a} T = \frac{\binom{-1/2}{pa}}{\binom{-1/2}{a}}$)** viols / hull | **`Cure 2` (Artin–Hasse orphan-rem)** viols / hull | `Cure A` (drop $L_p$ only) viols | Wave 4 Direct `D_K...D_3` Restoration (`r=5`) |
|---|---|---|---|---|---|---|
| `5` | `40` | `[]` / `[(1,1),(40,40)]` (slope `1`) | **`[]` / `[(1,1),(40,40)]` (slope `1`)** | **`[]` / `[(3,3),(40,40)]` (slope `1`)** | `11` viols, first **`(25, 23)`** | `K=4 (naive 22)`: raw `21 (-1)` $\to$ **Cure 2 `22 (+0)`**; Cure 1b (`D_4..D_1`, naive `15`): **`15 (+0)`** |
| `7` | `52` | `[]` / `[(1,1),(51,51),(52,53)]` (slope `1, 2`) | **`[]` / `[(1,1),(51,51),(52,53)]` (slope `1, 2`)** | **`[]` / `[(3,3),(52,52)]` (slope `1`)** | `2` viols, first **`(49, 47)`** | `K=6 (naive 25)`: raw `24 (-1)` $\to$ **Cure 2 `25 (+0)`** |
| `11` | `35` | `[]` / `[(1,1),(35,35)]` (slope `1`) | **`[]` / `[(1,1),(35,35)]` (slope `1`)** | **`[]` / `[(3,3),(35,35)]` (slope `1`)** | `[]` (below $p^2=121$) | *(p^2=121 beyond d_max)* |

---

### `N6` — Strict `Law 5` Audit of Past Expedition Tracks & Repositories

| Track / Repo | `Law 5` Verdict | Exact Shared Operator OR Explicit Obstruction |
|---|---|---|
| **Paper #3 (`all-r-fcq` `M02`, $M_1=\frac{p-1}{2}$ & new $M_2=p-1$)** | **`EXACT_ISOMORPHISM`** | Identical invariant $|\mathbb{F}_p^\times| = p - 1$: von Staudt–Clausen $v_p(B_{p-1}) = -1$, Hasse invariant $E_{p-1} \equiv 1 \pmod p$, and shared $p$-adic radius $p^{-1/(p-1)}$ (`N2`). |
| **Alpöge–Sutherland (`M12`, `alpoge-lean-deobfuscated`, `P668/P669`)** | **`EXACT_ISOMORPHISM`** | Exact same Artin–Hasse exponential $E_p(x) \in \mathbb{Z}_p\llbracket x\rrbracket$ and Dieudonné–Dwork criterion $\frac{f(x)^p}{f(x^p)} \in 1 + p\mathbb{Z}_p\llbracket x\rrbracket$ (`N5` Cure 2). |
| **`Bala.firstWall` & `Track 1A W4` (`M01`, $5 \le p \le s$)** | **`EXACT_ISOMORPHISM`** | Exact same Dwork log $H_U = \frac{1}{p}\log(U^p/\sigma U)$ integrality threshold at degree $s \ge p$ (exact twin of $K + 1 \ge p$). |
| **Paper #3 Remark 7.1 (`p = 23` depth gap `3 vs 2`)** | **`STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION`** | Basis-dependent $W_1$ cancellation lift (`E_2=0` vs $\theta P$); **obstruction:** `p = 23` is Kummer-regular (`v_{23}(B_{2k}) = 0` for $2k \le 20$), not a Bernoulli pole/zero. |
| **`Barba Dyadic` (`M03`, $q=2$) & `GF(7)` Delsarte (`M05`, `[55,10,39]_7`)** | **`STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION`** | Char-$0$ LP/Gram relaxation blind to discrete parity/characteristic; **obstruction:** no $p$-adic valuation, Bernoulli pole, or $\exp_p$ convergence radius. |
| **`Wilkinson` Cliffs (`M11`) & `SiliQuant` Cone (`E6-T4`)** | **`STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION`** | Interior-of-cone mirage (`0` drops until facet crossing); **obstruction:** Archimedean $\mathbb{R}$ / IEEE-754 backward error & real max-plus cones have no ultrametric Artin–Hasse operator. |
| **`3-Charge / Kuramoto` (`M10`) & `$A_{5,17}$` Matroid (`S105`)** | **`REJECTED_VOCAB_SMUGGLING`** | Vocabulary overlap only (`"wall"`, `"resonance"`, `"prime q"`): real trigonometric phase-locking Jacobian (`M10`) and finite projective incidence $|E|=q^6+q^3$ (`S105`) have zero exact-operator map to $|\mathbb{F}_p^\times| = p - 1$. |

---

## Honest Novelty Accounting (`Law 4`) & Ranked Next Buildable Unlocks (`SOP-22`)

- **Known / Classical Bedrock (`N0`):** Von Staudt–Clausen, Fermat's Little Theorem, Legendre's $v_p(n!)$, Dieudonné–Dwork lemma, Artin–Hasse $E_p(x) \in \mathbb{Z}_p\llbracket x\rrbracket$, Kummer irregular-prime divisibility of harmonic sums $H_b$, Wolstenholme's $H_2 \equiv \frac{2}{3} p B_{p-3} \pmod{p^2}$, and the $p$-adic integrality of $\binom{-1/2}{pa}/\binom{-1/2}{a}$ (Dwork's hypergeometric unit-root congruence).
- **Genuinely New / Expedition-Specific Provisional Syntheses (`N1_PROVISIONAL`, pending full prior-art search):**
  1. **Exact Orphaned Artin–Hasse Diagnosis & Wave 4 Wall Cure (`N5`):** Pinpointing that Wave 4's $K = p - 1$ wall is caused *exclusively* by $2^1 - 2 = 0$ orphaning the $m = 1$ Dwork congruence, proving `Cure 1b` ($4^{-(p-1)a} T(a)$) and `Cure 2` cure Wave 4's `D_K...D_3` wall to all orders, and deriving the exact Frobenius-coin staircase of exponential-echo walls (`K = p+2, 2p-1, 3p-1, p^2-1`).
  2. **Paper #3 Second-Wall Congruence at $M_2 = p - 1$ (`N2`):** Proving the exact parallel shift $\mathrm{NP}(H^{-p}) = \mathrm{NP}(L) + (0,+1)$, the pure-$q^0$ pole of $\Psi_{p,p-1}$, and the quadratic congruence $\Psi_{p,p-1}(q) \equiv -p L_{p-1}(q) + \frac{p^2}{2} L_{(p-1)/2}(q)^2 \pmod p$.
  3. **Wave 4 Irregular-Prime `+1` Upward Antipode (`N3`):** Demonstrating directly on $D_4 D_3 (T(p^{r-1}) - 1)$ at `r = 3` that `p = 37` yields **`13`** — the exact Kummer-zero mirror image of `p = 5`'s **`11`**.
- **Top 3 Next Buildable Unlocks (`SOP-22`, ranked by exact $\mathbb{Q}$ EV/cost):**
  1. **`U-LPI93-PAPER3-M2` (`EV/cost = 6/1`):** Formalize the $M_2 = p - 1$ quadratic congruence $\Psi_{p,p-1} \equiv -p L_{p-1} + \frac{p^2}{2} L_{(p-1)/2}^2 \pmod p$ (and its cusp-form projection at $p = 13, 17, 19$) in Lean 4 as a clean Paper #3 follow-up (`all-r-fcq`).
  2. **`U-LPI93-ARTIN-HASSE-WAVE4` (`EV/cost = 5/1`):** Test `Cure 1b` / `Cure 2` on general `(s, m, n)` Wave 4 hypergeometric constant terms (does normalizing the central binomial by $4^{-(p-1)a}$ or the matching hypergeometric asymptotic constant $C_s^{-(p-1)a}$ eliminate the $K = p - 1$ wall for general $s \ge 1$?! Kill gate: check `s = 1, m = -26, n = 1, p = 5, K = 4, r = 3..5`).
  3. **`U-LPI93-KUMMER-WAVE4` (`EV/cost = 4/1`):** Verify the general Kummer irregular-prime upward notch $v_p(\prod_{j=3}^{p-2k-1} D_j \Delta_r) = (p-2k)r - \binom{p-2k-2}{2} + 1$ at `p = 37, K = 4, r = 3..5` and `p = 67, K = 8` for general Wave 4 `(s, m, n)` (identifying which `(s, m)` preserve the `+1` lift vs cancel it).
