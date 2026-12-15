# Track 1A Deep Discovery Synthesis: `SOP-27` Why-Peeling to Bedrock, Live Genus-1/2 ASD Verification, Forensic Process Tomography & Unlock Horizon (`LPI-86`)

- **Scope:** Track 1A primary `T^0` artifacts in `$HOME/Projects/expedition/scratch/track1a_aty_bala/` (Theorem B: Bala $v_{m,s}(n;c)$ supercongruence classification; Theorem A: Hyperbolic Atiyah–Sutcliffe coplanar 4-point C3 certificate; forensic trace `$HOME/Projects/expedition/scratch/ext_astra_track1a_aty_bala.log`).
- **Companion Verification Artifacts:**
  - Exact-$\mathbb{Z}/\mathbb{Q}$ oracle: `verify_genus1_asd_s34.py` (`0` bare `assert`s via `ast.parse`, `0.935s` CPU, `< 150 MiB` RAM, byte-identical across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, stdout SHA-256 `089cf71b40f7de1ee20cfcc6121c6629d2ce1435ae9a8cdab33ff44892f98006`).
  - Compact forensic timeline for `gpt-6.3-astra` meta-reflection: `ASTRA_SESSION_TIMELINE.md` (`75` lines).
- **Law-4 Honest Novelty & Scope Accounting:**

| Claim / Discovery | Verdict | Oracle & Scope | Law-4 Tag |
|---|---|---|---|
| **Bala $s=3,4$ Genus-1 Tate-Twisted ASD Congruence** ($\Delta_r - p a_p(E_s)\Delta_{r-1} + p^3\Delta_{r-2} \equiv 0 \pmod{p^{2r-1}}$ for $E_3: y^2=x^3+1$, $E_4: y^2=x^3-x$) | **VERIFIED** (`108/108` checks + `3` neg controls) | `exact` $\mathbb{Z}/p^{2r+2}\mathbb{Z}$, $p \in \{5..23\}$, $r \le 4$ (`sampled` finite grid; elementary $r=2$ proof complete, all-$r$ proof queued) | **`N1` (candidate `N2` pending full prior-art check on $v_{m,3}, v_{m,4}$ ASD)** |
| **Bala 2-term Dwork ratio congruence** ($v_{m,3}(np) \equiv a_p v_{m,3}(n) \pmod{p^2}$) | **FALSIFIED** | `exact` counterexample: $p=5, m=1, n=1..4$ gives `[16, 11, 16, 11] mod 25` | **`N0` (`FALSIFIED`)** |
| **Bala $s=6$ Genus-2 Split Jacobian** ($J(W^2=u^6-1) \sim E_3(+1) \times E_3(-1)$, degree-4 Frobenius hits $\nu_7 = 7$ at $r=4$) | **VERIFIED** | `exact` $\mathbb{Z}/7^{10}\mathbb{Z}$ (`single-factor = 5, 4` vs `split = 7`) | **`N1` (`sampled` exact)** |
| **Jacobsthal Genus Collapse** ($s = kp, p \mid m \implies s \to s' = k$; $p^{3r}$ iff $k \in \{1,2\}$) | **VERIFIED** | `exact` $\mathbb{Z}/p^8\mathbb{Z}$ ($p=5, k \in \{1..4\}$; $p=7, k=1$) | **`N1` (`exact` mechanism + grid)** |
| **General single binomial $\binom{dk}{k}$ ($d=3,4$) $p^{3r}$ family** | **FALSIFIED** | `exact` exhaustive mod-$125$ scan ($n \in \{1,2\}, m \in \{0,1\} \implies$ unique survivor `[0]`) | **`N0` (`FALSIFIED`)** |
| **4 Ramanujan–Sato Elliptic Families ($\alpha \in \{\frac12,\frac13,\frac14,\frac16\}$) universal $p^{2r}$ wall at $s \le d_\alpha$** | **VERIFIED** (`p^{3r}` at $m=1, s=d_\alpha$ **FALSIFIED** at $\alpha=\frac14, n=2$) | `exact` $\mathbb{Z}$ ($p \in \{5,7,11,13\}, r \le 2$; cliff to $p^1$ at $s=d_\alpha+1$ when $(d_\alpha+1)\lfloor p/d_\alpha\rfloor \ge p$) | **`N1` (`sampled` exact)** |
| **`HypAtiyahSutcliffe` Degree-1 Handelman Identity** ($Q = Q_{\text{low}} + (2-a)R_2$, `0` errors on `4.33M` cells; sharp threshold $M^*_{\text{5D}} \approx 5.36351$, `2.68x` margin) | **VERIFIED** (`Q < 0` on $\mathbb{R}_{>0}^5$ Galois-flip guess **FALSIFIED**) | `exact` `__int128` on all `4,326,400` cells + exact binary-form factorizations on $L=1$ | **`N1` (`exact` certificate analysis)** |
| **Cross-pillar operator bridges** (`all-r-fcq` level-1, `Hone-0` $E_8$, `Wilkinson` on Bala, `point-charges` $P_{\min}$ sign) | **3 KILLED / 1 PARTIAL** (only `OP-HANDELMAN-SLAB-CERT` & `Wilkinson` interval escalation pass cleanly) | `exact` 4-Step Bare-Form Transfer Test (Law 5) | **`N0` (`FALSIFIED` analogies killed)** |

---

## 1. `SOP-27` Recursive "Why?" Peeling on Theorem B (Bala $v_{m,s}(n; c)$)

Recall the family from `FINDINGS.md` Section B:
$$v_{m,s}(N; c) := \sum_{k=0}^{N} c^{N-k} \binom{N}{k} \binom{2k}{k} \binom{mN + sk}{sk}, \qquad \Delta_r(n, m, s) := v_{m,s}(np^r; -4) - v_{m,s}(np^{r-1}; -4).$$
Theorem B proves that for $c \in \mathbb{Q}$ and $s \in \mathbb{Z}_{\ge 1}$, $v_{m,s}(np^r; c) \equiv v_{m,s}(np^{r-1}; c) \pmod{p^{3r}}$ holds for all primes $p \ge 5$ (not dividing the denominator of $c$), all $m \in \mathbb{Z}$, and all $n, r \ge 1$ **if and only if** $c = 0$ or $(c = -4 \text{ and } s \in \{1, 2\})$.

Peeling *"Why?"* layer by layer:

### Layer 1 — Algebraic Gauge & Laurent Constant-Term Representation
- **Why does $s=2, c=-4$ collapse while generic $(c, s)$ does not?**
  In the bivariate generating function $F_{s,c}(z, y) = \sum_{N, M \ge 0} v_{M,s}(N; c)\, z^N y^M$ (where $M$ indexes the independent upper shift $mN$), summing over $N$ yields the algebraic kernel:
  $$F_{s,-4}(z, y) = \frac{1}{S(1-y)} \left(1 - \frac{4z}{S(1-y)^s}\right)^{-1/2} = \Bigl[S(1-y)^2\Bigl(1 - \frac{4z}{S(1-y)^s}\Bigr)\Bigr]^{-1/2} \quad (S := 1 + 4z).$$
  At $s = 2$ and $c = -4$, the radicand satisfies the exact reflection identity (`BalaSupercongruence.lean`, `0` axioms):
  $$S(1 - y)^2 - 4z = (1 - yS)^2 - 4z S y^2 \qquad (S = 1 + 4z).$$
  This gauge maps the raw alternating sum into a second tower whose summands factor into binomial ratios approaching $(j-1)^2/j^2$ inside each $p$-block. Equivalently, for $m \ge 0$, every $v_{m,s}(N; c)$ is an exact bivariate **Laurent constant term**:
  $$v_{m,s}(N; c) = [u^0 w^0] \, \Lambda_{m,s,c}(u, w)^N, \qquad \Lambda_{m,s,c}(u, w) = (1 + w^{-1})^m \bigl(c + (1 + w)^s (2 + u + u^{-1})\bigr).$$

### Layer 2 — Algebro-Geometric Spectral Curve & Live Genus-1/2 CM ASD Discovery
- **Why does the quadratic reflection gauge exist ONLY for $s \in \{1, 2\}$ and break catastrophically at $s \ge 3$?**
  Change variables in the radical $w^2 = S\bigl(S(1-y)^s - 4z\bigr)$ by setting $W := w/S$, $u := 1-y$, and $\lambda := \frac{4z}{1+4z}$. The spectral curve governing the generating function is the **isotrivial superelliptic curve**:
  $$\mathcal{C}_s : W^2 = u^s - \lambda, \qquad \text{geometric genus } g(s) = \left\lfloor \frac{s-1}{2} \right\rfloor.$$
  - **$s \in \{1, 2\} \implies g = 0$ (rational curve / conic):** $H^1_{\mathrm{dR}}(\mathcal{C}_s) = 0$. The curve admits a rational parametrization (the algebraic gauge $S(1-y)^2-4z = (1-yS)^2 - 4zSy^2$), forcing trivial Frobenius action on $H^1$ ($a_p \equiv 0$, leaving pure weight-0 Lucas/Jacobsthal congruence $\Delta_r \equiv 0 \pmod{p^{3r}}$).
  - **$s \in \{3, 4\} \implies g = 1$ (CM elliptic curves!):** $H^1_{\mathrm{dR}}(\mathcal{C}_s)$ is 2-dimensional, carrying a **nontrivial Frobenius endomorphism** with characteristic polynomial $T^2 - a_p(E_s) T + p$.
    - **$s = 3$:** $\mathcal{C}_3$ is a twist of **$E_3 : y^2 = x^3 + 1$** (CM by $\mathbb{Q}(\sqrt{-3})$, $j = 0$, conductor $36$), whose weight-2 Hecke eigenform is the Dedekind eta quotient $f_{E_3}(\tau) = \eta(6\tau)^4 \in S_2(\Gamma_0(36))$.
    - **$s = 4$:** $\mathcal{C}_4 : W^2 = u^4 - 1$ has Weierstrass model **$E_4 : y^2 = x^3 - x$** (CM by $\mathbb{Q}(i)$, $j = 1728$, conductor $32$), whose weight-2 Hecke eigenform is $f_{E_4}(\tau) = \eta(4\tau)^2 \eta(8\tau)^2 \in S_2(\Gamma_0(32))$.

- **LIVE EXACT-$\mathbb{Z}/\mathbb{Q}$ HYPOTHESIS TEST (`verify_genus1_asd_s34.py`, `3x -I` PASS):**
  1. **2-Term Dwork Ratio Falsified:** By Lucas's theorem, $v_{m,s}(np^r) \equiv v_{m,s}(np^{r-1}) \pmod{p^r}$ holds for all $s$, so $v(np)/v(n) \equiv 1 \pmod p$, while mod $p^2$ the ratio depends on $n$ (at $s=3, m=1, p=5$: $v(5n)/v(n) \bmod 25 = [16, 11, 16, 11]$ for $n=1,2,3,4$).
  2. **3-Term Tate-Twisted Atkin–Swinnerton-Dyer (ASD) Supercongruence — PASSED 108/108!**
     For $s \in \{3, 4\}$, every prime $p \in \{5, 7, 11, 13, 17, 19, 23\}$, $m \in \{1, 2, -1\}$, $n \in \{1, 2\}$, and $r \ge 2$ (tested to $r = 4$ for $p \in \{5, 7\}$, $r = 3$ for $p \in \{11..23\}$; $\Delta_0 := 0$):
     $$\Delta_r(n, m, s) - p \, a_p(E_s) \, \Delta_{r-1}(n, m, s) + p^3 \, \Delta_{r-2}(n, m, s) \equiv 0 \pmod{p^{2r - 1}}$$
     Equivalently, with $\tilde{c}_r := \Delta_r / p^r \in \mathbb{Z}_p$ (Tate twist by $\mathbb{Z}_p(1)$):
     $$\tilde{c}_r - a_p(E_s)\, \tilde{c}_{r-1} + p \, \tilde{c}_{r-2} \equiv 0 \pmod{p^{r - 1}}.$$
     **Crucially, $a_p(E_s)$ is completely independent of $m$ and $n$!**

| $s$ | Curve / Eta Newform | Prime $p$ | Class | $a_p(E_s)$ | $\nu_p(\Delta_{1..4})$ | ASD $\nu_p$ ($r=2,3,4$) | Required $2r-1$ | Negative Control |
|---|---|---|---|---:|---|---|---:|---|
| `3` | $E_3: y^2=x^3+1$ / $\eta(6\tau)^4$ | `7` | Ordinary ($1 \bmod 3$) | `-4` | `[1, 2, 3, 4]` | **`[4, 5, 7]`** | `3, 5, 7` | Fake $a_7=+3 \equiv -4 \pmod 7 \to$ **`[3, 4, 5]` (FAIL)** |
| `3` | $E_3$ / $\eta(6\tau)^4$ | `5` | Supersingular ($2 \bmod 3$) | `0` | `[1, 3, 4, 6]` | **`[3, 5, 8]`** | `3, 5, 7` | Wrong sign $-p^3 \to$ **`[3, 4, 6]` (FAIL)** |
| `3` | $E_3$ / $\eta(6\tau)^4$ | `13, 19` | Ordinary | `+2, +8` | `[1, 2, 3]` | **`>= [3, 5]`** | `3, 5` | Exact match $[q^p]\eta(6\tau)^4$ all `12` primes $5..43$ |
| `4` | $E_4: y^2=x^3-x$ / $\eta(4\tau)^2\eta(8\tau)^2$ | `5` | Ordinary ($1 \bmod 4$) | `-2` | `[1, 2, 3, 4]` | **`[3, 5, 7]`** | `3, 5, 7` | Exact match $4^{-(p-1)/4}\binom{2(p-1)/4}{(p-1)/4} \pmod p$ |
| `4` | $E_4$ / $\eta(4\tau)^2\eta(8\tau)^2$ | `7` | Supersingular ($3 \bmod 4$) | `0` | `[2, 3, 5, 6]` | **`[3, 5, 9]`** | `3, 5, 7` | Extra $\nu_7(\Delta_1)=2$ from $-7/24$ harmonic cancel |
| `6` | $J(W^2=u^6-1) \sim E_3(+1) \times E_3(-1)$ | `7` | Split Genus 2 | `(-4, +4)` | `[1, 2, 3, 4]` | **`r=4: 7`** (deg-4) | `7` | Single $E_3(+1) \to \mathbf{5}$, $E_3(-1) \to \mathbf{4}$ (**FAIL**) |
| `5` | $W^2 = u^5 + 1$ (CM $\mathbb{Q}(\zeta_5)$) | `19, 29` | Supersingular ($4 \bmod 5$) | `0` | $\nu_p(\Delta_2) \ge 3$ | PASS | `3` | Matches supersingular Frobenius vanish |

  3. **Elementary $r = 2$ Proof Mechanism (Exact Carry-Threshold Isolation):**
     In $\Delta_2 = v(p^2) - v(p)$, write $k = k_1 p + k_0$. For every $k_1 \neq (p-1)/s$, the base-$p$ floor $\lfloor(s k_1 + \lfloor s k_0 / p \rfloor)/p\rfloor$ is constant over $k_0 \in \{1,\dots,(p-1)/2\}$. By the verified central-binomial Fermat-quotient identity:
     $$\sum_{k_0=1}^{(p-1)/2} \frac{\binom{2k_0}{k_0}}{k_0 \, 4^{k_0}} \equiv q_p(4) = \frac{4^{p-1} - 1}{p} \pmod p \qquad (\text{verified exact } 5 \le p \le 43),$$
     every non-threshold $k_1$ cancels its Fermat-quotient defect identically! **Only the unique carry-threshold digit $k_1^* = (p-1)/s$** (which is an integer iff $p \equiv 1 \pmod s$) experiences a jump $\lfloor s k_0/p \rfloor$ across the carry boundary, multiplying $\Delta_1/p$ by:
     $$4^{-(p-1)/s} \binom{2(p-1)/s}{(p-1)/s} \equiv a_p(E_s) \pmod p.$$
     When $p \equiv -1 \pmod s$, no integer $k_1^*$ exists, forcing $a_p(E_s) = 0$ and the supersingular staircase $\nu_p(\Delta_r) \ge \lfloor 3r/2 \rfloor$ (`[1, 3, 4, 6]`).

### Layer 3 — Audit of `verification/bala.1.csv` Passing Cases & Jacobsthal Genus Collapse
Inspecting all `2,430` rows of `verification/bala.1.csv` (`s = 1..6`, `9` primes `5..31`, `m = -3..5`):
- **Baseline `9/81` for every $s \ge 3$:** Exactly the `9` primes at **$m = 0$**, where $v_{0,s}(N; -4) = (-1)^N \binom{2N}{N}$ loses all $s$-dependence and satisfies Wolstenholme/Jacobsthal mod $p^{3r}$.
- **The `13` non-$(m=0)$ passing rows** decompose into **two distinct exact arithmetic mechanisms**:
  1. **Sporadic Harmonic Cancellation ($s = 4, p = 7$):** For $p=7, s=4$, only $k=2, 3$ in $\{1,2,3\}$ have nonzero carry $q_k = \lfloor 4k/7 \rfloor = 1$, and their weight sum vanishes mod $7$:
     $$-\frac{\binom{4}{2}}{2 \cdot 4^2} - \frac{\binom{6}{3}}{3 \cdot 4^3} = -\frac{3}{16} - \frac{5}{48} = -\frac{7}{24} \equiv 0 \pmod{7}.$$
     This elevates $\nu_7(\Delta_1)$ from $1$ to $\ge 2$ for *every* $m \in \mathbb{Z}$, and to $\ge 3$ on specific $(m, n)$ residues.
  2. **Jacobsthal Genus Collapse ($s = k p$ and $p \mid m$):** Writing $m = m' p$ and $s = k p$, Jacobsthal's theorem collapses $\binom{m' p N + k p j}{k p j} \equiv \binom{m' N + k j}{k j} \pmod{p^3}$, **projecting the genus $g(kp) \to g(k)$**! Verified in `verify_genus1_asd_s34.py`:
     - $p = 5, m = 5$: $s = 5 (k=1) \to \nu_5(\Delta_{1,2}) = (3, 6)$ (**PASS**); $s = 10 (k=2) \to (4, 6)$ (**PASS**); $s = 15 (k=3) \to (1, 3)$ (**FAIL**, mirrors supersingular $s'=3$!); $s = 20 (k=4) \to (1, 2)$ (**FAIL**, mirrors ordinary $s'=4$!).
     - $p = 7, m = 7, s = 7 (k=1) \to (3, 6)$ (**PASS**).

### Layer 4 — General $\binom{dk}{k}$ Falsification & The 4 Ramanujan–Sato Elliptic Period Walls
Testing whether the genus-0 discriminant criterion generalizes to $\binom{dk}{k}$ or hypergeometric families (`U-1 / U-2`):
1. **Single Binomial $\binom{3k}{k}$ and $\binom{4k}{k}$ — FALSIFIED:** Exhaustive scan over all $c \in \mathbb{Z}/125\mathbb{Z}$ requiring $(n, m) \in \{1,2\} \times \{0,1\}$ leaves strictly **`[0]`** for both $d=3$ ($s=1,2$) and $d=4$ ($s=1,2$); rational bases $c \in \{-27/4, -27, -256/27, -256\}$ all fail even mod $p^2$. *Root cause:* $\nu_p(\binom{dk}{k})$ has carry-cancellation gaps (for $d=3$, $\nu_p(\binom{3k}{k}) = 0$ on $(p/2, 2p/3)$) and lacks the Euler reflection symmetry. *(Crucial Law-3 catch: at $n=1$ alone, $d=3, s=1$ exhibits spurious Hensel-lifted roots `c ∈ {7, 93} mod 125` and `320 mod 343` valid for ALL $m \in \mathbb{Z}$, which immediately shatter at $n=2$!)*
2. **4 Ramanujan–Sato Elliptic Hypergeometric Families — EXACT $p^{2r}$ CARRY WALL AT $s \le d_\alpha$!**
   Replacing $\binom{2k}{k}$ by $a_k^{(\alpha)} = \frac{(\alpha)_k(1-\alpha)_k}{(1)_k^2}\gamma_\alpha^k$ (`c = -\gamma_\alpha`):

| Family $\alpha$ | Sequence $a_k^{(\alpha)}$ | Base $c = -\gamma_\alpha$ | Cutoff $d_\alpha$ | $s \le d_\alpha$ Valuation | Sharp Cliff $s = d_\alpha + 1$ | Why $p^{2r}$ (not $p^{3r}$)? |
|---|---|---:|---:|---|---|---|
| `1/2` | $\binom{2k}{k}^2$ | `-16` | `2` | Universal **$p^{2r}$** | `p=5`: $\nu_5 = 1$ ($3\lfloor 5/2\rfloor=6\ge 5$) | Transcendental elliptic period ${}_2F_1(\frac12,\frac12;1;16t)$ (PF order 2) |
| `1/3` | $\binom{3k}{k}\binom{2k}{k}$ | `-27` | `3` | Universal **$p^{2r}$** | `p=7`: $\nu_7 = 1$ ($4\lfloor 7/3\rfloor=8\ge 7$; `p=5` still $\ge 2$) | Elliptic period ${}_2F_1(\frac13,\frac23;1;27t)$ |
| `1/4` | $\binom{4k}{2k}\binom{2k}{k}$ | `-64` | `4` | Universal **$p^{2r}$** | `p=13`: $\nu_{13} = 1$ ($5\lfloor 13/4\rfloor=15\ge 13$) | Elliptic period ${}_2F_1(\frac14,\frac34;1;64t)$; **Law-3 catch:** $m=1, s=4$ hits $\nu_5=3$ at $n=1$ but drops to **$\nu_5=2$ at $n=2$**! |
| `1/6` | $\binom{6k}{3k}\binom{3k}{k}$ | `-432` | `6` | Universal **$p^{2r}$** | `p=7`: $\nu_7 = 1$ ($7\lfloor 7/6\rfloor=7\ge 7$) | Elliptic period ${}_2F_1(\frac16,\frac56;1;432t)$ |

### Layer 5 — Mathematical Bedrock Halt (Zero Metaphysics — `SOP-27` Stop)
Further *"Why?"* peeling terminates at three irreducible mathematical bedrock facts:
1. **Algebraic de Rham Cohomology Rank:** $\dim H^1_{\mathrm{dR}}(\mathcal{C}_s) = 2\lfloor(s-1)/2\rfloor$ vanishes **iff** $s \le 2$; for $s \ge 3$ the Frobenius endomorphism on $H^1$ is governed by Hasse–Weil ($|\alpha_p| = \sqrt{p}$), strictly capping single-term $\Delta_r$ at $p^r$ (ordinary) or $p^{\lfloor 3r/2 \rfloor}$ (supersingular) while forcing a $2g$-term ASD recurrence.
2. **$p$-Adic Carry-Cutoff Arithmetic:** The universal $p^{2r}$ wall at $s \le d_\alpha$ holds iff $\nu_p(a_k^{(\alpha)}) \ge 2$ for every $k \in [p/d_\alpha, p)$, keeping $\lfloor sk/p \rfloor = 0$ on the entire surviving support $k < p/d_\alpha$.
3. **Algebraic vs. Elliptic Period Obstruction:** Only $\binom{2k}{k}$ has an algebraic genus-0 generating function $(1-4t)^{-1/2}$ supporting both quadratic reflection and the half-block harmonic cancellation $\sum_{j=1}^{(p-1)/2} j^{-2} \equiv 0 \pmod p$ that lifts $p^{2r} \to p^{3r}$.

---

## 2. `SOP-27` Recursive "Why?" Peeling on Hyperbolic Atiyah–Sutcliffe (`HypAtiyahSutcliffe`)

### Layer 1 — Coordinate/Chart Inversion (Free Order vs. Geodesic Concurrence)
- Convex coplanar quadruples have `16` realizable cyclic orders of `12` oriented ideal endpoints on $\partial \mathbb{H}^2 = \mathbb{RP}^1$; **all `16/16`** give coefficientwise strictly positive gaps $F = N_{1234}^2 - \prod N_{\widehat i}$ (`36,937..56,307` terms, `min = 1`, `0` negative).
- For an interior quadruple (`4` inside $\triangle 123$), the free cyclic order (`21 41 31 34 32 42 12 14 13 43 23 24`) yields `43,924` terms with **`7,672` negatives (`min = -1662`)** because uncoupled ideal-endpoint intervals include non-concurrent triples of geodesics.
- Enforcing exact hyperbolic geodesic concurrence eliminates the two chord endpoints $(X, Y)$ via the quadratic relation $X - Y = D/W$, $XY = Z/W$ ($W > 0, Z > 0$), collapsing $W^2 F = h_0 + h_1 Y$ with strictly positive slope $h_1$ (`53,313` all-positive terms), whose algebraic norm polynomial is:
  $$Q(a, h, u, v, \lambda) = h_1(Z h_1 + D h_0) - h_0(W h_0) = W(h_1 Y + h_0)(h_1 X - h_0)$$
  having `2,036,114` nonzero terms and **`16,295` negative terms**.

### Layer 2 — Symmetry/Gauge Quotient ($S_3$ Weyl Chamber $\implies$ Sharp Fermat–Torricelli Bound)
Permuting outer vertices $\{1, 2, 3\}$ around interior point `4` is an $S_3$ gauge freedom. Choosing the canonical fundamental domain $\gamma = \angle 243 \ge \alpha = \angle 142 \ge \beta = \angle 143$ imposes $2\alpha + \beta \le 2\pi$, forcing:
$$L := \frac{\tan(\alpha/2)}{\tan(\beta/2)} = 1 + \lambda \ge 1, \qquad A := \tan\left(\frac{\alpha}{2}\right)\tan\left(\frac{\beta}{2}\right) \le \cot\left(\frac{\beta}{4}\right)\tan\left(\frac{\beta}{2}\right) = 1 + \sec\left(\frac{\beta}{2}\right) \le 3$$
(attained uniquely at the $120^\circ$ Fermat–Torricelli configuration $\alpha = \beta = \gamma = 2\pi/3$). Hence $a := A - 1$ is compressed from $(0, \infty)$ into the **compact slab $0 < a \le 2$**!

### Layer 3 — Bare Positivity Operator (`Stage A -> B`) & Exact Margin Discovery (LIVE Verified!)
Every step of the downward transfer `c a^k -> 2 c a^{k-1}` ($c < 0$) rewrites $c a^k = 2c a^{k-1} + (-c)(2-a)a^{k-1}$. Executing this over all `4,326,400` monomial cells of `factors1.dat` (exact `__int128` verification) proves an **exact degree-1 Handelman–Krivine Positivstellensatz identity** in $\mathbb{Z}[a, h, u, v, \lambda]$:
$$Q(a, h, u, v, \lambda) = Q_{\text{low}}(a, h, u, v, \lambda) + (2 - a)\, R_2(a, h, u, v, \lambda), \qquad \text{exact\_identity\_errors} = 0$$
where $Q_{\text{low}}$ has **`2,019,607` strictly positive coefficients** (`0` negative, `100,510` $\lambda$-independent) and $R_2$ has **`16,507` strictly positive coefficients** (`0` negative; `212` cascading transfers beyond the `16,295` original negatives).

- **Why did the `16,295` negative monomials exist, and why did `a <= 2` annihilate ALL of them simultaneously?**
  - **Initial guess FALSIFIED (Law 3):** Evaluating $F_{\text{true}}, F_{\text{conj}}, Q$ at unsorted hyperbolic points with $a \in \{10, 50, 1000\}$ showed $Q > 0$ (with $h_0 < 0, h_1 > 0$, so $F_{\text{conj}} < 0$ did **not** flip sign).
  - **True Boundary-Pólya Mechanism Discovered:**
    1. Every single negative monomial of full 5D $Q$ sits strictly inside the top 5 $a$-degrees **`a ∈ [19, 23]`** (max degrees `(23, 13, 18, 18, 22)`), while every term with `a <= 18` is already nonnegative.
    2. Inspecting the leading slice `[a^31 h^0] P(u, v)` on $L=1$ (`reduce.py`, `32` negatives at `a ∈ [28, 31]`) reveals that its boundary negative terms are flanked by positive neighbors forming **strictly positive-definite binary forms**:
       $$192 u^2 v^3 - 100 u^3 v^2 + 192 u^4 v = u^2 v\bigl[192(u-v)^2 + 284 uv\bigr] > 0, \qquad 2 u^{15} v^{16} - u^{16} v^{15} + 8 u^{17} v^{14} = \tfrac{1}{8} u^{15} v^{14}\bigl[(4v-u)^2 + 63 u^2\bigr] > 0.$$
    3. Because $Q$ vanishes along the coordinate walls $u = 0, v = 0$, it violates Pólya's closed-simplex strict-positivity hypothesis — explaining **why multiplying by $(1+x_i)^j$ FAILED (`L157`)**.
    4. Restricting $a \in [0, 2]$ invokes **Handelman's Positivstellensatz (1988)** along the single compact $a$-direction, transferring small negative cross-term deficits horizontally down each $(h, u, v, \lambda)$ fiber into the huge positive bulk at $a \le 18$.
  - **Exact Quantitative Safety Margin:**
    - On full 5D $Q$: downward transfer $T_M(Q)$ stays strictly nonnegative for $M = 2, 3, 4$ (exact `__int128`), and $M = 5$; it first fails at **`M^*_{5D} ≈ 5.36351`** on fiber `(h=0, u=2, v=3, λ=12)` where $Q_{(0,2,3,12)}(5) = +5.81 \times 10^{20} > 0$ and $Q_{(0,2,3,12)}(6) = -29{,}585{,}008{,}898{,}139{,}840{,}380{,}928 < 0$ (on $L=1$, $M^*_{\text{sym}} \approx 6.019298$).
    - Thus the $120^\circ$ Fermat bound ($a \le 2$) operates with a **`2.68×` safety margin** below $M^*_{\text{5D}}$, and immediately explains why Astra's `L180` attempt $a \le 2 + 3\lambda$ failed (`2 + 3\lambda > 5.36351` as soon as $\lambda \ge 2$!).

### Layer 4 — Exact Dimensional & Geometric Obstructions
1. **Noncoplanar $n = 4$ in $\mathbb{H}^3$:** Ideal endpoints lie on $\partial \mathbb{H}^3 = \mathbb{CP}^1 = S^2$ rather than $\mathbb{RP}^1$. Cross-ratios acquire nonzero imaginary phase, destroying total cyclic order; $D_4 \in \mathbb{C}$ turns C3 into $|D_4|^2 \ge \prod D_3$, which cannot be reduced to a real linear-form norm in 1 real variable.
2. **Planar $n = 5$ (Sharp Dimensional Cliff!):** Inspecting `verify_hyp_atiyah_sutcliffe.py:262` confirms Tarłowski's `FIVE` counterexample has $y \equiv 0$ (`(0,)*5`) — it is **strictly coplanar in $\mathbb{H}^2$**, yet violates C3 (`[-8033363, -8033362] · 2^{-40} < 0`) while C2 holds! Thus coplanar C3 has a **razor-sharp cliff at $n = 4 \to 5$**.
3. **3-Charge Hessian (`Foundation-0/point-charges`):** $\det \widetilde H = 2 P_{\min}/(r_1 r_2 r_3)^2$ changes sign on the interior (`97` nonpositive, `8` positive on 16th-grid) — **explicit Law-5 obstruction** blocking any sign-preserving bridge to C3.

### Layer 5 — Mathematical Bedrock Halt (Zero Metaphysics — `SOP-27` Stop)
Stops at Real Algebraic Geometry & boundary topology: (a) **Pólya boundary-vanishing obstruction vs. Handelman compact-polytope Positivstellensatz**, and (b) **real ordered boundary $\mathbb{RP}^1$ ($\mathbb{H}^2$) vs. unordered complex sphere $\mathbb{CP}^1$ ($\mathbb{H}^3$)** together with the explicit coplanar $n=5$ counterexample `FIVE`.

---

## 3. `SOP-25` Expectation-Mismatch Inversion Catalog

Every genuine anomaly observed during Track 1A and this investigation was inverted into an exact equation rather than smoothed over:

| Mismatch / Surprise | Naive Temptation | Inverted Exact Equation / Structural Mechanism |
|---|---|---|
| `bala.1.csv` had `10/81` (not `9/81`) at $s=4, p=7$ | Ignore as "noise" | $-\frac{\binom{4}{2}}{2\cdot 4^2} - \frac{\binom{6}{3}}{3\cdot 4^3} = -\frac{7}{24} \equiv 0 \pmod 7$ (exact harmonic zero of $q_k=1$ weights) |
| `bala.1.csv` had `10/81` at $s=5, p=5, m=5$ | Treat as sporadic hit | **Jacobsthal Genus Collapse:** $s = kp, p \mid m \implies \binom{mN+kpj}{kpj} \equiv \binom{(m/p)N+kj}{kj}$ projects $s \to k$ (`k=1,2` pass $p^{3r}$, `k=3,4` fail!) |
| Signed lift $a_7 \equiv +3 \pmod 7$ failed at $r=3,4$ | Assume ASD holds only mod $p$ | Exact integer Frobenius $a_7(E_3) = -4$ ($|-4| < 2\sqrt{7}$); confirms genuine $p$-adic Frobenius control beyond mod $p$ (`[4,5,7]` vs `[3,4,5]`) |
| $d=3, s=1$ had `[0, 7, 93] mod 125` for ALL $m \in \mathbb{Z}$ at $n=1$ | Claim hidden $p$-adic family | Hensel lift of $m=0$ root at shared mod-$p$ harmonic zero; shatters immediately at $n=2$ (`[45,85,50,65,5] mod 125`) |
| $\alpha=1/4, s=4, m=1$ hit $\nu_5=3$ at $n=1$ | Claim universal $p^{3r}$ at $m=1, s=d_\alpha$ | Drops to $\nu_5 = 2$ at $n=2$; true universal law for all 4 Ramanujan–Sato families is $p^{2r}$ |
| Interior $Q$ had `16,295` negatives (`a ∈ [19..23]`) yet $Q > 0$ at $a=1000$ | Guess Galois conjugate flipped sign | Boundary binary forms $u^2 v(192v^2-100uv+192u^2) > 0$ vanish on $u=0,v=0$ (blocking Pólya); Handelman slab $a \le 2$ clears all with `2.68×` margin ($M^*_{5D} \approx 5.36351$) |

---

## 4. `SOP-19` 7-Pillar Interposition, `SOP-16` Bayt al-Ḥikma, 4-Step Bare-Form Transfer & `SOP-22`/`SOP-28` Unlocks

### 4.1 Automated Interposition + RAG Audit
Running `tools/portal_ingest_interpose.py --json` surfaced `architecture_silicon` (`HoloSphere-V5` `S164`, `HoloEmit` `S126`, `S156b`), while targeted operator queries over `cartography/epistemic_rag.sqlite` surfaced direct cross-pillar nodes: `portal:P652` & `Foundation-0/math0#112` (`all-r-fcq`), `Foundation-0/f0#91` (`Wilkinson Tube`), `op:lattice_sphere_packing` (`E_8` / `Hone-0`), `Foundation-0/point-charges#39` (`Atiyah`, `Maxwell`), `portal:P648` (`prime-quadratic-twists`), and `heritage:03_mathematics` (`Al-Karajī`, `Al-Kāshī`, `Al-Ṭūsī`).

### 4.2 Strict 4-Step Bare-Form Transfer Test (Law 5 — Zero Vocabulary Smuggling)

| Candidate Bridge | Stage B Bare Forms Compared | 1 Unchanged Check | Law-5 Verdict |
|---|---|---|---|
| **Bala $s=3,4$ $\leftrightarrow$ `all-r-fcq` (`math0#112`) / `P652`** | Weight-2 CM cusp forms $\eta(6\tau)^4 \in S_2(\Gamma_0(36))$, $\eta(4\tau)^2\eta(8\tau)^2 \in S_2(\Gamma_0(32))$ vs. level-1 quasimodular $\mathbb{Q}[E_2, E_4, E_6]$ | Do $f_{E_3}, f_{E_4}$ lie in $\mathbb{Q}[E_2, E_4, E_6]$? **NO** ($S_2(SL_2(\mathbb{Z}))=\{0\}$). Do $E_4(\rho)=0, E_6(i)=0$ pin the exact CM $j$-invariants $0, 1728$? **YES**. | **PARTIAL / KILLED FOR LEVEL-1 QUASIMODULARITY** (exact link is CM $j$-loci + shared $\eta$-quotient/Lagrange verification infra in `math0`). |
| **Bala $s=3,4$ $\leftrightarrow$ `Hone-0` ($E_8$, $\Theta_{E_8} = E_4$)** | Weight-2 CM Hecke traces $|a_p| \le 2\sqrt{p}$ vs. weight-4 Eisenstein $\Theta_{E_8}=E_4$ ($240\sigma_3(p)$) & spherical quantizer shaping | Does $a_p(E_s)$ derive from $\Theta_{E_8}$? **NO**. | **KILLED as operator isomorphism** (shared pattern is strictly methodological; see §6.3). |
| **Bala discriminant $\leftrightarrow$ `Wilkinson Tube` (`f0#91`)** | Discrete topological genus jump $g=\lfloor(s-1)/2\rfloor$ over $\mathbb{Q}_p$ vs. real floating-point conditioning tube $|f(x)| > \epsilon\kappa_f$ | Does Bala have floating-point conditioning escalation? **NO** (pure vocabulary collision on "cliff/discriminant"). Does `verify_hyp_atiyah_sutcliffe.py` 384-bit interval escalation match `f0#91`? **YES**. | **KILLED on Bala; PASS on Leg A dyadic interval escalation.** |
| **`HypAtiyahSutcliffe` $\leftrightarrow$ `point-charges#39` ($P_{\min}$)** | Plücker spinor determinant convolution vs. 3-charge Hessian $\det\widetilde H = 2 P_{\min}/(r_1 r_2 r_3)^2$ | Does $P_{\min}$ preserve sign on interior simplex? **NO** (`97` nonpositive, `8` positive). | **Code reuse PASS; sign bridge FALSIFIED.** |
| **Bayt al-Ḥikma (`SOP-16`, Own-Terms-First)** | Al-Karajī (*al-Fakhrī*) / Al-Samaw'al (*al-Bāhir*) binomial tables & Laurent polynomials $\mathbb{Z}[u^{\pm1},w^{\pm1}]$; Al-Ṭūsī (*Kitāb Shakl al-Qaṭṭā'*) $S^2$ curvature-adapted trigonometry; Al-Kāshī (*Miftāḥ al-Ḥisāb*) bracketed radix bounds | Honest historical lineage without anachronism? **YES** (strictly foundational algebraic/geometric/bracketing lineage; zero claim of historical $p$-adic ASD or Atiyah–Sutcliffe). | **PASS (Own-Terms-First scoped).** |

### 4.3 `SOP-22` Ranked Unlock Horizon (`U-1..U-5`) & `SOP-28` (`K-12`) Tangential Aperture

| Rank | Unlock Type | Target & Exact Operator | Falsifiable Kill Gate | Pillar / `K-12` Tag |
|---|---|---|---|---|
| **1** | **`U-2` + `U-4`** | **Formal All-$r$ Proof & Lean 4.36.0 Cert of Genus-1 CM ASD Theorem ($s=3,4$):** Prove $\Delta_r - p a_p(E_s)\Delta_{r-1} + p^3 \Delta_{r-2} \equiv 0 \pmod{p^{2r-1}}$ for all $m \in \mathbb{Z}, n, r \ge 1$ via formal-group logarithms / Dwork Frobenius on $W^2 = u^s - \lambda$, plus split-Jacobian degree-4 law for $s=6$ ($E_3(+1) \times E_3(-1)$) and $\mathbb{Q}(\zeta_5)$ Weil-polynomial law for $s=5$. | **KILL** if any $(p \ge 5, m \in \mathbb{Z}, n \ge 1, r \ge 2)$ violates $\nu_p(\text{ASD}) \ge 2r-1$, OR if $s=5$ at $p \equiv 1 \pmod 5$ fails the degree-4 Weil polynomial of $W^2=u^5+1$. | `Pure Math / Lean` |
| **2** | **`U-1` + `U-5`** | **Universal Carry-Cutoff Classification of All Bivariate Constant-Term Supercongruences $[u^0 w^0]\Lambda(u,w)^N$:** Prove the universal $p^{2r}$ wall at $s \le d_\alpha$ across all 4 Ramanujan–Sato families ($\alpha \in \{\frac12,\frac13,\frac14,\frac16\}$) and test whether Apéry / Domb / Almkvist–Zudilin Picard–Fuchs families obey the same $\lfloor s k / p \rfloor = 0$ cutoff + genus-1 ASD beyond $s > d_\alpha$. | **KILL** if any Ramanujan–Sato family fails $p^{2r}$ at $s \le d_\alpha$ on $r=3$, OR if $s = d_\alpha + 1$ admits a nontrivial $p^{2r}$ rescue base $c \in \mathbb{Q}^\times$. | `Pure Math / Number Theory` |
| **3** | **`U-3` (`SOP-28` Orthogonal!)** | **`OP-HANDELMAN-SLAB-CERT` $\to$ Physical Engineering Passivity & Tolerance Certification (`aska-physical/optifab` & `P538` `0-pi` Superconducting Circuit):** Transfer the exact $O(\text{nnz})$ degree-1 integer Handelman identity $P(\delta, \mathbf{p}) = P_{\text{low}} + (\delta_{\max}-\delta)R$ (zero SDP/float solves!) to certify strict positive-real passivity $\tilde{Y} + \tilde{Y}^\dagger \succ 0$ / Hurwitz stability over a bounded fabrication-tolerance or parasitic-coupling slab $\delta \in [0, \delta_{\max}]$ and positive parameters $\mathbf{p} \in \mathbb{R}_{>0}^k$. | **3-Step `SOP-28` Gate:** (1) Exact bare operator $Q = Q_{\text{low}} + (M-a)R_M \in \mathbb{Z}_{\ge 0}$; (2) Target = `Physical Engineering` ($\notin$ top-2 `{Pure Math, ML}`); (3) **KILL** if exact `__int128` verification leaves any negative at $\delta = 0$ or requires bivariate SOS on a benchmark `P538` / `optifab` passivity polynomial. | **`Physical Engineering` (`SOP-28` Orthogonal!)** |
| **4** | **`U-4`** | **Dihedral-Angle Complex Hermitian Attack on Noncoplanar $n = 4$ in $\mathbb{H}^3$:** Parametrize a spatial 4-tuple by the coplanar base $\triangle 123$ plus dihedral angle $\theta \in [0, \pi]$ (setting $t = \tan(\theta/2) \in [0, \infty)$ so $\cos\theta = \frac{1-t^2}{1+t^2}, \sin\theta = \frac{2t}{1+t^2}$ stays rational!), reducing $|D_4|^2 - \prod D_3$ to a polynomial in $(a,h,u,v,\lambda, t^2)$ whose $t=0$ slice IS our verified coplanar certificate! | **KILL** if the $t^2$-perturbation has negative leading coefficients in $t^2$ that fail compact-slab Handelman transfer on $t \in [0, 1]$ (via $\theta \leftrightarrow \pi-\theta$ reflection symmetry!). | `Pure Math / Geometry` |
| **5** | **`U-5`** | **Exact $p$-Adic Valuation & ASD Audit of `Portal 652` / `math0#112` Higher-Level Eta Quotients:** Use the verified $\eta(6\tau)^4$ and $\eta(4\tau)^2\eta(8\tau)^2$ exact $q$-expansion oracle to test whether prime-detecting congruence constructions (`P652`) extend cleanly to higher-level CM newforms with effective Sturm bounds. | **KILL** if effective Sturm/Atkin–Lehner bounds fail to certify mod-$p$ prime detection without non-effective Serre representations. | `Pure Math / Formal` |

---

## 5. `LPI-86` Part 1: Forensic Process Tomography of `ext_astra_track1a_aty_bala.log`

A complete bounded phase-by-phase reconstruction (`L002..L221`, `2,074,891` bytes, `114` completed items over `~26` min `09:15Z–09:41Z`) is saved separately in [`ASTRA_SESSION_TIMELINE.md`](./ASTRA_SESSION_TIMELINE.md) (`75` lines) for `gpt-6.3-astra`'s own first-person meta-reflection.

### 5.1 Trajectory of Dead Ends, Pivots & Breakthroughs
1. **Portal Differencing (`L016–L031`):** Fetching `fc-palomar-proofs`, `atiyah-sutcliffe-counterexamples`, and `bala-supercongruence` immediately caught the Portal 655 vs 659 definition subtlety (fixed $\binom{2k}{k}$, moving $\binom{mn+sk}{sk}$) and already sparked the $s=2$ generating-function gauge $S(1-y)^2-4z = (1-yS)^2 - 4zSy^2$ at `L031`.
2. **Counterexample $\to$ Global Iff (`L035–L044`):** Rather than stopping at the first $s=3$ failure (`18460`, $\nu_5 = 1$ at `L039`), Astra swept $c \in [-64, 64]$ (`L042`), falsified `-27/4` and all $c \in \mathbb{Q}^\times$, and assembled the all-$r$ proof (negative-integer $p$-adic continuity $M=-L$ + Jacobsthal carries + half-block $\sum j^{-2} \equiv 0 \pmod p$), followed by axiom-free `BalaSupercongruence.lean` (`L073`) and dual prior-art honesty catches (`Svrtan 2014` at `L064`, `lefttosolve2/open-math-agents#343` $m=2$ proof at `L086`).
3. **Four Concrete Dead Ends on Leg A Before the `sed` Breakthrough (`L095–L186`):**
   - *Tooling friction (`L095`):* Missing `sympy` forced pure-integer sparse-dict polynomials + C++ `__int128` — an **incidental gift** that scaled to `2.03M` terms under `1 GiB` RAM where `sympy` would have OOM'd.
   - *Dead End #1 (`L104`):* After all `16/16` convex cyclic orders passed (`L102`), the interior cyclic order failed (`7,672` negatives, `min = -1662`). Astra kept the failure in the audit (`L126`) and pivoted to geodesic concurrence.
   - *Dead End #2 (`L114–L122`):* Raw concurrence linear combinations (`1,847..7,585` negatives) and Bernstein lifts `bern(h, k)` (`565..1,648` negatives) failed on the $L=1$ slice (`reduce.py`).
   - *Breakthrough #1 + Dead End #3 (`L137, L157`):* Eliminating $Y$ via the norm polynomial $P$ collapsed negatives on $L=1$ to just `32/138,048`, ALL at $a \in \{28..30\}$. Pólya multipliers $(1+x_i)^j$ ($j=1..7$) failed (`L157`) because of the boundary-vanishing obstruction we proved in §2!
   - *Dead End #4 (`L180`):* After lifting to full 5D (`2,036,114` terms, `16,295` negatives at `a ∈ {21..23}` via `conv.cpp`, recovering from a truncated-pipe `rc=134` at `L156`), Astra first tried the loose $\lambda$-dependent bound $a \le 2 + 3\lambda$, which exploded to `-3.28e17`!
   - *Breakthrough #2 (`L186`):* Recognizing that sorting $\gamma \ge \alpha \ge \beta$ forces the $\lambda$-independent Fermat bound $0 < a \le 2$, one single edit (`sed -i 's/ans[j]+=3*ans[i];//'`) dropped `16,295` negatives to **`after 2019607 negative 0`**!
4. **Provenance Boundary:** The subsequent independent cold audit pass (`09:45–09:46Z`: `verify_bala_audit.py`, `verify_boundary.py`) — NOT this log — caught the missing $c=0$ exception and the `-42/13 -> -112/13` arithmetic slip in Section B and certified tied ideal-endpoint boundaries in Section A.

### 5.2 Causal Attribution & `SOP-21` Kaizen Operators
- **Genuinely Causal Aletheia Mechanisms:** (1) `Law 1` 2-point portal differencing (`L016–L031`); (2) `SOP-25` refusal to gloss over failures (`-1662` at `L104`, `32` & `16,295` high-$a$ negatives at `L157, L172`); (3) `Law 2` steelmanning a rescue base (`L035, L042` turning a single witness into an iff classification); (4) `Law 3` zero-shared-code exact oracles + negative controls (`H5`/`H26`, dual-chart `455211/406679`, `__int128` overflow bounds); (5) `Law 4` full-text prior-art checks (`Svrtan 2014`, `open-math-agents#343`).
- **5 Generalizable Discovery Operators to Feed Back into `SOP-21`:**
  1. **`OP-NEG-LOCUS`:** Always inspect the exponent bounding box of residual negative monomials before trying Pólya/Bernstein lifts; concentration on one upper face (`a ∈ [19..23]`) fingerprints a missing symmetry-breaking compact upper bound (`a <= 2`).
  2. **`OP-SLICE-FIRST`:** Prototype algebraic elimination on a codimension-1 symmetric slice (`L=1`, `reduce.py`, `138K` terms) before paying full-dimension convolution cost (`2.03M` terms).
  3. **`OP-STEELMAN-DEFORM`:** On any impossibility wall, scan deformation parameters ($c \in \mathbb{Q}$) to promote a single counterexample to a global iff rigidity theorem.
  4. **`OP-DUAL-CONTROL-GATE`:** Embed known failure controls (`H5`, `H26`, `s=3 \Delta=18460`) inside the same `3x -I` verifier as positive claims.
  5. **`OP-INDEPENDENT-AUDIT-PASS`:** Follow every discovery sprint with a cold adversarial audit pass (`verify_bala_audit.py`) specifically targeting boundary exceptions (`c=0`) and prose-vs-code arithmetic transcriptions.

---

## 6. `LPI-86` Part 2: Profound Implications of the Theorems' Existence, Nature & Patterns (`SOP-27` Deepest Bedrock)

### 6.1 What Is Implied by a Zero-Moduli Isolated Cliff?
In Bala's family $v_{m,s}(n; c)$, the parameter space $(c, s) \in \mathbb{Q} \times \mathbb{Z}_{\ge 1}$ admits **zero continuous or $p$-adic deformations** of the $p^{3r}$ supercongruence locus away from the isolated point $(c = -4, s \in \{1, 2\})$ (plus the degenerate collapse $c = 0$).
- **Geometric meaning:** A $p^{3r}$ supercongruence for all $m \in \mathbb{Z}$ is a **cohomological vanishing condition** — it requires the entire 1-parameter $m$-family of cohomology classes attached to the Laurent pencil $\Lambda_{m,s,c}(u, w)$ to have trivial Frobenius action modulo $p^{3r}$. Moving $c$ infinitesimally in $\mathbb{Q}_p$ breaks the quadratic reflection involution $S(1-y)^2 - 4z = (1-yS)^2 - 4zSy^2$ (breaking the $m=0$ Euler reflection and turning the spectral discriminant generic), while increasing $s$ from $2 \to 3$ jumps the geometric genus from $0 \to 1$. Because genus is a discrete topological invariant and involutions of rational curves have isolated fixed loci in moduli space, **$p^{3r}$ supercongruences cannot live in positive-dimensional deformation families** — they occur strictly on rigid zero-moduli strata!
- **Analogous dimensional rigidity on Leg A:** Coplanar hyperbolic C3 holds for $n \in \{2, 3, 4\}$ and shatters at $n = 5$ (`FIVE`). Here too there is no "asymptotic relaxation": the dimension of the configuration space ($2n - 3$ real moduli in $\mathbb{H}^2$) crosses the exact point where 1D cyclic/concurrence constraints cease to dominate the $n!$-term alternating determinant cancellation.

### 6.2 The Conspiracy of 4 Independent Symmetry Locks (Exact Ablation Map)
Theorem B's $p^{3r}$ supercongruence is NOT caused by a single trick; it is the intersection of **four logically independent locks**, and **unlocking any single one yields a distinct, sharply classified arithmetic regime**:

| Symmetry Lock | Exact Role in Proof | What Happens When ONLY This Lock Is Broken? |
|---|---|---|
| **Lock 1: $p \ge 5$** | Units $2, 3 \in \mathbb{Z}_p^\times$ guarantee Wolstenholme $\sum_{j=1}^{p-1} j^{-2} \equiv 0 \pmod p$ and half-block $\sum_{j=1}^{(p-1)/2} j^{-2} \equiv 0 \pmod p$ | $p = 3$: half-block sum $\sum_{j=1}^{1} j^{-2} = 1 \not\equiv 0 \pmod 3$, collapsing $p^{3r} \to p^{2r}$ (or $p^r$). |
| **Lock 2: $c = -4$** | Creates the quadratic discriminant $S = 1+4z$ and reflection gauge $S(1-y)^2 - 4z = (1-yS)^2 - 4zSy^2$ | Any $c \in \mathbb{Q}^\times \setminus \{-4\}$ breaks the $m=0$ involution, dropping $p^{3r} \to p^r$ (or sporadic $p^2$ on $s=1,2$ mod $p$ roots). |
| **Lock 3: $s \le 2$** | Keeps spectral curve $\mathcal{C}_s: W^2 = u^s - \lambda$ at **genus $g = 0$** (and base-$p$ carry floor $q_k = \lfloor sk/p \rfloor = 0$ on $1 \le k \le (p-1)/2$) | $s \in \{3, 4\}$: jumps to **genus 1** — single-term drops from $p^{3r}$ to $p^r$ (ordinary) / $p^{\lfloor 3r/2 \rfloor}$ (supersingular), and **locks into the 3-term CM elliptic ASD tower mod $p^{2r-1}$**! ($s \ge 5 \implies$ genus $\ge 2$ split/hyperelliptic ASD!) |
| **Lock 4: Algebraic $\binom{2k}{k}$** | Ensures $2(r-t)$ Jacobsthal carries PLUS the $+r$ harmonic cancellation $j^{-2}$ via genus-0 algebraic period $(1-4t)^{-1/2}$ | Replacing $\binom{2k}{k}$ by the 4 Ramanujan–Sato elliptic periods ($d_\alpha \in \{2,3,4,6\}$) preserves the carry-cutoff wall ($s \le d_\alpha$) but loses the $+r$ harmonic lift, capping universally at **$p^{2r}$** instead of $p^{3r}$! |

### 6.3 Honest Test of the "Gauge-Adapted Basis Collapse Principle" (Law 5 Audit)
Does a single structural principle unify Bala, `HypAtiyahSutcliffe`, and `Hone-0` ($E_8$ spherical shaping)? Apply strict Stage A $\to$ B stripping:
1. **Where the Principle Is an EXACT Mathematical Operator Pattern (Bala $\times$ `HypAtiyahSutcliffe`):**
   Both theorems confront a **massive alternating sum** whose target property (divisibility mod $p^{3r}$ in Bala; strict positivity $> 0$ in `HypAtiyahSutcliffe`) is **completely invisible in the raw coordinates** (Bala's raw $k$-sum has huge mod-$p^{3r}$ cancellations; `HypAtiyahSutcliffe`'s raw cyclic expansion has `7,672` negatives down to `-1662`, and even its concurrence norm has `16,295` negatives).
   In **BOTH** proofs, applying an **exact symmetry/gauge quotient**:
   - Bala: involution gauge $S(1-y)^2 - 4z = (1-yS)^2 - 4zSy^2$ + negative-integer continuity $M = -L$ $\implies$ **termwise $p^{3r}$ divisibility** (each $p$-multiple & half-block individually divisible!).
   - `HypAtiyahSutcliffe`: concurrence elimination + $S_3$ Weyl-chamber sorting $\gamma \ge \alpha \ge \beta$ ($a \le 2$) $\implies$ **termwise positivity** ($Q = Q_{\text{low}} + (2-a)R_2$ with `2,019,607` + `16,507` strictly positive integer coefficients and `0` cancellations!).
   **Exact bare statement:** *Let $G$ be the symmetry/constraint group of an algebraic object $F$. Expanding $F$ in a basis that ignores $G$ or leaves $G$-orbits unquotiented produces spurious destructive interference (canceling signs/residues); restricting to a canonical $G$-fundamental domain and transforming to $G$-adapted generators collapses global cancellation into manifest termwise positivity/divisibility.*
2. **Where Cross-Pillar Unity Is Strictly Methodological (`Hone-0` $E_8$):**
   In `Hone-0`, shifting from rectangular per-coordinate quantization to spherical $E_8$-shell shaping eliminates rectangular corner-loss interference by matching the isotropic $SO(8)$/spherical symmetry of the Gaussian source. While this follows the **exact same design heuristic** (symmetry-adapted coordinates eliminate representation-induced waste), **Law 5 forbids claiming an algebraic operator isomorphism** between $E_8$ rate-distortion shaping and $p$-adic binomial carries or Handelman polynomials. Naming the boundary explicitly preserves rigor without throwing away a genuinely powerful heuristic!

### 6.4 Profound Falsifiable Frontier Questions Emerging from These Patterns
1. **Spectral-Genus Trichotomy Conjecture for Constant-Term Sequences (Falsifiable):** For any bivariate Laurent polynomial $\Lambda(u, w) \in \mathbb{Z}[u^{\pm 1}, w^{\pm 1}]$ with $a(N) = [u^0 w^0]\Lambda^N$, does the exact maximal supercongruence order $\Delta_r \equiv 0 \pmod{p^{\kappa r}}$ classify completely by (a) $\kappa = 3$ iff the spectral curve is **genus $0$ with reflection involution** + harmonic half-block cancellation, (b) $\kappa = 2$ iff the period is **Picard–Fuchs order 2** with carry-cutoff $s \le d_\alpha$, and (c) $\kappa = 1$ accompanied by an **exact $2g$-term Tate-twisted ASD congruence mod $p^{2r-1}$** whenever the spectral curve has geometric genus $g \ge 1$? *(Falsifiable directly on Apéry, Domb, Almkvist–Zudilin, and higher-genus superelliptic constant terms!)*
2. **Sharp Handelman Degree vs. Symmetry-Quotient Complexity (Falsifiable):** For symmetric positive polynomials vanishing on coordinate walls (like $Q$ in `HypAtiyahSutcliffe`), does quotienting by the full finite reflection/permutation group $W$ systematically drop the required Handelman certificate degree to $1$ ($Q = Q_{\text{low}} + (M-a)R_M$) whenever $M_{\text{geom}} < M^*_{\text{fiber}}$? Can we characterize the exact ratio $M^*_{\text{fiber}} / M_{\text{geom}}$ (here `2.68×`) as a computable invariant of the boundary binary forms?
3. **Dialectical Multi-Model Discovery Efficiency (Falsifiable Epistemic Question):** Track 1A solved two hard frontier theorems in `~26` minutes (`ext_astra_track1a_aty_bala.log`) followed by a `2`-minute cold audit (`verify_bala_audit.py`) and a `10`-minute recursive `SOP-27` layer-peeling pass that uncovered the CM elliptic ASD theorem and Handelman identity. **Falsifiable hypothesis:** Across a preregistered suite of `N >= 20` open-ended mathematical conjecture tasks, an asymmetric dialectical pipeline (**1 exploratory prover + mandatory `3x -I` exact oracle with negative controls + mandatory parameter-deformation steelmanning (`OP-STEELMAN-DEFORM`) + independent cold audit + post-proof `SOP-27` why-peeling**) strictly dominates equal-token single-pass proving on both **theorem generality** (iff classifications vs isolated witnesses) and **defect-free rate** (catching boundary exceptions like $c=0$ and `n=2` drops) under matched compute budgets.
