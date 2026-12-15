# Forensic Discovery Autopsy & Recursive "Why?" Peel — `task-54068` (`U-E6-P11`)

> **Internal Research Record (SOP-29 B3 / SOP-27 / Laws 1–5)**
> Companion public-facing document (clean `apros` prose, zero internal IDs): `projects/p2-legendre-carry-faulhaber-walls/WHY_PEEL_AND_NEIGHBORS.md` in `Foundation-0/math0`.

---

## Stage 1 — Forensic Discovery Timeline & Process Autopsy

Reconstructed verbatim from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_codex_u_e6_p11.log` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_codex_u_e6_p11_finish.log`, cross-referenced with `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls/FINDINGS.md` and `verify_faulhaber_walls.py`.

### 1.1 Exact Execution Trace

| Step | Source Log Anchor | Algebraic / Algorithmic Move | What Was Exposed |
|---|---|---|---|
| **1** | `ext_codex_u_e6_p11.log:L4` (`item_0`) | Separated finite-grid numerical checks from provable exact identities before touching the code. | Avoided treating empirical $K \le 10$ tables as a theorem. |
| **2** | `L17` (`item_7`) | Observed that single-mode Newton-polygon arguments cannot prove sharp valuations when two modes tie or cancel; implemented exact reflected-digit transfer (Lagrange node reduction mod $p^{\mathrm{cap}}$) to unlock $p = 11, 13$ and deep $K$. | Replaced slow direct binomial summation with an exact $p$-adic transfer matrix capable of reaching $K = 24$ ($p^r \le 5^{23}$). |
| **3** | `L24` (`item_11`) | Confirmed $p = 11, K = 10, r = 9 \to 62$ vs naive $63$; isolated the three signed-lag regimes ($m = -3, -2, 2, -122$); caught the $m = 2$ accidental cancellation lifting $62 \to 63$; observed $\mathrm{deficit} = 2$ at $p = 5, K = 9$. | Suggested (falsely, on $K \le 10$!) a clean linear wall-deficit law $\lfloor (K+1)/p \rfloor$. |
| **4 (Pivot)** | `L39` (`item_19`) | Computed the formal generating-series tower $F(u), \log T(u), T(u), G(u)$ explicitly up to degree $d = p^2$. Noticed that at $p = 5$, degree $10$ acquires order $8$ in $T$ **even though $\log T$ has zero degree-$10$ coefficient** — purely from the quadratic exponential term $L_5^2 / 2!$. | Immediately uncovered the multiplicative engine: the $p$-th power $L_p^p / p!$ at degree $d = p^2$ divides by $p!$, injecting an extra factor of $p^{-1}$ ($v_p(p!) = 1$) that does **not** exist in $\log T$! |
| **5** | `L50` (`item_25`) | Verified genus-1 CM ($s \in \{3, 4, 6\}$) $-1$ drops at $K = p - 1$ for $p = 5, 7$, including the split-trace quadratic filter at $p = 7, s = 6$ ($113$ vs $114$ at $r = 28$). | Established that the $K = p - 1$ wall survives modular Frobenius polynomial filtration $Q_j(t_s)$. |
| **6 (Breakdown)** | `L67` (`item_34`) | Pushed the exact modular sequence beyond $K = 10$ directly to the predicted $p^2$ resonance window at $p = 5$. At **$K = 23 = 5^2 - 2$, $r = 22$**, mode $d = 25$ has $v_5(25!) = 6$ and Newton order $25 - 6 = 19$, yielding exact valuation **`[292, 2]` vs linear floor `293` (naive `297`)**, and at $K = 24, r = 23$, **`[316, 3]` vs floor `317` (naive `322`)**! | Falsified the conjectured linear floor $\lfloor (K+1)/p \rfloor$ with an exact, explicit minimal counterexample. |
| **7 (Closure)** | `ext_codex_u_e6_p11_finish.log` (`L4, L15, L21, L29`) | Sealed the degree-$25$ exact expansion with a certified tail bound ($d \ge 26 \implies \mathrm{ord}_5 \ge 20$), executed 229 modular jobs, and verified bit-identical `3× -I` parity (`5.19–5.91s`). | Closed `U-E6-P11` as a verified falsification + exact proof for $p = 5, K = 23$. |

### 1.2 Why the Breakdown Hit at $K = p^2 - 2 = 23$ (Not $p^2 - 1 = 24$ or $p^2 = 25$)

At filter depth $K$, the operator $D_K = \prod_{j=3}^K (\Delta - p^j \mathrm{id})$ (together with $\Delta_1$) kills all exponential modes of degree $d \le K$, leaving surviving modes $d \ge K + 1$. Each surviving mode $d$ enters the minimal valuation at $r = K - 1$ with effective order
$$g_p(d) := d - v_p(d!).$$
Compare $g_p(d)$ across consecutive integers:
$$g_p(d) - g_p(d - 1) = 1 - v_p(d).$$
- Whenever $p \nmid d$, $g_p$ rises by $+1$.
- Whenever $v_p(d) = 1$ ($d = m p$ with $p \nmid m$), $g_p$ stays **flat** ($+0$), creating the standard linear staircase of slope $1 - 1/p$ matched by $\lfloor (K+1)/p \rfloor$.
- Whenever $v_p(d) = k \ge 2$ (first at $d = p^2$, $k = 2$), $g_p$ **drops strictly backwards by $-(k - 1)$**!

At $d = p^2$:
- $g_p(p^2 - 1) = (p^2 - 1) - (p - 1) = p^2 - p$.
- $g_p(p^2) = p^2 - (p + 1) = p^2 - p - 1 < g_p(p^2 - 1)$!
- Meanwhile, at $d = p^2 - 1$, the linear floor predicts $M - \lfloor M / p \rfloor$ for $M = K + 1$:
  - At $K = p^2 - 3$ ($M = p^2 - 2$): $g_p(p^2 - 2) = p^2 - p - 1 = g_p(p^2)$, so $d = p^2$ **ties** $d = p^2 - 2$ (no break yet!).
  - At **$K = p^2 - 2$** ($M = p^2 - 1$): mode $d = p^2 - 2$ has just been annihilated by $D_K$, the smallest surviving degree $d = p^2 - 1$ has order $p^2 - p$, and the **future mode $d = p^2$ strictly undercuts it** with order $p^2 - p - 1$!
  - At **$K = p^2 - 1$** ($M = p^2$): mode $d = p^2$ is now the lead mode itself, still beating $p^2 - \lfloor p^2/p \rfloor = p^2 - p$ by $-1$.

In general, for any $p^k$ ($1 \le k \le p$), the drop $-(k - 1)$ causes $d = p^k$ to overtake the filter cutoff **$k - 1$ steps early**, telegraphing the breakdown at **$K = p^k - k$** ($K = p^2 - 2$ at $p^2$, $K = p^3 - 3$ at $p^3$).

### 1.3 Process Autopsy — Conjecture Falsification via Resonance-Threshold Stencils (`U-1`)

The linear floor $\lfloor (K + 1)/p \rfloor$ was **100% exact on 20 consecutive depths** ($K = 3, 4, \dots, 22$ at $p = 5$; and 44 consecutive depths $K = 3, \dots, 46$ at $p = 7$!). Any naive numerical benchmark that tests "small and medium $K$" ($K \le 10$ or even $K \le 20$) certifies the false law with zero residual error.

**Lesson (`U-1` Stencil Discipline):** Whenever a $p$-adic or combinatorial filtration involves an exponential $\exp(\sum c_d u^d)$ or divided powers $u^d/d!$, empirical sweeps MUST NOT stop at $O(p)$ — they must bracket the **next multiplicative carry resonance threshold** $K \in \{p^2 - 3, p^2 - 2, p^2 - 1, p^2, p^2 + 1\}$ (and at $p = 3$, $K = p^3 - 3 = 24$). Inspecting the formal logarithm $\log T$ vs $T = \exp(\log T)$ (`item_19`) is what converted an invisible long-range defect into a targeted surgical falsification.

---

## Stage 2 — Deep SOP-27 Recursive "Why?" Layer Peel & Future-Back Inversion

Building strictly **on top of** `LPI-93` (`FAULHABER_WALL_WHY_PEEL_AND_NEIGHBORS.md`, which peeled the $K = p - 1$ wall to Clausen–von Staudt $B_{p-1} \equiv -1/p$ and the tropical hypersurface $\Sigma_{\mathrm{trop}}$), we now peel the $p^2$ breakdown (`292 vs 293`) layer by layer to algebraic bedrock:

### Layer 0 — Empirical Anomaly
At $p = 5, s = 1, m = 0, K = 23, r = 22$, exact evaluation gives $v_5(Z_{23}(22)) = 292$ (unit $2 \pmod 5$), violating both the naive bound $B(23, 22) = 297$ and the linear wall floor $297 - \lfloor 24/5 \rfloor = 293$ by $-1$.

### Layer 1 — Why `292` Instead of `293`? (Mode Overtaking by $d = 25$)
In the $K = 23$ filtered sum $\sum_{d \ge 24} G_d \cdot (\dots)$, the leading mode $d = 24$ contributes order $g_5(24) = 24 - v_5(24!) = 24 - 4 = 20$ (giving $273 + 20 = 293$), while the **next** mode $d = 25$ contributes $g_5(25) = 25 - v_5(25!) = 25 - 6 = 19$ (giving $273 + 19 = 292$). Because $G_{25}$ carries non-zero leading unit $4 \not\equiv 0 \pmod 5$ (no accidental cancellation at $m = 0$), mode $d = 25$ strictly dominates mode $d = 24$.

### Layer 2 — Why Does $G_{25}$ Have $v_5(25!) = 6$ Instead of $5$? (Exponentiation Overcomes Squarefree Bernoulli Poles)
In `LPI-93`, the $K = p - 1$ pole came linearly from Clausen–von Staudt: $v_p(B_{p-1}) = -1$, creating a single $p^{-1}$ denominator at degree $d = p$ in $\log T(u)$. Crucially, **Clausen–von Staudt denominators are squarefree** (at most $p^1$ for every $B_{2k}$!). If the generating series were additive, no $p^2$ carry cliff would ever occur.
The $p^2$ cliff occurs because $T(u) = \exp(\log T(u))$ is **multiplicative**: the single pole $L_p u^p$ with $v_p(L_p) = -1$ raises to the $p$-th power as
$$\frac{(L_p u^p)^p}{p!} = \frac{L_p^p}{p!} u^{p^2}.$$
The numerator $L_p^p$ gives valuation $-p$ (the linear floor), and the **factorial denominator $1/p!$** injects an extra valuation $-v_p(p!) = -1$ — creating the carry surplus $+1$!

### Layer 3 — Why Does $v_p(d!) = (d - s_p(d))/(p - 1)$ Have Exact Surplus $(p^{k-1} - 1)/(p - 1)$? (Kummer Base-$p$ Carry Counting)
By Legendre's identity (formally proved axiom-free in `LegendreCarryWalls.lean`),
$$(p - 1) v_p(d!) + s_p(d) = d.$$
Equivalently, $v_p(d!)$ counts the **exact total number of base-$p$ carries** when adding $1$ repeatedly $d$ times (or by Kummer's theorem, when multiplying multinomial factors). The linear approximation $\lfloor d / p \rfloor$ counts only **first-digit carries** (carries from the $p^0$ place to the $p^1$ place). The exact carry surplus is
$$v_p(d!) - \left\lfloor \frac{d}{p} \right\rfloor = v_p\!\left(\left\lfloor \frac{d}{p} \right\rfloor!\right),$$
which counts **cascading higher-order carries** ($p^1 \to p^2 \to \dots \to p^{k-1}$). At $d = p^k$, base-$p$ representation is $10\dots0_p$, achieving the absolute minimum digit sum $s_p(p^k) = 1$ and the maximal carry cascade:
$$\text{surplus}(p^k) = \frac{p^{k-1} - 1}{p - 1} = 1 + p + p^2 + \dots + p^{k-2}.$$
Thus:
- $k = 1$ ($d = p$): surplus $= 0$ (linear floor exact).
- $k = 2$ ($d = p^2$): surplus $= 1$ for **every** prime $p$ (universal $-1$ cliff at $K = p^2 - 2$).
- $k = 3$ ($d = p^3$): surplus $= p + 1$ ($4$ at $p = 3$, $6$ at $p = 5$, $8$ at $p = 7$), telegraphing at $K = p^3 - 3$.

### Layer 4 — Algebraic & Analytic Bedrock (STOP HERE — Zero Metaphysics)
Three exact mathematical bedrocks govern the full tower and its boundary anomalies:
1. **Dwork / Artin–Hasse Convergence Radius $p^{-1/(p-1)}$:** Rewriting Legendre's identity directly for the Newton order gives
   $$g_p(d) = d - v_p(d!) = \frac{p - 2}{p - 1} d + \frac{s_p(d)}{p - 1}.$$
   The slope $1 - \frac{1}{p - 1} = \frac{p - 2}{p - 1}$ is the exact valuation of $p^d / d!$ — i.e., the radius of convergence $|u|_p < p^{-1/(p-1)}$ of the $p$-adic exponential $\exp(u) = \sum u^d/d!$ (and the exact reason Artin–Hasse $\exp(\sum u^{p^r}/p^r)$ cancels those poles by adding Frobenius lifts at $p^k$). Because $s_p(d) \ge 1$ with equality iff $d = p^k$, the supporting line $(p - 1) y = (p - 2) x + 1$ is **exact and unbreakable** — no higher power $p^k$ ever breaks below slope $(p - 2)/(p - 1)$.
2. **Genus-1 CM Hasse Invariant & Universal Non-Cancellation ($1 - a_p \not\equiv 0 \pmod p$):** In genus-1 CM families ($s \in \{3, 4, 6\}$), the elliptic curve $E_s / \mathbb{F}_p$ has rational $2$-torsion, forcing $a_p = t_s$ to be **even**. By the Hasse bound $|a_p| < 2\sqrt{p}$, for all $p \ge 7$ we have $|a_p| < p - 1$, hence $1 - a_p \notin p\mathbb{Z}$ (and at $p = 5$, $a_5 \in \{0, -2\} \implies 1 - a_5 \in \{1, 3\} \not\equiv 0 \pmod 5$). Therefore, the Frobenius polynomial evaluation $Q_K(t_s)$ at the critical mode $d = K + 1$ NEVER vanishes mod $p$: supersingular Hasse vanishing ($a_p \equiv 0$) can NEVER suppress or shift the $K = p - 1$ or $p^2$ cliffs; it modifies only the **leading unit mod $p$** on the tropical boundary $d = K + 1$ by the exact factor $(1 - a_p) \bmod p$.
3. **Boundary-Vanishing Antipodal Quotient (`H4`):** For $s = 1$, $m = 1$ enforces exact parity vanishing $S(x; 1, 1, -4) = 0$ for all odd $x$, lifting $v_5(Z_{23}(22))$ uniformly by $292 + v_5(m - 1)$ around $m = 1$. For $s = 2$, $m \equiv 3 \pmod 5$ (at $p = 5$) and $m \equiv 6 \pmod 7$ (at $p = 7$) lie inside the $w_1 \equiv (0, 0) \pmod p$ boundary locus and annihilate the entire wall tower through $K = 24$ ($+5$ at $K = 23$, $+7$ at $K = 24$) and $K = 16$, whereas at $p = 11$ ($m \equiv 2 \pmod{11}$) cancellation is single-order at $K = 10$ only and at $p = 13$ no residue class cancels at $K = 12$.

### Future-Back Inversion (SOP-27)
Standing in the solved future where $g_p(d) = \frac{p-2}{p-1} d + \frac{s_p(d)}{p-1}$ is taken as the primitive object:
- **Obvious defect in the old framing:** Writing the wall deficit as $\lfloor (K+1)/p \rfloor$ (an $O(1/p)$ linear approximation) treated the $p$-adic exponential as if its radius of convergence were $p^{-1/p}$ instead of $p^{-1/(p-1)}$. The true asymptotic deficit rate per step is $\frac{1}{p - 1}$, NOT $\frac{1}{p}$! The gap $\frac{1}{p - 1} - \frac{1}{p} = \frac{1}{p(p - 1)}$ accumulates to $1$ at $d = p^2$ and to $\frac{p^{k-1} - 1}{p - 1}$ at $d = p^k$.
- **Natural exact predictor:** Replace the broken linear floor $M - \lfloor M / p \rfloor$ with the exact Legendre-carry minimum
  $$G_p^{\min}(K) := \min_{d \ge K + 1} \left(d - v_p(d!)\right) = \min_{d \ge K + 1} \frac{(p - 2) d + s_p(d)}{p - 1}.$$
  Because $g_p(d) \ge \frac{(p - 2) d + 1}{p - 1}$, the minimum over all $d \ge K + 1$ is ALWAYS attained within a finite window $K + 1 \le d \le p^{\lceil \log_p(K + 1) \rceil}$ — making $G_p^{\min}(K)$ an exact, $O(\log_p K)$-time closed-form law across every $p^k$ cliff!

---

## Stage 3 — Summary of `H1..H5` Excavations & Honest Falsifications

All numbers verified with 100% exact `int`/`Fraction` arithmetic in `verify_p2_legendre_walls.py` (`P2_LEGENDRE_WALLS_CERT.json`):

1. **`H1` (Legendre-Carry Tower across $p^2$ and $p^3$):**
   - **`p = 5`:** Zero breaks for $K \le 22$; exact $-1$ cliff at $K = 23$ (`[292, 2]` vs floor `293`, naive `297`) and $K = 24$ (`[316, 3]` vs `317`, naive `322`); **Frobenius-coin rebound** at $K = 25$ (`+1` above linear floor, tying winners `d = 26, 28`), `0` at $K = 26$, `-1` at $K = 27 = 5^2 + 2$ (`winner = [28]` from $L_5^5/5! \cdot L_3$), and `-1` at $K = 28, 29$; **$p^3$ cliff at $d = 125$** (`v_5(125!) = 31`, `order 94`, `surplus = 6`, `unit = 1`), telegraphing at **$K = 122 = 5^3 - 3$** (`diff = -5`, reaching `-6` at $K = 124$).
   - **`p = 7`:** Zero breaks for $K \le 46$; exact $p^2$ cliff at **$K = 47 = 7^2 - 2$** (`d = 49, v_7(49!) = 8, order 41, unit 3, surplus 1`, `1166` vs floor `1167`, naive `1173`) and $K = 48$; exact mirror rebound at $K = 49$ (`+1`, `winners = [50, 52]`), `0` at $K = 50$, `-1` at $K = 51$ (`winner = [52]`).
   - **`p = 3`:** $K = 7, 8 \to d = 9$ (`order 5`, `surplus 1`, `diff = -1`); $K = 16, 17 \to d = 18$ (`order 10`, `surplus 2`, `diff = -2`); **$K = 24, 25, 26 \to d = 27 = 3^3$ (`v_3(27!) = 13, order 14, unit 2, surplus 4, diff = -3, -4, -4`)**.
   - **Direct `p = 11` & `p = 13`:** $p = 11, K = 10, r = 9 \to 62$ vs $63$ (no drops $K \le 9$); $p = 13, K = 12, r = 11 \to 87$ vs $88$ (no drops $K \le 11$).
2. **`H2` (Genus-1 CM $s \in \{3, 4, 6\}$ Ordinary vs Supersingular + $p^2$ Cliff):**
   - Verified universal non-cancellation $1 - a_p \not\equiv 0 \pmod p$ for all 24 primes $5 \le p \le 101$ and proved algebraically via rational $2$-torsion + Hasse bound.
   - Direct $p = 11$ CM (all three supersingular $t = 0$): ALL THREE hit `171 vs 172` (`deficit = 1`) at $K = 10, r = 28$.
   - Exact $p = 5, m = 0$ CM $p^2$ cliff: at $K = 23, r = 68$, ALL THREE hit **`867 vs floor 868`** (CM base `872`, identical unit `2`, off $\Sigma_{\mathrm{trop}}$); at $K = 24, r = 71$, ALL THREE hit **`940 vs floor 941`** (CM base `946`) with exact leading-unit split **`3` (supersingular $s = 3, 6$) vs `4` (ordinary $s = 4$, scaled by $1 - a_5 = 3 \pmod 5$ on $\Sigma_{\mathrm{trop}}$)**.
   - Honest Law-4 scope note: at $m = 0$, $\binom{sk}{sk} = 1$, so the sequence itself is the pure central-binomial sequence filtered by $D_K \prod Q_j(t_s)$, whereas $m = 1$ (verified directly through $K = 9$ at $p = 5$ and $K = p - 1$ at $p = 5, 7, 11$) probes the genuine $s$-dependent CM binomials.
3. **`H3` (Honest Convexity Correction — Exact Collinearity!):**
   - **FALSIFIED NAIVE CLAIM:** Consecutive segments $(p^k, y_k) \to (p^{k+1}, y_{k+1})$ do **NOT** strictly decrease in slope! Because $(p - 1) y_k = (p - 2) p^k + 1$, every consecutive segment has **identical constant slope $\frac{p - 2}{p - 1}$** — all prime-power points $(p^k, y_k)$ are **strictly collinear**!
   - What strictly decreases toward $\frac{p - 2}{p - 1}$ are the **origin-anchored chords** $(0, 0) \to (p^k, y_k)$, with slope $\frac{p - 2}{p - 1} + \frac{1}{(p - 1) p^k}$.
   - On the active hull starting at $(3, 3)$ ($p \ge 5$), there is a single strictly convex corner at $(p, p - 1)$ (initial slope $\frac{p - 4}{p - 3} < \frac{p - 2}{p - 1}$), followed by the collinear ray through $(p^k, y_k)$.
   - Closest off-power near-misses are precisely integers with $s_p(d) = 2$ ($2p^k$ and $p^j + p^k$), lying at exact vertical distance $\frac{1}{p - 1}$ above the supporting line.
4. **`H4` (Twin-Axis Antipodes & Full-Tower `s = 2` Annihilation):**
   - **$s = 1, p = 5, K = 23, r = 22$:** $m \not\equiv 1 \pmod 5 \implies 292$; $m = 1, n = 1 \implies 0$ identically for all odd $x$ (even $n = 2$ snaps back to `[292, 2]`); $m \equiv 1 \pmod 5, m \ne 1 \implies v_5 = 292 + v_5(m - 1)$ with unit $3 \cdot ((m-1)/5^{v_5}) \bmod 5$.
   - **$s = 2$ Full-Tower Annihilation (New Discovery!):** At $p = 5$, EVERY $m \equiv 3 \pmod 5$ lifts $K = 23$ by `$+5$` (`292 -> [297, 3]`, exact naive bound) and $K = 24$ by `$+7$` (`316 -> [323, 1]`, above naive `322`), annihilating every wall $K = 4, 9, 14, 19, 23, 24$. At $p = 7$, EVERY $m \equiv 6 \pmod 7$ annihilates $K = 6$ and $K = 13$ (zero negative deficits through $K = 16$). By contrast, at $p = 11$, $m \equiv 2 \pmod{11}$ cancels at $K = 10$ ONLY (walls return at $K = 11, 12, 13$), and at $p = 13$ ALL 13 residue classes drop to `87` at $K = 12$. Mechanism for why $p = 5$ ($-2$) and $p = 7$ ($-1$) annihilate full towers while $p = 11, 13$ do not is explicitly recorded as an open problem.
5. **`H5` (Strict Law-5 Cross-Track Classification):**
   - `TropicalValuationCone` ($\Sigma_{\mathrm{trop}}$): `EXACT_ISOMORPHISM`.
   - Dwork / Artin–Hasse radius $p^{-1/(p-1)}$ & Kummer carries: `EXACT_ISOMORPHISM`.
   - Clausen–von Staudt Bernoulli denominators: `STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION` (squarefree $\le p^1$ vs exponential $L_p^p / p!$).
   - Euclidean lattice quantization (`SiliQuant`): `REJECTED_VOCAB_SMUGGLING` (ultrametric $\mathbb{Q}_p$ vs Archimedean $\ell_2$).
