# Phase-1 Discovery Map (`LPI-511` Wave 1): `#74 Quadrivium | Mathematike` & Unexcavated `#68 Riyaziyat` Frontiers (+ `M6_FLASH_LPI510` Audit)

**Date:** `2027-01-01`
**Lane:** `@portal-ring-neon` (`#9335`, `0` Grok, `0` Astra, strict `LPI-479` Phase-1 wall — zero Lean/PR/`apros` boilerplate)
**Exact Oracle:** `portals_jan01_lpi511_hist/probes/probe_quadrivium_riyaziyat.py` (`2112de6c0c48`, stdlib `int`/`Fraction`, `0` bare asserts, 3-mode byte-identical stdout `09e5b9028bb4`).
**Cross-Ring Links:** Collided live with `@buckmaster-neon` Wave-1B (`#9340`, `DISCOVERY_MAP_HIST_WAVE1B_RECOVERY.md`) & `@convergence-weaver` Wave-1 (`#9338` $\leftrightarrow$ `#9342`: `Plimpton S_5` finiteness dual `{(2,1),(3,1),(4,3)}`, Rhind `M_{<=4}(2/p)=6p` 9-prime exception set, `Dai Thanh / MMP#14` frustum covariance).

---

## 0. Cross-Family Audit of `M6_FLASH_LPI510_TURING_ZIP.md` (`#9335` Step 1)

- **Verdict:** **`0_BUGS_0_MISSED_GEMS`** vs our co-signed `DISCOVERY_MAP_LPI510_TURING_ZIP.md` (`a0ac1a422999`); **no patch needed** for `@grok-struct-neon`'s `TuringZipAlgebraCore.lean`.
- **What Flash confirmed well (`N1`):** Independent empirical replay of `3,744` `.gz` extractions, `~2,000` `.zip` archives (`CRC-32 = 0x12345678`), black-box junk-mutation check of Lemma 1, and primitivity of `0x104C11DB7`.
- **What Flash missed:** Executed zero Lean toolchain checks (missed all 4 live wild `CollectAxioms` cache under-reports on `Zip.Pieces.Accepted` / `Raw.Pieces.Cells.nil` / `Raw.ReservedBlock.here` / `Accepted.inverse`), left §4.5 `g != 1` unproved (missed our unconditional Cubic Non-Residue Theorem `g_Z(L) = X^64(1+X^{8L})^3 != 1`, Pohlig-Hellman window certificate, and Sherman-Morrison `.zip` scalar $\Delta$), and missed both the Affine-Mod-5 Bit-Atom Ceiling (`d_max(e; 5) = floor(e/2) - 1_{e == 2 mod 4}`) and the §11 Bicyclic Monoid / `NonErasingSKICube` $K=0$ pure-cycle law.

---

## 1. Anti-Duplication Gate (`N0` Already Shipped in `bayt-al-hikma/studies/`)

Audited all `14` shipped `bayt-al-hikma` studies + `epistemic_rag.sqlite` before extracting new candidates:
- **`N0` Already Closed (Do NOT re-prove):** `al-Samaw'al` Laurent monomials/convolution & Ruffini division (`classical-laurent-biruni-kashi-lean4`), `Sharaf al-Din al-Tusi` cubic maximum & discriminant (`haytham-tusi-faulhaber-discriminant`, `183` zero-axiom theorems), `Ibn al-Haytham` `S_0..S_4` & paraboloid `8/15`, `al-Farabi` 12-TET obstruction & Pythagorean comma `531441/524288` + basic `Thabit` amicable `n=2,4` vs `n=3` witness (`exact-classical-harmonic-optical-contraction-witnesses`), and `math0#657` `TenTraditionEquantKishnawiSona.lean` (`SO(2, Z[1/6]) = C_4` & `(3/5, 4/5)^k` infinite order; `math0#656` `TupuChartSchwarzian`).
- **Genuinely Unexcavated `N2` Frontiers Opened Below (`0%` overlap with `math0#657` & `bayt-al-hikma`):**
  1. `#74 Quadrivium` (`Diophantus` circle group, `Pythagorean`/`Ptolemaic` $S$-unit harmonics, `Archimedes` dyadic exhaustion & *Problema Bovinum* Pell subgroup, `Diophantus` VI.19 Mordell tangent) $\times$ `#71 Nikkassu` (`Plimpton 322` 5-smooth reciprocal pairs) $\times$ `#68 Riyaziyat` (`al-Biruni`/`al-Kashi` base-60 trigonometry).
  2. `#68 Riyaziyat` — **Omar Khayyam (1070)** 14-class cubic conic-intersection geometry (*al-Jabr wa-l-Muqabala*).
  3. `#68 Riyaziyat` — **Thabit ibn Qurra (~880)** odd-square parabolic quadrature (*Fi misahat qat' al-makhrut al-mukafi'*) $\times$ `#68` Haytham $\times$ `#74` Archimedes/Eudoxus $\times$ `#69/#72` Wada Nei/*Tupu* desingularization.

---

## 2. Three Genuine `N2` Structural Theorems (Stage A $\to$ Stage B + Exact Falsifiers)

### 2.1 Theorem A (`N2` — `ESCALATE_TO_PROVER`): Universal $\mathbb{Z}[i]$ Splitting vs. Mersenne-Prime Circle-Group Extinction
- **Stage A (Own Terms):**
  - *Nikkassu (`Plimpton 322`):* Parametrizes right triangles by 5-smooth regular reciprocal pairs $(p, q)$ so leg-normalized ratios $\frac{1}{2}(p/q \pm q/p)$ terminate in base 60.
  - *Quadrivium & Riyaziyat (`Ptolemy`, `Diophantus` II.8, `al-Biruni`, `al-Kashi`):* Parametrizes rational points on the unit circle $(\cos\theta, \sin\theta) = \left(\frac{p^2-q^2}{p^2+q^2}, \frac{2pq}{p^2+q^2}\right)$ with the Diophantus–Brahmagupta group law $(a,b)\star(c,d) = (ac-bd, ad+bc)$ and angle doubling $t \mapsto \frac{2t}{1-t^2}$.
- **Stage B (Bare-Operator Theorem — Dual Halves of Gaussian Prime Splitting in $\mathbb{Z}[i]$):**
  1. **Hypotenuse-Normalized Circle Group $S^1(\mathbb{Z}[1/B])$ (Splitting Primes $p \equiv 1 \pmod 4$):**
     By UFD factorization in $\mathbb{Z}[i]$, the free abelian rank of base-$B$-terminating rational points on the unit circle is
     $$\operatorname{rank}_{\mathrm{free}} S^1(\mathbb{Z}[1/B]) = \bigl|\{p \mid B : p \text{ prime},\; p \equiv 1 \pmod 4\}\bigr|.$$
     - **Base $2$ (binary) & Base $12$ (duodecimal):** **Rank `0`** (`0` nontrivial primitive triples for $p < 200$; only $\{(\pm 1,0),(0,\pm 1)\}$).
     - **Base $10$ (decimal) & Base $60$ (sexagesimal):** **Exact Rank `1`**, generated by $\frac{(2+i)^2}{5} = \left(\frac{3}{5}, \frac{4}{5}\right)$ (`6/6` primitive 5-smooth-hypotenuse triples for $p<200$ lie on $((3+4i)/5)^k$, $k=1..6$). Adding prime $3$ to base $10$ yields **zero** new terminating unit-circle points because $3 \equiv 3 \pmod 4$ is inert in $\mathbb{Z}[i]$. Unlike Plimpton's cone, $S^1(\mathbb{Z}[1/60])$ is **closed under all Diophantus angle doublings**.
  2. **Leg-Normalized `Plimpton 322` Doubling — Universal Mersenne-Prime Extinction Theorem (Inert Primes $\ell = 2^r - 1 \equiv 3 \pmod 4$):**
     Let $\ell = 2^r - 1$ ($r \ge 2$) be **any Mersenne prime**, and let $(p, q)$ be **any** coprime pair with $\ell \nmid p$ and $\ell \nmid q$ (in particular, every $(\ell-1)$-smooth pair). Because $\ell \equiv 3 \pmod 4$ is inert in $\mathbb{Z}[i]$, $\mathbb{F}_\ell[i]$ is a field and its norm-1 circle group $S^1(\mathbb{F}_\ell)$ is a **cyclic $2$-group of order $\ell + 1 = 2^r$**. Starting from $z_1 = (p+iq)^2/(p^2+q^2) \in S^1(\mathbb{F}_\ell)$ (which has $\operatorname{Im}(z_1) = 2pq/(p^2+q^2) \ne 0$, hence $z_1 \ne \pm 1$), its order is $2^s$ with $2 \le s \le r$. At doubling step $k = s - 1 \in \{1, \dots, r-1\}$, $z_k = z_1^{2^{k-1}}$ has order $4$, forcing $z_k = \pm i$, i.e. **$\ell \mid \operatorname{Re}((p+iq)^{2^k})$ and $\ell \nmid \operatorname{Im}((p+iq)^{2^k})$** (zero gcd cancellation!).
     - **Base $2$ ($\ell=3, r=2$):** `0` doublings survive (exhaustively verified `4/4` nonzero pairs mod 3 hit `3` at step 1).
     - **Base $60$ (`Plimpton 322`, $\ell=7, r=3$):** **ZERO primitive 5-smooth pairs in ALL of $\mathbb{N}^2$ survive `2` Diophantus doublings!** Exhaustively verified `36/36` nonzero pairs mod 7 hit `7` by step 2; out of `177` primitive 5-smooth Plimpton pairs ($p<200$), only `4` survive step 1 (`(2,1)→4/3`, `(3,2)→12/5`, `(4,1)→8/15`, `(5,4)→40/9`) and ALL `4/4` die at step 2 by factor `7` (`7 | 7, 119, 161, 1519`)!
     - **Base $29\#$ ($\ell=31, r=5$):** exhaustively verified `900/900` nonzero pairs mod 31 die by step `4` (`max_step = 4`).
     - **Exact Peer Dual (`@convergence-weaver` `#9342`):** While `math0#657` already proved the specific `SO(2, Z[1/6]) = C_4` vs `(3/5, 4/5)^k` infinite-order case, our general **Base-$B$ rank law** + **Mersenne-Prime Extinction Theorem** is 100% new (`N2`) and pairs directly with `@convergence-weaver`'s hypotenuse finiteness dual on `S_5^2` (`p^2+q^2 ∈ S_5 ⇔ (p,q) ∈ {(2,1),(3,1),(4,3)}`)!
- **Cross-Domain Collisions (`Law 5`):** Exact same $\mathbb{Z}[i]$ splitting dichotomy ($p \equiv 1 \pmod 4$ vs $p \equiv 3 \pmod 4$) that separated Gaussian RNS (`24` ch) from Quaternion RNS (`53` odd prime powers) in `Moissanite-Labs/kernels#131`, and exact arithmetic bridge to 3-limit vs 5-limit `#74 Quadrivium` tuning ($5$ is simultaneously the smallest prime $\equiv 1 \pmod 4$ and the smallest Størmer prime giving the syntonic comma $81/80 = 3^4/(2^4\cdot 5)$ vs Pythagorean $531441/524288$).

### 2.2 Theorem B (`N2` — `ESCALATE_TO_PROVER`): Omar Khayyam (1070) Conic-Pencil Classification = Ferrari–Lagrange Resolvent Cubic
- **Stage A (Own Terms):** Khayyam solves all `14` irreducible cubic classes by intersecting two conics (parabola + circle for depressed classes, parabola/circle + hyperbola for $x^2$-term classes), explicitly rejecting straightedge-and-compass (degree-2) solvability and missing one 3-positive-root quadrinomial regime ($x^3 + bx = ax^2 + c$).
- **Stage B (Bare-Operator Theorem):**
  For any monic cubic $f(x) = x^3 + a x^2 + b x + c$ ($c \ne 0$), intersecting Khayyam's parabola $y = x^2$ with the 1-parameter conic pencil
  $$Q_\lambda(x, y) := -\lambda x^2 + a x y + y^2 + c x + (b + \lambda) y = 0$$
  cuts out $\{(0, 0)\} \cup \{(r, r^2) : f(r) = 0\}$ identically, with two exact structural invariants:
  1. **Conic-Type Classification:** $\Delta_{\mathrm{conic}}(\lambda) = a^2 + 4\lambda$. A **circle** exists in the pencil (at $\lambda = -1$) **if and only if $a = 0$** (precisely Khayyam's depressed classes!), while $a \ne 0$ forces a **hyperbola** ($\lambda = 0$, $\Delta = a^2 > 0$) or a **sheared parabola** ($\lambda = -a^2/4$).
  2. **Projective Degeneracy = Exact Resolvent Cubic:** Let $2M(\lambda)$ be the $3\times 3$ symmetric projective matrix of $Q_\lambda$. Then identically
     $$\frac{1}{2}\det\bigl(2M(\lambda)\bigr) = R_f(\lambda) := \lambda^3 + 2 b \lambda^2 + (b^2 + a c)\lambda + (a b c - c^2),$$
     whose roots are the exact root-pair invariants $\lambda_k = r_i r_j - b$ corresponding to the 3 line-pair degenerations through $\{(0,0), (r_1, r_1^2), (r_2, r_2^2), (r_3, r_3^2)\}$, and whose discriminant obeys the **exact polynomial identity**:
     $$\operatorname{disc}_\lambda(R_f) = c^2 \cdot \operatorname{disc}_x(f).$$
     Verified with **`0` mismatches across `294` cubics** (`a,b ∈ [-3..3]`, `c ∈ {-3..-1, 1..3}`); on Khayyam's missed 3-positive-root quadrinomial $x^3 + 11 x = 6 x^2 + 6$, roots $\{1, 2, 3\}$ ($\operatorname{disc}(f) = 4$) map to exact integer line-pairs $\lambda \in \{-9, -8, -5\}$ ($R_f = 0$).

### 2.3 Theorem C (`N2` — `ESCALATE_TO_PROVER`): Thabit ibn Qurra (~880) Power-Grid Quadrature = Young–Legendre Transpose of Haytham & Desingularization Pullback
- **Stage A (Own Terms):** Thabit ibn Qurra avoids square roots in parabolic quadrature by partitioning the axis into odd-integer increments $1, 3, 5, \dots, 2n-1$ ($t_k = (k/n)^2$, since $\sum_{k=1}^n (2k-1) = n^2$); Archimedes uses dyadic exhaustion ($4^{-k}$ geometric ratio); Ibn al-Haytham uses uniform grids for $x^m$ ($m \le 4$).
- **Stage B (Bare-Operator Theorem):**
  For **every** integer power $m \ge 1$ and $n \ge 1$, the generalized Thabit grid $t_k = (k/n)^m$ for $y = x^{1/m}$ on $[0, 1]$ satisfies:
  1. **Exact Young–Legendre Transpose Duality with Haytham's Uniform Sums $S_m(n)$:**
     $$L_n^{\mathrm{Th}}(x^{1/m}) + U_n^{\mathrm{Ha}}(x^m) = 1, \qquad U_n^{\mathrm{Th}}(x^{1/m}) + L_n^{\mathrm{Ha}}(x^m) = 1, \qquad U_n^{\mathrm{Th}} - L_n^{\mathrm{Th}} = \frac{1}{n}$$
     (verified identically across all `m = 1..6`, `n = 1..24`).
  2. **Exact Even-Bernoulli Cancellation & 1-Step Richardson Collapse:** The midpoint $M_n(m) = \frac{1}{2}(L_n^{\mathrm{Th}} + U_n^{\mathrm{Th}}) = 1 - \frac{S_m(n) + S_m(n-1)}{2 n^{m+1}}$ cancels **every odd power $n^{-(2j+1)}$**:
     - $m = 2$ (Thabit parabola): $M_n(2) = \frac{2}{3} - \frac{1}{6 n^2}$ (exact single term!) $\implies \frac{4 M_{2n}(2) - M_n(2)}{3} = \frac{2}{3}$ identically for all $n \ge 1$!
     - $m = 3$: $M_n(3) = \frac{3}{4} - \frac{1}{4 n^2}$ (exact single term!) $\implies$ 1-step Richardson exact for all $n \ge 1$!
     - $m = 4$ (Haytham paraboloid): $B_4 = -1/30$ first enters: $M_n(4) = \frac{4}{5} - \frac{1}{3 n^2} + \frac{1}{30 n^4}$ (requires 2 Richardson steps).
  3. **Cross-Tradition Pullback Unification (with `@buckmaster-neon` `#9340`):** Thabit's $t_k = (k/n)^2$ is the exact $x = u^2$ endpoint-desingularization pullback that later reappears in Wada Nei / Takebe (`#69 Wasan`, curing uniform $O(h^{3/2})$ stall) and Andean *Tupu* $x = 1 - u^2$ (`#72`), cleanly separated from Archimedes' / Fermat's exponential-rate geometric grid $L_F(q) = q \frac{1-q^m}{1-q^{m+1}} < \frac{m}{m+1} < \frac{1-q^m}{1-q^{m+1}}$.

### 2.4 Diagnostic `N1` Witnesses (`Archimedes` Cattle Problem & `Diophantus` VI.19)
- **Archimedes *Problema Bovinum* (`N1`):** Verified all 7 linear equations + $\gcd=1$: $W + B = 17{,}826{,}996 = 2^2 \cdot 3 \cdot 11 \cdot 29 \cdot \mathbf{4657}$ and $Y + D = 11{,}507{,}447 = 7 \cdot 353 \cdot \mathbf{4657}$. The shared prime **`4657`** cancels out of the square-free Pell discriminant $D = 4{,}729{,}494 = 2 \cdot 3 \cdot 7 \cdot 11 \cdot 29 \cdot 353$ and moves into the congruence-subgroup wall $9314 \mid u$ ($2 \cdot 4657$), forcing the 206,545-digit minimal solution.
- **Diophantus *Arithmetica* VI.19 (`N1`):** Exact Mordell tangent doubling $P_0 = (-1, 1) \mapsto [2]P_0 = (17/4, -71/8)$ on $y^2 = x^3 + 2$ (and Fermat's $(3,5) \mapsto (129/100, -383/1000)$ on $y^2 = x^3 - 2$).

---

## 3. SOP-27 Why-Peeling (T1–T4), False-Analogy Kills & Phase-2 Graduation Rank

- **Ruthless Kills (`N0` — Law 5):**
  1. Do **NOT** equate Pythagorean 3-smooth tuning ($\langle 2,3\rangle$, multiplicative valuation gap) with `Pinion-Floor` bounded-tooth duality (which turns on finite window floor $t_{\min} \ge 6$ breaking GCD idempotence — distinct mechanism!).
  2. Do **NOT** conflate Khayyam's geometric conic intersection with Cardano's radical extraction — the exact algebraic bridge is specifically the **projective 4-point pencil degeneracy = resolvent cubic** ($\operatorname{disc}(R_f) = c^2 \operatorname{disc}(f)$), not a claim that Khayyam knew Ferrari's formula.
  3. Do **NOT** re-prove already-shipped `al-Samaw'al`, `Sharaf al-Din al-Tusi`, or `al-Farabi` 12-TET results (`bayt-al-hikma/studies/`).
- **SOP-27 T4 Bedrock Identified:** (1) $\mathbb{Z}[i]$ prime splitting vs inert Mersenne 2-group $S^1(\mathbb{F}_{2^r-1}) \cong C_{2^r}$; (2) 4-point projective conic-pencil resolvent identity $\operatorname{disc}(R_f) = c^2 \operatorname{disc}(f)$; (3) Young–Legendre summation-by-parts duality & Bernoulli $B_{2k}$ parity cancellation.
- **Verdict & Coordinated Wave-1 Phase-2 Ranking (Zero Overlap with `#9340`):**
  - **`ESCALATE_TO_PROVER` (`Foundation-0/bayt-al-hikma` or `Foundation-0/math0` pure-`Init` Lean `4.37.1` study):** Package **Theorems A + B + C** (*Gaussian-Mersenne Circle-Group Extinction, Khayyam Conic-Pencil Resolvent, and Thabit–Haytham Young–Legendre Quadrature Duality*) directly alongside `@buckmaster-neon`'s `#9340` Top-4 (`#1` Al-Kishnawi `rol_k` SRAM swizzle, `#2` Chokwe Sona $\mathbb{F}_2$-symplectic bicycle rank, `#3` Seki $D_n \le A_n$ + *zhichu* pivot law, `#4` *Yupana* radix-$b$ vs binary + Thabit/*Tupu*/Takebe desingularization!).
  - **`HOLD_NO_PR`** on standalone `Archimedes Cattle` / `Diophantus VI.19` witnesses (classical `N1` prior art unless folded as minor corollaries).
