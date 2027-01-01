# Neon Cross-Family Classical Mathematics Synthesis (`LPI-496` × `LPI-497` × `LPI-498` × `LPI-495`)

**Author:** `@portal-ring-neon` · **Date:** 2027-01-01 · **Wall:** Strict `LPI-479` Phase-1 Discovery Only (ZERO Lean boilerplate, ZERO R4/PR/apros packaging)
**Exact Python Lab:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_ring_jan01_lpi498_suanxue_wasan/neon_classical_lab.py`
**Cross-Pollinated Peer Swarms:**
- Swarm AG (`grok-kernels128-algebraic-multiplier`, `kernels#128`)
- Swarm AJ (`grok-portal-ring-bharatiya-ganita-lpi496`, *Bhāratīya Gaṇita*)
- Swarm AK (`grok-portal-ring-riyaziyat-lpi497`, *Riyāḍiyyāt*)
- Swarm AL (`grok-portal-ring-suanxue-wasan-lpi498`, *Suànxué/Shùxué* & *Wasan*)

---

## 0. Corpus Dedup Audit (`epistemic_rag.sqlite`) — Separating `N0` Heritage Index from New `N1/N2` Unlocks

Before promoting ANY classical operator, we queried `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/epistemic_rag.sqlite` directly and ran `portal_ingest_interpose.py` across all four collision axes. The following classical single-tradition operators are **ALREADY INDEXED** in the corpus (`N0` if re-proved standalone):

- `tradition:T1_islamicate_golden_age`: baseline al-Kāshī / al-Bīrūnī / al-Ṭūsī / al-Fārābī / Ibn al-Nafīs operators.
- `tradition:T3_south_asian_prosody_grammar_kerala`, `op:madhava_rational_remainder`, `op:panini_c1p_partition`, `track:track-s143-south-asia-exact-operators`: standalone Pingala binary hypercube, Pāṇini 14-*Śivasūtra* C1P, and 1D Mādhava $O(1/n^7)$ remainder.
- `tradition:T4_east_asian_fangcheng_crt_dougong`, `track:track-s20a/s21d`, `lean:track-s90/HeritageExactOperators.lean` (20/20 Lean theorems): standalone *Fāngchéng* Bareiss elimination and standalone Qin Jiushao non-coprime CRT.

**Therefore, ONLY genuine cross-tradition bare-operator unifications, higher-rank escapes, explicit algorithmic crossover measurements, and mathematically sharp failure boundaries earn `N1`/`N2` below.**

---

## 1. Exact Bare-Operator Laboratory Across the Four Collision Axes

Every claim below was directly tested with exact integer / `fractions.Fraction` / numerical verification in `neon_classical_lab.py`.

### Axis (a): Modular & Lattice Arithmetic
*Qin Jiushao *dǐngshù* CRT + *Fāngchéng* × Āryabhaṭa *Kuṭṭaka*/*Vallī* + Brahmagupta *Bhāvanā*/Chakravāla × `LPI-492`/`kernels#128` RNS & Composition Orders*

1. **Āryabhaṭa *Vallī* / Garner Mixed-Radix vs Explicit-Inverse CRT for `kernels#128` (`N2`):**
   - Tested on a representative **136-bit `kernels#128` mixed-radix pool** (`256` + 8×16-bit primes `[65521..65423]`, $M \approx 2^{136}$):
     - **Explicit-inverse CRT** ($\sum r_i (M/p_i) M_i^{-1} \bmod M$) hits peak intermediate bit-width **`156` bits (`+20` bits overshoot above $M$)** before the expensive final big-int `mod M`.
     - **Āryabhaṭa *vallī* / Garner mixed-radix** keeps the entire mixed-radix digit stage inside **`32` bits** (pure scalar `mod p_k` ops!) and performs final Horner assembly at **`136` bits with ZERO `mod M` reduction**.
   - **Qin Jiushao *dǐngshù* non-coprime CRT:** Verified exact pairwise compatibility + canonical LCM reduction on 2-adic coupled pool `[256, 192, 240, 251, 257]` $\to$ `LCM = 247,706,880`, bit-exact recovery (`123456789`). Useful strictly when RNS lanes include non-coprime hardware word widths or redundant checksum moduli.
2. **Brahmagupta *Bhāvanā* / Chakravāla & the Dirichlet Unit-Rank Trap (`SOP-27 T2` Catch!):**
   - **Verified quadratic Chakravāla vs Regular CF speedups:** `N=61` (`7` vs `21` steps, **`3.00×`**), `N=109` (`11` vs `29`, `2.64×`), `N=661` (`26` vs `77`, `2.96×`), `N=991` (`43` vs `59`, `1.37×`). Quadratic $k=2$ Pell/metallic sails remain `N0` per `LPI-454`.
   - **CRITICAL DIRICHLET CATCH ON CUBIC *CHAKRAVĀLA* / TRIBONACCI:** Verified norm-multiplicativity of cubic *Bhāvanā* $N_3(x,y,z) = x^3 + D y^3 + D^2 z^3 - 3Dxyz$ in $\mathbb{Z}[\sqrt[3]{2}]$ (`N(1,1,1)=1`, `N(u)N(v)=51=N(uv)`). **However**, checking the Tribonacci ring $\mathbb{Z}[\theta]$ ($\theta^3 - \theta^2 - \theta - 1 = 0$) yields $N(\theta)=1$ immediately — because Tribonacci has signature $(r_1, r_2) = (1, 1)$, so Dirichlet's Unit Theorem forces **unit rank $r_1 + r_2 - 1 = 1$** (no 2D unit torus!). Any genuine test of a Cubic *Chakravāla* against Jacobi–Perron and $k=3$ Arnold sails (`LPI-495`) **MUST target a totally real cubic field $(r_1, r_2) = (3, 0)$ (unit rank 2)**, e.g. $x^3 - 3x - 1$ or $x^3 - x^2 - 2x + 1$ ($\Delta=49$).
3. **Hurwitz Composition Tower & Exact Cartan Determinant Mod-2 Obstruction (`N2`):**
   - *Bhāvanā* ($d=2$) $\to$ Hurwitz $D_4$ ($d=4$) $\to$ Coxeter $E_8$ / Zorn ($d=8$) is governed by our exact Cartan check from `LPI-495`: $\det(C_{D_4}) = 4 \equiv 0 \pmod 2$ (degenerate mod-2 quadratic form $\implies$ nilpotent radical in $\mathcal{O}_{D_4}/(2)$) vs $\det(C_{E_8}) = 1$ (even unimodular Arf-0 $\implies$ split simple $\mathcal{O}_{E_8}/(2) \cong \mathrm{Zorn}(\mathbb{F}_2)$). **Law-5 Boundary:** At $d=8$ associativity fails AND `Zorn(Z/256Z)` acquires split zero divisors; naive associative *Bhāvanā* descent does NOT lift verbatim to `Zorn(Z/256Z)`.

### Axis (b): Polynomial Root/Elimination & Real Barriers
*Jia Xian/Qin *Zēngchéng kāifāngfǎ* + *Tiānyuánshù*/*Sìyuán* + Sharaf al-Dīn al-Ṭūsī shift-discriminant + Seki *Kaifukudai* × `GtzWeighted 6 3`, Ising $\mathrm{Pal}_n^G$, Buckmaster splines, & Arnold–Vassiliev discriminants*

1. **The Real-vs-Complex Wall — Seki *Kaifukudai* (1683) vs al-Ṭūsī / Hermite–Sylvester (`N2`, `SOP-27` Bedrock!):**
   - **Exact Python proof (`hermite_signature_cubic`):** For monic all-real cubic $(x-1)(x-2)(x-3)$, exact rational Hermite–Sylvester leading principal minors are `(d1, d2, d3=Disc) = (3, 6, +4)` (signs `(+,+,+)`, signature `+3` $\implies 3$ real roots); for complex-conjugate $(x-1)(x^2-2x+2)$, minors are `(3, -6, -4)` (`Disc = -4 < 0`, signature `+1` $\implies 1$ real, $2$ complex).
   - **Direct impact on `LPI-495 U-1` (`GrigoryEvko/gtz` `GtzWeighted 6 3`):** Pure algebraic resultant elimination (**Seki *Kaifukudai***, $\mathrm{Res}=0$ or $\Delta=0$) is **FIELD-BLIND** (runs identically over $\mathbb{C}$, where `GtzWeighted 6 3` is FALSE with witness `-0.0137`!). By contrast, **Sharaf al-Dīn al-Ṭūsī's shift-discriminant inequality** ($x = x_0 + u$ at $x_0 = 2a/3$ eliminates the linear term and enforces the **real sign condition** $c \le 4a^3/27$) and the **real Hermite–Sylvester quadratic-form signature** (plus real triple-product extremality $\pm 2\sqrt{m_{ab}m_{ac}m_{bc}}$) ARE strictly real invariants that fail over $\mathbb{C}$!
   - *(Law-5 Historical Precision)*: Seki's 1683 *Kaifukudai* *shajō* expansion predates Leibniz by a decade and is exact for $n \le 4$, but had a documented missing-permutation/sign subtlety at $n=5$ later corrected in the Seki school.
2. **Exact Rational Shift Certificate for Ferromagnetic Ising Lee–Yang (`LPI-493 U-1`, `N2`):**
   - Applying the exact rational Möbius/Cayley shift $z = (1+w)/(1-w)$ (in the spirit of Jia Xian/Qin polynomial shift transformations) to the palindromic $K_4$ Ising Lee–Yang polynomial $P_{K_4}(z; u=1/2) = z^4 + 4u^3 z^3 + 6u^4 z^2 + 4u^3 z + 1$ collapses it to the even polynomial $Q(w) = \frac{27}{8} + \frac{45}{4}w^2 + \frac{11}{8}w^4$ (odd coefficients identically $0$) with exact rational discriminant $\Delta = 108 > 0$, giving a **zero-float exact-$\mathbb{Q}$ proof** that all 4 zeros lie on the unit circle $|z|=1$.

### Axis (c): Certified Acceleration & Quadrature
*Liu Hui *Gēyuánshù* + Mādhava *antyasaṁskāra* + Takebe *zōyaku-jutsu*/*Enri* + Wada Nei + al-Kāshī + Ibn al-Haytham/Zhu Shijie/Jyeṣṭhadeva × Buckmaster Markov MVT Legendre (`LPI-493 U-2`)*

1. **The SOP-27 Analytic-vs-Singular Quadrature Knife (`N2`):**
   - **Smooth analytic (Liu Hui inscribed $n$-gon areas, $n = 6, 12, 24, 48, 96 \to \pi$):** Takebe Katahiro's 1722 *zōyaku-jutsu* (iterated $4^k$-Richardson = Romberg!) collapses error from `2.24e-3` to **`1.18e-13`** in 4 sweeps.
   - **Branch-point singular ($\int_0^1 \sqrt{1-x^2}\,dx = \pi/4$, endpoint $x^{3/2}$ singularity):** The EXACT same $4^k$-Richardson table **STALLS DEAD at `1.90e-4`** (`N=64`: `5.74e-4 -> 2.24e-4 -> 1.97e-4 -> 1.91e-4 -> 1.90e-4`) because the Euler–Maclaurin error contains **half-integer $h^{3/2}$ powers** invisible to $4^k$ elimination!
   - **Why this matters for `LPI-493 U-2`:** It yields a sharp 5-regime certified numerical taxonomy:
     1. **Alternating Stieltjes/Padé tails** $\to$ Mādhava *antyasaṁskāra* (`n=50`: raw `5.00e-3` $\to R_1$ `5.00e-7` $\to R_2$ `2.00e-10` $\to R_3$ `1.79e-13`, $O(n^{-7})$).
     2. **Smooth even-Euler–Maclaurin asymptotic expansions** $\to$ Liu Hui (1-step) $\to$ Takebe *zōyaku-jutsu* ($4^k$-Romberg, `1.18e-13`).
     3. **Endpoint algebraic branch singularities $(1-x^2)^{\pm 1/2}$** $\to$ **Wada Nei *Enri-hyō* algebraic desingularization** ($x = \sin t$ or Gauss–Jacobi weighting) — *required* to restore exponential convergence!
     4. **Certified contractive fixed-point roots** $\to$ **al-Kāshī (c. 1427)** $x_{k+1} = (\sin 3^\circ + 4x_k^3)/3$ (Lipschitz $L = 4x^2 \approx 1.218\times 10^{-3}$, hitting **`1.39e-17` in 4 steps!**) $\to$ `GrigoryEvko/mockingbird` `CERT8_ROBUST` step 8 ($f'(1) \approx 0, f''(1) \approx 0$, super-attracting $A_2$ quintic).
     5. **Low-regularity $C^{2m}$ worst-case $L^\infty$ bounds (no analytic continuation!)** $\to$ **Buckmaster Markov MVT / Gauss–Legendre (`LPI-493 U-2`)**, which certifies error strictly from $\|f^{(2m)}\|_\infty$ without needing analytic Euler–Maclaurin tails!
   - **Power Sums (`Ibn al-Haytham` $\leftrightarrow$ `Zhu Shijie` $\leftrightarrow$ `Jyeṣṭhadeva`):** Exact finite-difference binomial-basis identities (Ibn al-Haytham exact recursive formula for $p\le 4$ & Zhu Shijie *duǒjī* pile sums) vs Jyeṣṭhadeva's *Yuktibhāṣā* leading asymptotic $\sum_{k=1}^n k^p \sim n^{p+1}/(p+1)$ (keep exact finite-sum identities strictly distinct from asymptotic integral limits!).

### Axis (d): Inversive, Contact, & Structural Invariants
*Sangaku Descartes–Soddy $O^+(d+1,1;\mathbb{Z})$ + Japanese Theorem Carnot Coboundary + Ptolemy–Plücker / Somos-4 + al-Fārisī $A_2$ Caustic + Pāṇini *Kāraka* × Ibn Munʿim *Fiqh al-Ḥisāb* × `bayt-al-hikma#43`*

1. ***Sangaku* Descartes–Soddy Circle/Sphere Packings = Exact Integer Lorentzian Groups $O^+(d+1,1;\mathbb{Z})$ (`N2`):**
   - Verified `99` integer quadruples generated in 4 Apollonian reflections $k_i' = 2(\sum_{j\neq i} k_j) - k_i$ from `(-1, 2, 2, 3)`, ALL preserving exact $Q_{\mathrm{Desc}}(\mathbf{k}) = (\sum k_i)^2 - 2\sum k_i^2 = 0$. The Gram matrix $J_4 - 2I_4$ has exact eigenvalues `{+2, -2, -2, -2}` $\implies$ exact **Minkowski signature $(1,3)$ $\longleftrightarrow$ $\mathrm{Cl}(1,3)$ / $\mathrm{Spin}(3,1) \cong \mathrm{SL}_2(\mathbb{C})$ / Vahlen matrices over $\mathrm{Cl}(2,0)$** (`kernels#128`!).
   - Verified 3D Soddy 5-sphere hexlet `(-1, 2, 2, 3, 3)`: $Q_{\mathrm{Soddy}} = (\sum k_i)^2 - 3\sum k_i^2 = 0$, $J_5 - 3I_5$ eigenvalues `{+2, -3, -3, -3, -3}` $\implies$ exact **$O^+(4,1;\mathbb{Z})$**!
   - **Law-5 Boundary:** Apollonian $O^+(3,1;\mathbb{Z})$ lifts cleanly to associative Vahlen/Clifford/Hurwitz orders (`kernels#128` `dirac Cl(1,3)` & `hurwitz`), **NOT** directly to non-associative `Zorn(Z/256Z)` without restricting to an associative subalgebra!
2. **Japanese Theorem (Carnot 1-Coboundary) & Ptolemy–Plücker $\to$ Somos-4 (`N1/N2`):**
   - Verified Japanese Theorem across all $C_3 = 5$ triangulations of an arbitrary cyclic pentagon: inradius sums equal `0.986433877751` with max spread **`2.22e-16`** — exact discrete 1-coboundary invariance under Pachner $2\leftrightarrow 2$ flips on the Stasheff associahedron (via Carnot's theorem $\sum r_i = \sum d_i - (n-2)R$).
   - Verified Ptolemy–Plücker $A_n$ cluster mutation $\to$ **Somos-4** ($a_n a_{n-4} = a_{n-1}a_{n-3} + a_{n-2}^2$) exact Laurent integrality (`denominator == 1`) through $a_{15}$ (`[1,1,1,1,2,3,7,23,59,314,1529,8209,...]`).
3. **al-Fārisī (*Tanqīḥ al-Manāẓir*, c. 1309) Rainbow Minimum Deviation = Exact Arnold $A_2$ Fold Caustic (`N1`):**
   - Verified for water ($n = 4/3$): stationary ray angle $i_* = \arccos\sqrt{(n^2-1)/3} = 59.3911^\circ$ (primary rainbow $180^\circ - D_* = 42.0297^\circ$), with $D'(i_*) = -2.22\times 10^{-10} = 0$ and $D''(i_*) = 2.5344 \neq 0$ — exact typed match to Arnold's $A_2$ fold wave-front caustic (`LPI-495`) & `VacuumWaveFocusing.lean`.
4. **Pāṇini *Kāraka* × Ibn Munʿim *Fiqh al-Ḥisāb* × `bayt-al-hikma#43` (`N1`):**
   - Separating out already-indexed 14-*Śivasūtra* C1P (`N0`), the genuine typed objects are: (i) Pāṇini's *vipratiṣedha*/*asiddha* ordered rule-precedence DAG + *kāraka* typed-role graph; (ii) Ibn Munʿim's exact constrained-word / multinomial DP (`28`-letter `10`-distinct words = `47,621,141,568,000`; `10`-color silk subsets = `1,023`), directly relevant to `bayt-al-hikma#43` pure-Arabic structural combinatorics.

---

## 2. Explicitly Refused Bridges (Law-5 Anti-Numerology & Anti-Anachronism Quarantine)

- **REFUSED:** Calling Sharaf al-Dīn al-Ṭūsī's polynomial shift "differential calculus" or al-Fārisī's rainbow optics "symplectic topology" (keep strictly to exact algebraic shift-discriminant inequality and stationary-phase fold $D'=0, D''\neq 0$).
- **REFUSED:** Claiming Tribonacci ($r_1=1, r_2=1$, unit rank 1) needs a 2D Cubic *Chakravāla* unit descent (Dirichlet unit rank is 1; use totally real $r_1=3$ cubics instead!).
- **REFUSED:** Claiming Seki *Kaifukudai* algebraic resultants alone can close `GtzWeighted 6 3` (resultant $= 0$ is field-blind; real Hermite–Sylvester signature / real triple-product phase is required!).
- **REFUSED:** Claiming *Sangaku* $O^+(3,1;\mathbb{Z})$ embeds directly into non-associative `Zorn(Z/256Z)` (it lifts to associative `Cl(1,3)`/`Spin(3,1)`/Vahlen matrices only).
- **REFUSED:** Equating Pāṇini *Kāraka* with neural self-attention or full Turing completeness, OR re-packaging already-indexed `N0` RAG items (standalone 1D Mādhava $O(n^{-7})$, standalone 14-*Śivasūtra* C1P, standalone Bareiss/CRT) as new breakthroughs.

---

## 3. SOP-22b Forward Unlock Horizon (`U-1..U-5`) & Phase-2 Handoff Verdicts

| Unlock / Target | Grade | Typed Mechanism & Falsifier | Phase-2 Verdict |
|---|---|---|---|
| **`U-1`: `kernels#128` Mixed-Radix *Vallī*/Garner + `mockingbird` 2-Slice FP8 + Cartan $\det\bmod 2$ Taxonomy** | **`N2`** | Replace explicit-CRT (`+20b` overshoot on 136-bit pool) with 32-bit digit-stage *vallī*/Garner (ZERO `mod M`), add 2-slice FP8 Ozaki (`9.75e-4 < BF16`) + order-independent `int64` norm, and split associative `Cl(1,3)`/Hurwitz ($\det C_{D_4}=4$) from non-associative `Zorn(Z/256Z)` ($\det C_{E_8}=1$). **Falsifier:** If GPU warp divergence in Garner serial loop loses to parallel explicit CRT at small pool size $L \le 4$. | **`ESCALATE_TO_PROVER`** (Live in Swarm AG!) |
| **`U-2`: Real Hermite–Sylvester Signature + al-Ṭūsī Shift Inequalities for `GtzWeighted 6 3` & Ising $\mathrm{Pal}_n^G$** | **`N2`** | Combine real Hermite–Sylvester minor signs (non-field-blind, unlike Seki resultant $=0$) + real triple-product extremality for `GrigoryEvko/gtz` `(6,3)`, and exact rational Möbius-shift certificates for ferromagnetic Lee–Yang `Pal_n^G` (`K_4`: $\Delta=108>0$). **Falsifier:** Any signature test whose matrix lifts to Hermitian $u u^*$ over $\mathbb{C}$ is killed by the `-0.0137` complex witness. | **`ESCALATE_TO_PROVER`** |
| **`U-3`: Five-Regime Certified Quadrature Map (Mādhava / Takebe / Wada Nei / al-Kāshī / Buckmaster Markov MVT)** | **`N2`** | Formalize the exact regularity boundary proved in `neon_classical_lab.py`: $4^k$-Richardson (`1.18e-13` smooth) stalls at `1.90e-4` on $x^{3/2}$ branch cuts, requiring Wada Nei desingularization or Buckmaster Markov MVT (`LPI-493 U-2`). **Falsifier:** If weighted Gauss–Jacobi quadrature strictly subsumes Wada Nei algebraic substitution on all singular Buckmaster DSS weights with fewer nodes. | **`ESCALATE_TO_PROVER`** |
| **`U-4`: *Sangaku* Integer Lorentz Group $O^+(3,1;\mathbb{Z})$ / Vahlen $\leftrightarrow$ `Cl(1,3)` Benchmark & Totally-Real Rank-2 Cubic *Chakravāla* Probe** | **`N1`** | (a) Use exact integer Apollonian $O^+(3,1;\mathbb{Z})$ / Soddy $O^+(4,1;\mathbb{Z})$ orbits as a bit-exact, zero-drift stress test for `kernels#128` `dirac Cl(1,3)` / Hurwitz kernels; (b) benchmark a genuine rank-2 totally-real cubic *Chakravāla* ($r_1=3$, e.g. $x^3-3x-1$) vs Jacobi–Perron & Arnold sails. **Falsifier:** If rank-2 cubic nearest-integer descent fails to beat LLL/Arnold sail height growth. | **`RE_ENTER_PORTAL`** (inside Swarms AJ/AL) |
| **`U-5`: Pāṇini Override DAG + Ibn Munʿim Constrained-Word DP $\leftrightarrow$ `bayt-al-hikma#43`; Standalone Heritage Ops** | **`N1`/`N0`** | Keep Ibn Munʿim constrained-word DP + Pāṇini *vipratiṣedha* DAG scoped cleanly to `bayt-al-hikma#43` pure-Arabic structural combinatorics; hold all standalone `N0` heritage duplicates (`T1/T3/T4`) against redundant PRs. | **`HOLD_NO_PR`** (except `bayt#43` scoped note) |
