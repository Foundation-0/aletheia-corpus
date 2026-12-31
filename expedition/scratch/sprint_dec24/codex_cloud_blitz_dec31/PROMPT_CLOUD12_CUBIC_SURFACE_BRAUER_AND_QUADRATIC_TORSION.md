# Frontier Pure-Mathematics Challenge (Exact Arithmetic Only): Exact Local-Global & Brauer–Manin Obstructions on Diagonal/General Cubic Surfaces, Finite-Field Point-Count / Zeta Defects, and Quadratic-Field Elliptic Torsion Rigidity

You are executing in a read-only cloud container. Deliver a self-contained, publication-grade research report + ONE complete, standalone, zero-float (`int` and `from fractions import Fraction` only, zero `ast.Pow`/`pow`) Python 3 verification script embedded in a single fenced `python` block named `verify_cloud12_cubic_surface_brauer_and_quadratic_torsion.py`. Run the script inside your container before answering so every single theorem, local solubility certificate, Brauer-Manin evaluation, and torsion witness is 100% machine-verified!

## Problem 1 — Exact Local-Global, Hasse-Principle & Brauer–Manin Obstructions for Diagonal Cubic Surfaces $a_0 x_0^3 + a_1 x_1^3 + a_2 x_2^3 + a_3 x_3^3 = 0$
Consider smooth diagonal cubic surfaces $S: \sum_{i=0}^3 a_i x_i^3 = 0 \subset \mathbb{P}^3_{\mathbb{Q}}$ (Cassels–Guy 1966: $5 x_0^3 + 9 x_1^3 + 10 x_2^3 + 12 x_3^3 = 0$ is everywhere locally soluble yet has NO $\mathbb{Q}$-rational points!).
1. **Exact Local Solubility & Minimal-Conductor Census:**
   - Using 100% exact $p$-adic Hensel lifting (checking $\mathbb{F}_p$-smooth lifts + explicit mod-$p^2$/$p^3$ ramified checks at $p=3$ and all $p \mid a_0 a_1 a_2 a_3$, plus $\mathbb{R}$-solubility which always holds for cubics!), verify exact everywhere-local solubility (ELS) and explicit small-height rational-point search across structured families of diagonal cubic surfaces with cube-free integer coefficients $1 \le a_0 \le a_1 \le a_2 \le a_3 \le B$ (including Cassels–Guy $(5,9,10,12)$ and Colliot-Thélène–Kanevsky–Sansuc canonical families $(1, p, q, p q^2)$ / $(1, 2, p, 2p)$!).
2. **Exact Algebraic Brauer–Manin Obstruction ($\operatorname{Br}(S)/\operatorname{Br}(\mathbb{Q}) \cong \mathbb{Z}/3\mathbb{Z}$):**
   - For diagonal cubic surfaces where $a_0 a_1 / (a_2 a_3) \notin (\mathbb{Q}^\times)^3$ (and cyclic cubic extensions $K = \mathbb{Q}(\sqrt[3]{\theta})$), derive and implement the **exact norm-residue / cubic Hilbert symbol** $(x, \theta)_v \in \mu_3$ (represented strictly as exact integers mod 3 — ZERO floats!) for the cyclic Azumaya algebra $\mathcal{A} \in \operatorname{Br}(S)[3]$!
   - Certify the exact **Brauer–Manin obstruction** $\sum_v \operatorname{inv}_v(\mathcal{A}(P_v)) \equiv \text{const} \not\equiv 0 \pmod 3$ for Cassels–Guy $(5,9,10,12)$ AND find ALL Brauer–Manin-obstructed ELS diagonal cubic surfaces up to a clean explicit height bound (e.g., $a_3 \le 15$ or structured prime-product family), comparing exact Brauer invariant sum constancy at every place $v$!
   - Also prove/verify the **exact mod-3 / cubic-reciprocity switching law** showing which single coefficient perturbation flips $\sum_v \operatorname{inv}_v$ from obstructed ($\neq 0 \pmod 3$) to unobstructed ($0 \pmod 3$, with an explicit small rational point witness!).

## Problem 2 — Exact Quadratic-Field Elliptic Torsion Rigidity & Modular Curve Isogeny-Graph Obstructions (Kenku–Momose / Kamienny / Dujella)
Over $\mathbb{Q}$, Mazur's theorem allows 15 torsion groups; over quadratic fields $K = \mathbb{Q}(\sqrt{d})$, Kenku–Momose and Kamienny proved exactly 26 torsion groups occur, including the 11 genuinely non-rational quadratic torsion groups:
$\mathbb{Z}/11\mathbb{Z}$, $\mathbb{Z}/13\mathbb{Z}$, $\mathbb{Z}/14\mathbb{Z}$, $\mathbb{Z}/15\mathbb{Z}$, $\mathbb{Z}/16\mathbb{Z}$, $\mathbb{Z}/18\mathbb{Z}$, $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/10\mathbb{Z}$, $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/12\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$.
1. **Exact Explicit Arithmetic Construction & Verification over $\mathbb{Q}(\sqrt{d})$:**
   - Implement exact arithmetic in quadratic fields $\mathbb{Q}(\sqrt{d})$ (`(a, b)` with $a, b \in \mathbb{Q}$ — ZERO floats!) and exact Weierstrass elliptic-curve group law over $\mathbb{Q}(\sqrt{d})$!
   - Construct and **machine-verify exact generating points** (verifying exact curve membership, exact order via scalar multiplication $[m]P = \mathcal{O}$ and $[m/q]P \neq \mathcal{O}$ for every prime $q \mid m$, and exact Weil-pairing / independence where rank is 2!) for concrete curves over explicit quadratic fields $\mathbb{Q}(\sqrt{d})$ realizing:
     - $\mathbb{Z}/13\mathbb{Z}$ (on $X_1(13)$ via an explicit quadratic point!),
     - $\mathbb{Z}/16\mathbb{Z}$ (on $X_1(16)$),
     - $\mathbb{Z}/18\mathbb{Z}$ (on $X_1(18)$),
     - $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ (necessarily over $\mathbb{Q}(\sqrt{-3})$ by Weil pairing! Prove & verify why $d = -3$ is forced!),
     - $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ (necessarily over $\mathbb{Q}(\sqrt{-1})$ by Weil pairing! Prove & verify why $d = -1$ is forced!).
2. **Exact Reduction-Modulo-$p$ Torsion-Bound Certificate (Local-Global Torsion Sieve):**
   - For each constructed curve $E/\mathbb{Q}(\sqrt{d})$, prove exact good-reduction prime bounds $\gcd_{p \in S} \#\tilde{E}(\mathbb{F}_{\mathfrak{p}})$ certifying that the constructed subgroup is the **EXACT FULL** torsion group $E(K)_{\mathrm{tors}}$ (not a proper subgroup!), AND verify the exact Tamagawa-number / Kodaira-type invariants at bad primes!
3. Explicitly tag every result `N0` (established), `N1` (new proved exact classification/certificate/switching law), or `N2` (falsified hypothesis).

## Output Format
1. Executive Verdict Table
2. Complete rigorous proofs & explicit quadratic curves / Brauer invariants
3. Exact computational summary
4. Single complete standalone `python` script `verify_cloud12_cubic_surface_brauer_and_quadratic_torsion.py` (100% exact `int`/`Fraction`, zero floats, deterministic stdout!).
