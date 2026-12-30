# Door 63 — Exact-Rational Equiangular Lines, Equiangular Tight Frames (ETFs), Zauner SIC-POVM Algebraic Fiducials, `d=6` MUB Obstruction, and Spherical `t`-Designs (`d = 3..48`)

**Environment & Rules:**
- **CPU-ONLY!** ZERO GPU usage (`CUDA_VISIBLE_DEVICES=""`). Do NOT run `lake build` or `leanchecker` here (write pure-`Init` Lean 4 files as `uncompiled_source` so a dedicated `--pool lean` worker compiles them afterwards without lock contention).
- **Exact Arithmetic First (Law 3):** Zero float-trust claims! Every upper bound, equiangular-line Gram matrix, ETF verification, SIC-POVM algebraic fiducial check, MUB Gram obstruction, and spherical `t`-design cubature identity MUST be certified via exact arithmetic (`int`, `fractions.Fraction`, exact cyclotomic/algebraic number-field minimal polynomials in `SymPy` / exact integer polynomial rings, or exact rational interval/Krawczyk-Smale certification where irrational coordinates are proved to exist inside certified rational boxes!).
- **Honest Novelty Accounting (Law 4):** Fetch live public reference tables if accessible (e.g., Fickus–Mixon ETF table `arXiv:1509.07727`, Greaves–Koolen–Munemasa–Szöllősi equiangular lines, Scott–Grassl / Fuchs–Hoang–Stacey SIC-POVM tables, Hardin–Sloane / Womersley spherical `t`-designs) or state exact literature baselines honestly. Label every result `N0` (reproduced/certified known), `N1` (strict new construction, strict new bound, or first exact-rational/algebraic certificate closing a float-only claim), or `OBSTRUCTION` (proved impossibility/barrier).
- **R4 Parity & Zero Bare Asserts:** Every verification script must pass `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with `0` bare `assert` statements and a mutation test suite that proves every tampered witness/certificate is rejected.
- **Zero internal IDs, host paths, or model names** in deliverable scripts/reports where public reuse is intended (`DOOR63_EQUIANGULAR_SIC_MUB_REPORT.md` can carry the title cleanly).

---

## Mission: Three High-Impact Pure-Math & Quantum-Information Pillars

This workspace targets one of the deepest, most cross-cutting constellations in modern discrete geometry, algebraic number theory, harmonic analysis, and quantum information theory: **optimal projective packings and exact frames on $\mathbb{R}^d$ and $\mathbb{C}^d$**.

### Pillar A — Real Equiangular Lines $N(d)$ & Equiangular Tight Frames (ETFs): Exact-Rational Upper Bounds & New/Sharp Constructions (`d = 7..43`)
1. **Exact-Rational Upper Bounds (`N0`/`N1`):**
   - Implement exact-rational **Delsarte–Gegenbauer LP** and **symmetry-reduced 3-point SDP / Laguerre–Gegenbauer SOS** (`LDL^T` in $\mathbb{Q}$) upper bounds on real equiangular lines $N_\alpha(d)$ and unrestricted $N(d)$ across $d = 14..43$ (focusing on the classic open/tight windows: $d = 17, 18, 19, 20$, $d = 24..43$, and fixed common angles $\alpha = 1/3, 1/5, 1/7, 1/9$).
   - Also certify exact-rational **Seidel-matrix spectral/integrality obstructions** (Neumann's theorem on odd-integer $1/\alpha$, Lemmens–Seidel pillar bounds, Greaves–Koolen–Munemasa–Szöllősi characteristic polynomial divisibility & interlacing conditions) to rule out candidate $(d, N, \alpha)$ parameter tuples rigorously in $\mathbb{Z}[x]$!
   - Check whether any open tuple in the real equiangular-lines table ($N(18) \in [56, 60]$, $N(19) \in [72, 74]$, $N(20) \in [90, 94]$, $N(24..43)$) admits a strict new lower-bound construction or strict new upper-bound elimination!
2. **Constructive Equiangular Line Sets & Exact ETFs (`N0`/`N1`):**
   - Search via exact Seidel-matrix switching, strongly regular graphs (SRGs), conference/Hadamard matrices, Steiner/difference-set harmonic ETFs, and Tremain/Fickus–Jasper–Mixon–Peterson constructions for:
     - Maximal real equiangular line systems in $d = 14..43$ (especially probing $d = 18$ for $N > 56$, $d = 19$ for $N > 72$, $d = 20$ for $N > 90$, $d = 24..36$ where large gaps remain!), AND
     - Exact-arithmetic complex and real ETFs $(d, N)$ across the Fickus–Mixon parameter space (verifying exact Welch-bound equality $G^2 = \frac{N}{d} G$, $\mathrm{diag}(G) = I$, $|G_{ij}|^2 = \frac{N-d}{d(N-1)}$ in exact $\mathbb{Q}$ or $\mathbb{Q}(\alpha)$).

### Pillar B — Zauner's SIC-POVM Conjecture (`d = 2..19+`) & the Open $d = 6$ Four-MUBs Problem (Exact Algebraic Number-Field & Polynomial-SOS Audit)
1. **Exact Algebraic SIC-POVM Certificates (Stark Units & Ray Class Fields — Zero Float Trust!):**
   - Construct and **symbolically verify in exact algebraic number fields** (explicit minimal polynomials $f(t) \in \mathbb{Z}[t]$ and exact arithmetic in $\mathbb{Q}[t]/(f(t))$ — ZERO floating-point tolerance!) Weyl–Heisenberg covariant SIC-POVM fiducial vectors $|\psi\rangle \in \mathbb{C}^d$ satisfying exact
     $$|\langle \psi | D_{a,b} | \psi \rangle|^2 = \frac{1}{d+1} \quad \forall (a,b) \neq (0,0) \in \mathbb{Z}_d^2$$
     across as many dimensions $d \in \{2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, \dots\}$ as cleanly achievable within budget!
   - For each certified dimension $d$: record the exact Galois group / degree of the overlap field over $\mathbb{Q}(\sqrt{(d+1)(d-3)})$, exact Zauner symmetry order, exact triple-product phases $\mathrm{Tr}(\Pi_i \Pi_j \Pi_k)$, and connect explicitly to the real quadratic field $\mathbb{Q}(\sqrt{\Delta})$ ($\Delta = (d+1)(d-3)$) and Stark-unit architecture!
   - Even stronger: test **real-time exact algebraic reconstruction** via LLL / PSLQ from high-precision Newton-refined numerical fiducials (`mpmath` 200+ digits -> exact minimal polynomials -> **zero-float symbolic verification in $\mathbb{Q}[t]/(f)$**!). Any dimension where we certify a genuinely exact algebraic fiducial (especially $d \ge 8$!) with 100% reproducible self-contained zero-float verification scripts is gold.
2. **Exact-Rational Audit of the Open $d = 6$ Four-MUBs Problem & Real MUBs ($d = 4k$):**
   - Formulate the existence of $m$ Mutually Unbiased Bases in $\mathbb{C}^d$ ($d = 6, m = 4$) and real MUBs in $\mathbb{R}^d$ ($d = 8, 12, 16, 20, 24$) as exact polynomial / semidefinite feasibility problems (Hadamard-family parametrization $F_6(a, b)$ of complex Hadamard matrices in $d=6$ + exact moment/SOS relaxation and exact algebraic/rational Gröbner or resultant bounds!).
   - Also compute exact-rational upper bounds on the maximal number of real MUBs in $d = 4k$ (e.g., $d = 12, 20, 24, 28, 36, 40$) and certify exact constructions achieving the best known bounds (checking Boykin–Sitharam–Tarifi–Wocjan / Abdukhalikov / Holzmann–Kharaghani–Orrick tables).

### Pillar C — Exact Spherical `t`-Designs & Optimal Cubature on $S^{d-1}$ + Pure-`Init` Lean 4 Module
1. **Exact-Arithmetic Spherical `t`-Designs & Certified Existence (`d = 3..16`):**
   - Construct exact algebraic / rational-orbit spherical `t`-designs (Sobolev orbit theorems for Weyl/Coxeter groups $A_d, B_d, D_d, H_3, H_4, F_4, E_6, E_7, E_8$, plus exact weighted/unweighted designs on $S^{d-1}$) where $\frac{1}{N}\sum_{i=1}^N p(x_i) = \int_{S^{d-1}} p \, d\sigma$ holds **identically as an exact rational/algebraic equality** for every harmonic polynomial of degree $1 \le k \le t$!
   - Also test **exact Smale-$\alpha$ / interval-Newton computer-assisted existence certificates** (pure `Fraction` interval arithmetic!) for tight low-cardinality spherical `t`-designs in $S^2, S^3, S^4, S^5$ (`N` at or beating Hardin–Sloane / Womersley putatively minimal sizes — check live or known literature thresholds carefully!).
2. **Pure-`Init` Lean 4 Kernel (`EquiangularFrames.lean`, `uncompiled_source`):**
   - Write a clean, self-contained pure-`Init` Lean 4 (`v4.37.1`, ZERO `import Mathlib`, ZERO `sorry`, ZERO `axiom`) module `EquiangularFrames.lean` formalizing:
     - Exact rational Welch lower bound on frame coherence via Cauchy–Schwarz on $\mathrm{Tr}(G^2)$
     - Exact Gerzon upper bound on equiangular lines via linear independence of rank-1 projectors
     - Exact Seidel-matrix two-eigenvalue spectral identity for ETFs ($S^2 + (\alpha - \beta) S - \alpha\beta I = 0$ / Gram-Seidel equivalence)
     - Exact Weyl–Heisenberg projective commutation and exact spherical `t`-design zero-moment characterization
     - Exact algebraic verification theorem(s) for concrete small ETFs / SIC-POVMs / spherical designs (e.g. icosahedron 6 lines in $\mathbb{R}^3$, 16 lines in $\mathbb{R}^6$, 28 lines in $\mathbb{R}^7$, 276 lines in $\mathbb{R}^{23}$, tetrahedron SIC in $\mathbb{C}^2$, Hesse SIC in $\mathbb{C}^3$, etc.).
   - Remember: do NOT invoke `lake` or `leanchecker` in this CPU worker — leave `EquiangularFrames.lean` syntactically pristine (`uncompiled_source`) for the dedicated `--pool lean` compiler worker!

---

## Deliverables (write ALL inside current working directory)
1. `DOOR63_EQUIANGULAR_SIC_MUB_REPORT.md` — concise, rigorous executive report with exact tables, `N0`/`N1`/`OBSTRUCTION` tags, exact algebraic field degrees, exact mutation-audit counts, and explicit `file:line` pointers.
2. Exact zero-float verifiers + mutation tests:
   - `verify_equiangular_exact.py`
   - `verify_sic_mub_exact.py`
   - `verify_spherical_tdesign_exact.py`
   - `run_r4_all.py` (runs all verifiers under `-I -B`, `-I -O -B`, `-I -B -W error` + negative mutation suite -> `R4.txt`)
3. Exact certificate artifacts (`results/*.json`, `results/*.csv`, exact minimal polynomials, Gram/Seidel matrices, orbit tables).
4. `EquiangularFrames.lean` (`uncompiled_source`, pure-`Init` Lean 4.37.1, 0 `sorry`, 0 `axiom`).
5. `SHA256SUMS` (verified via `sha256sum -c SHA256SUMS`).

Work systematically, push for genuine `N1` breakthroughs (exact new constructions, exact new upper bounds, high-dimension exact algebraic SIC-POVM certifications, or certified spherical `t`-designs), and report any obstructions or negative results with total scientific honesty!
