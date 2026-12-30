# ASTRA-22 Pure-Math Frontier Strike: Complex Grothendieck Constants K_G^C(d) & Global K_G^C / K_G^R Exact-Rational Lower Bounds

**Pure Mathematics Strike (CPU only, zero floats in verification, 100% self-contained exact rational certificates).**

## Background & Standing Records
In `../grothendieck_kg_frontier/` (just double-family audited and shipped to `Foundation-0/math0#502`), exact rational dual certificates for signed harmonic / spherical-cap bilinear forms broke world records for ALL FIVE real Grothendieck constants $K_G^{\mathbb{R}}(4)$ through $K_G^{\mathbb{R}}(8)$:
- $K_G^{\mathbb{R}}(4) > 1.506178283344178$
- $K_G^{\mathbb{R}}(5) > 1.552402662600003$
- $K_G^{\mathbb{R}}(6) > 1.586313126012124$
- $K_G^{\mathbb{R}}(7) > 1.611161921979651$
- $K_G^{\mathbb{R}}(8) > 1.630132150095932$

Now we push this exact-rational harmonic/dual-certificate breakthrough into **TWO famous open classical problems** in functional analysis and operator theory:

1. **Primary Target — Complex Grothendieck Constants $K_G^{\mathbb{C}}(d)$ and Global $K_G^{\mathbb{C}}$ (Davie 1984 stood for 42 years!):**
   Recall the complex Grothendieck constant $K_G^{\mathbb{C}}(d)$: the supremum over $m, n \ge 1$, complex matrices $A \in \mathbb{C}^{m \times n}$, and unit vectors $u_i, v_j \in \mathbb{C}^d$ ($\|u_i\|_2 = \|v_j\|_2 = 1$) of
   $$\frac{\left|\sum_{i,j} A_{ij} \langle u_i, v_j \rangle\right|}{\sup_{|s_i|=|t_j|=1} \left|\sum_{i,j} A_{ij} s_i \overline{t_j}\right|}$$
   and $K_G^{\mathbb{C}} = \sup_{d \ge 1} K_G^{\mathbb{C}}(d)$.
   - **Known benchmarks (VERIFY every exact prior-art constant carefully before claiming any record!):**
     * $K_G^{\mathbb{C}}(2)$: known lower bounds include complex spherical/Bloch-sphere constructions (compare carefully against Davie 1984, König 1990, Fishburn–Reeds, Briët–Buhrman–Toner, etc. — e.g. check exact $K_G^{\mathbb{C}}(2)$ vs $\frac{4}{\pi} \approx 1.2732395$ and finite-rank values!).
     * Global $K_G^{\mathbb{C}}$: **Davie (1984)** proved $K_G^{\mathbb{C}} > 1.33807$ using Gaussian complex harmonic kernels (specifically $K_G^{\mathbb{C}} \ge$ exact Davie constant from $\mathbb{C}$-Gaussian two-body / Laguerre kernel); Haagerup (1987) proved $K_G^{\mathbb{C}} \le \frac{8}{\pi(k_0+1)} \approx 1.4049089$.
   - **Concrete Goal 1A (Exact Rational Finite-Rank $K_G^{\mathbb{C}}(2), K_G^{\mathbb{C}}(3), K_G^{\mathbb{C}}(4), K_G^{\mathbb{C}}(5), K_G^{\mathbb{C}}(6)$):**
     Extend the exact-rational spherical/unitary harmonic dual-certificate machinery from real spheres $S^{d-1}$ to **complex spheres $S^{2d-1} \subset \mathbb{C}^d$ with $U(1)$ phase symmetry** (disk polynomials / Jacobi polynomials $P_k^{(d-2, 0)}(2|z|^2 - 1) z^m$ and complex polyhedral/design witnesses on $\mathbb{C}^d$ — note complex sign variables $s_i, t_j \in S^1 \subset \mathbb{C}$ have continuous phase $|s_i| = |t_j| = 1$, NOT just $\{\pm 1\}$!! You MUST bound the continuous $S^1$-norm $\sup_{|s_i|=|t_j|=1} |\sum A_{ij} s_i \overline{t_j}|$ RIGOROUSLY via exact rational inequalities — e.g., $U(1)$-covariant / circularly symmetric kernels where $\sup_{|s|,|t|=1}$ reduces to an exact 1D/radial or exact rational trigonometric/Chebyshev/SOS certificate, OR exact complex-Gaussian / unitary-invariant kernels!).
   - **Concrete Goal 1B (Attacking Davie 1984 Global $K_G^{\mathbb{C}} > 1.33807$):**
     First derive and reproduce Davie's exact 1984 lower bound (`~1.33807...`) with an exact rational certified proof so you know the exact mechanism and exact obstruction! Then systematically search **beyond Davie's 1984 kernel** (multi-parameter / higher-degree Laguerre/Hermite kernels, asymmetric $(a \ne b)$ or signed multi-shell complex Gaussian kernels, exact $U(1)$-invariant dual LP over Laguerre moments) to test whether we can **STRICTLY BEAT Davie (1984)** with a 100% rigorous exact-rational proof! If Davie's 1984 bound turns out to be a local optimum or strictly improvable, certify the new world record OR prove a sharp obstruction/tightness result!

2. **Secondary Target — Real Grothendieck $K_G^{\mathbb{R}}(9), K_G^{\mathbb{R}}(10)$ & Probing Reeds (1991) Global $K_G^{\mathbb{R}} > 1.67696$:**
   - Check how far the exact `grothendieck_kg_frontier` harmonic-tail + exact-dual machinery extends cleanly to $d = 9, 10$ (and compare against classical $K_G^{\mathbb{R}}(d)$ bounds AND Reeds 1991 `1.67696` in $d \to \infty$!).
   - Explicitly test whether non-Gaussian / higher-order Hermite kernels in $d \to \infty$ can beat Reeds (1991) `1.67696`, and report honestly whether a strict improvement is achieved or where the exact optimality barrier lies!

## Strict Mathematical & Verification Discipline (Zero Fluff, Zero Cheating)
- **Inspect `../grothendieck_kg_frontier/` FIRST** so you don't reinvent solved machinery and so you inherit every rigor safeguard caught in the blinded audit (`mu_lo**2` lower tail enclosure, exact `Fraction` true divisions everywhere, asymmetric continuous test-function check, zero float leakage in verification).
- **Exact Continuous $S^1$ Bound Rigor:** For complex Grothendieck $K_G^{\mathbb{C}}$, the denominator is $\sup_{|s_i|=|t_j|=1} |\sum_{i,j} A_{ij} s_i \overline{t_j}|$ over the CONTINUOUS unit circle $S^1$ (NOT just $\{\pm 1\}$ or $m$-th roots of unity!). Any certificate MUST rigorously upper-bound the continuous $S^1$ supremum (e.g., via exact $U(1)$-covariance + exact rational polynomial/SOS/interval-arithmetic enclosure, or exact discrete-to-continuous $\cos(\pi/m)$ loss factor proved analytically!). **Zero heuristic/grid-sampled supremum claims!**
- **Zero-Float Exact Verifier (`verify_complex_grothendieck.py`):**
  * Pure Python stdlib ONLY (`fractions.Fraction`, `math.isqrt`, `json`, `gzip`, `hashlib`) — ZERO `float`, ZERO `numpy`/`scipy` in the verifier!
  * ZERO bare `assert` statements anywhere (raise explicit `ValueError`/`RuntimeError`).
  * Run `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout, empty stderr) AND an arithmetic audit confirming every division returns an exact `Fraction` (zero floats).
  * Build a comprehensive negative-control mutation suite (>= 100 targeted mutations across all certificates, tail enclosures, $S^1$ phase-discretization/covariance bounds, inequality directions, and parameter tables — target `100%` kill rate, `0` survivors).
- **Honest Novelty Accounting (Law 4):**
  * Reproduce exact literature constants (Davie 1984 `1.33807...`, Haagerup 1987 `1.4049089...`, König 1990, Fishburn–Reeds 1994, Reeds 1991 `1.67696...`, Krivine 1979 `pi/(2 ln(1+sqrt(2)))`) to >= 10 digits with exact rational enclosures.
  * Label every bound honestly: `STRICT_NEW_RECORD` vs `IMPROVED_FINITE_RANK` vs `REPRODUCED_BENCHMARK` vs `NEGATIVE_BARRIER`.

## Deliverables in Working Directory
- `verify_complex_grothendieck.py` (standalone zero-float stdlib verifier)
- `audit_mutations.py` (100+ negative-control mutation + arithmetic audit script)
- Exact rational certificates (`cert_*.json.gz`) + `SHA256SUMS`
- `ASTRA22_COMPLEX_GROTHENDIECK_REPORT.md` (complete self-contained proofs of every lemma, exact rational bounds & decimal enclosures, exact comparison table against Davie 1984 / Reeds 1991 / König / Haagerup, `3x R4` parity SHA-256, and mutation kill table).
