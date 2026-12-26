# Wave 5A — NEW PARALLEL RESEARCH REPO: `Foundation-0/galois-certs` (Exact-Q[x] & C11 `__int128` Galois-Group Certification, Resolvents, Frobenius Cycle-Type Unsolvability of Quintics & Gauss-Period 17-Gon Constructibility)

You are an autonomous frontier algebra, Galois-theory & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5a-galois-certs` (target new public repo: `Foundation-0/galois-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified exact-$\mathbb{Z}[x]/\mathbb{Q}[x]/\mathbb{F}_p[x]$ + standalone C11 (`__int128`) computational Galois-theory certification engine:

1. **Exact Polynomial Irreducibility, Exact Discriminant $\Delta(f)$ & Complete Degree 2–4 Galois Classification ($C_2, C_3, S_3, C_4, V_4, D_4, A_4, S_4$):**
   - Implement exact Sylvester resultant & discriminant $\Delta(f) \in \mathbb{Z}$, exact integer square-testing (via exact integer square root!), exact **cubic resolvent** $R_3(y)$ for depressed quartics $x^4 + px^2 + qx + r$ (`D_4` vs `C_4` vs `V_4` vs `A_4` vs `S_4` — verified with exact integer factorizations over $\mathbb{Z}[y]$ and Dedekind mod-$p$ Frobenius cycle-type cross-checks!).
   - Certify explicit canonical polynomial witnesses for ALL `5` transitive subgroups of $S_4$ ($C_4, V_4, D_4, A_4, S_4$) and BOTH transitive subgroups of $S_3$ ($C_3, S_3$), proving exact irreducibility (via mod-$p$ factorization / Eisenstein / rational-root + exact degree-2 factor elimination!).
2. **Exact Degree-5 Quintic Galois Classification ($C_5, D_5, F_{20}, A_5, S_5$) & Airtight Unsolvability-by-Radicals Certificates (Abel–Ruffini–Galois!):**
   - Certify **explicit irreducible quintics with Galois group $S_5$** ($x^5 - x - 1$, $x^5 - 4x + 2$, $x^5 - 6x + 3$) by exact **Dedekind Frobenius cycle-type theorem**: certify irreducibility, exhibit an exact prime $p_1$ where $f \bmod p_1$ is irreducible (giving a `5`-cycle $\in G$), AND an exact prime $p_2$ where $f \bmod p_2$ splits as `2 + 3` or `2 + 1 + 1 + 1` (giving a transposition `2`-cycle $\in G$!), proving $G = S_5$ (non-solvable!) in pure exact modular polynomial arithmetic!
   - Certify **explicit $A_5$ quintics** (e.g. $x^5 + 20x + 16$ with $\Delta = 2^{16} 5^6$, an exact integer square $\implies G \le A_5$, PLUS primes giving a `5`-cycle and a `3`-cycle / `2+2+1` element $\implies G = A_5$, simple & non-solvable!).
   - Certify **explicit SOLVABLE quintics** across ALL three solvable transitive subgroups: $C_5$ ($x^5 + x^4 - 4x^3 - 3x^2 + 3x + 1$, maximal real subfield of $\mathbb{Q}(\zeta_{11})$!), $D_5$ ($x^5 - 5x + 12$ / exact dihedral quintic with $\Delta = \square$ and exact rational root of the degree-6 Cayley/Malfatti sextic resolvent!), and $F_{20}$ ($x^5 - 2$, exact splitting-field tower $\mathbb{Q}(\zeta_5, \sqrt[5]{2})$ with $\Delta = 5^5 \cdot 2^4 \ne \square$ and exact Frobenius cycle types restricted to $\{1, 2+2, 4, 5\}$ — proving exact radical solvability!).
3. **Exact Cyclotomic Polynomials $\Phi_n(x)$, Gauss-Period Constructibility of the Regular `17`-Gon (Tower of 4 Quadratics!) & Impossibility of Angle Trisection / Cube Doubling:**
   - Certify exact $\Phi_n(x)$ for $n \in \{1..30\}$ via exact integer division $x^n - 1 = \prod_{d \mid n} \Phi_d(x)$, exact Möbius identity, and exact **Gauss-period quadratic tower for $\Phi_{17}(x)$**: verify the exact integer minimal polynomials of the `8`-term, `4`-term, and `2`-term Gauss periods (`η_0 + η_1 = -1, η_0 η_1 = -4`, etc.) proving $2\cos(2\pi/17)$ lives in a tower of `4` exact quadratic extensions of $\mathbb{Q}$ (`[Q(cos 2π/17):Q] = 8 = 2^3`!).
   - Certify exact **Wantzel impossibility** for doubling the cube ($x^3 - 2$ irreducible of degree `3`, not a power of `2`) and trisecting $60^\circ$ ($8x^3 - 6x - 1$ irreducible over $\mathbb{Q}$, verified mod `2` or `5`!).
4. **Standalone Zero-Dependency C11 (`__int128`) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/galois_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently verifying exact Sylvester discriminants, cubic/quartic resolvent factorizations, exact $\mathbb{F}_p[x]$ Berlekamp/Cantor–Zassenhaus-free distinct-degree factorization witnesses ($f \equiv \prod g_i \pmod p$ + exact Rabin irreducibility checks!), $S_5 / A_5$ unsolvability certificates, solvable $C_5 / D_5 / F_{20}$ certificates, $\Phi_{17}(x)$ Gauss-period quadratic tower, and Wantzel degree-3 obstructions!
   - `WHY_ANALYSIS.md`: peel WHY radical solvability fails abruptly at degree `5` ($A_5$ is the smallest non-abelian simple group, $[A_5, A_5] = A_5$ stops the derived series!), WHY Dedekind mod-$p$ cycle types lift directly into $\mathrm{Gal}(f)$ (Frobenius automorphism in unramified finite residue fields), and WHY constructibility collapses to Fermat primes $2^{2^k}+1$ (cyclic $(\mathbb{Z}/p\mathbb{Z})^\times$ of order $2^m$), stopping cleanly at group-theoretic & field-extension bedrock. Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5A_GALOIS_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified degree 3–5 Galois groups ($S_5/A_5/C_5/D_5/F_{20}$), 17-gon Gauss-period tower & Wantzel obstructions, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
