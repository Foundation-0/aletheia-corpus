# Wave 5C — NEW PARALLEL RESEARCH REPO: `Foundation-0/modular-certs` (Exact-Z/Q SL2(Z) Modular Forms, Eisenstein E4/E6, Ramanujan Delta Hecke Eigenform, 691 Congruence & Partition Congruences Certifier)

You are an autonomous frontier number-theory, modular-forms & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5c-modular-certs` (target new public repo: `Foundation-0/modular-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified exact-$\mathbb{Z}/\mathbb{Q}$ + standalone C11 (`__int128` / multi-limb exact integer) classical modular-forms & arithmetic $q$-series certification engine:

1. **Exact $SL_2(\mathbb{Z}) = \langle S, T \rangle$ Fundamental-Domain Word-Reduction & Quadratic-Form Class-Number Certifier:**
   - Given ANY unimodular matrix $\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in SL_2(\mathbb{Z})$ ($ad - bc = 1$), certify its exact decomposition as a word in $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ and $T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ (`S^2 = -I`, `(ST)^3 = -I`), verified by exact matrix product replay!
   - Certify exact Gauss reduction of positive-definite binary quadratic forms $a x^2 + b x y + c y^2$ ($D = b^2 - 4ac < 0$) into the $SL_2(\mathbb{Z})$ fundamental domain ($|b| \le a \le c$, with boundary tie-breaks), verifying exact class numbers $h(D)$ across ALL **9 Heegner imaginary quadratic discriminants** (`D = -3, -4, -7, -8, -11, -19, -43, -67, -163` having `h(D) = 1`!) plus `h(-23) = 3`, `h(-31) = 3`, `h(-47) = 5`!
2. **Exact-$\mathbb{Z}$ Ring of Modular Forms $M_*(SL_2(\mathbb{Z})) = \mathbb{Q}[E_4, E_6]$, Exact $j$-Invariant & Ramanujan $\Delta(q)$ Hecke-Eigenform Certifier:**
   - Certify exact $q$-expansion polynomial identities through $q^{40}$ in exact arbitrary-precision integers (zero floats!):
     - $E_4^2 = E_8$, $E_4 E_6 = E_{10}$, $E_4^3 - E_6^2 = 1728\,\Delta(q)$ where $\Delta(q) = q \prod_{m \ge 1}(1-q^m)^{24} = \sum_{n \ge 1} \tau(n) q^n$ (computed by TWO independent zero-shared-code methods: product expansion AND Jacobi $\eta^{24}$ / Euler pentagonal-number $\prod(1-q^m)^3 = \sum_{k \ge 0} (-1)^k (2k+1) q^{k(k+1)/2}$ raised to the 8th power!!).
     - **Hecke Operator Eigenform Identity:** Certify $T_p(\Delta) = \tau(p)\,\Delta$ for primes $p \in \{2, 3, 5, 7\}$ directly on $q$-series coefficients (`\tau(mn) = \tau(m)\tau(n)` for $\gcd(m,n)=1$ and `\tau(p^{r+1}) = \tau(p)\tau(p^r) - p^{11}\tau(p^{r-1})`!), PLUS exact **Deligne–Ramanujan bound** $|\tau(p)| \le 2 p^{11/2}$ verified as the pure integer inequality $\tau(p)^2 \le 4 p^{11}$ for ALL primes $p \le 37$!
     - **Exact $j$-Invariant Monster / Monstrous-Moonshine Coefficients:** Certify $j(q) = E_4(q)^3 / \Delta(q) = q^{-1} + 744 + 196884 q + 21493760 q^2 + 864299970 q^3 + \dots$ (`196884 = 196883 + 1`, `21493760 = 21296876 + 196883 + 1`!) directly by exact integer multiplication $j(q)\cdot \Delta(q) = E_4(q)^3$!
3. **Exact Ramanujan Congruences ($\bmod 691$ & Partition Congruences $\bmod 5, 7, 11$ via Exact Pentagonal Recurrence):**
   - Certify Ramanujan's famous congruence $\tau(n) \equiv \sigma_{11}(n) \pmod{691}$ for ALL $1 \le n \le 60$ (and explain via exact ring identity $691 E_{12} = 441 E_4^3 + 250 E_6^2$ why the numerator of Bernoulli number $B_{12} = -691/2730$ forces the `691` congruence!!).
   - Compute exact integer partition numbers $p(n)$ for $0 \le n \le 150$ via Euler's pentagonal-number theorem AND certify Ramanujan's three celebrated partition congruences: $p(5k+4) \equiv 0 \pmod 5$, $p(7k+5) \equiv 0 \pmod 7$, and $p(11k+6) \equiv 0 \pmod{11}$ across the full range, PLUS certify the exact **non-congruence counterexample** showing $p(13k+r) \not\equiv 0 \pmod{13}$ for every residue $r \in \{0..12\}$!
4. **Standalone Zero-Dependency C11 (`__int128` + Exact Multi-Limb) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/modular_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently verifying $SL_2(\mathbb{Z})$ $S,T$ word products, all 9 Heegner class-number-1 reductions, $E_4^3 - E_6^2 = 1728\Delta$, $\Delta$ Hecke multiplicativity & $\tau(p)^2 \le 4 p^{11}$, $j\cdot\Delta = E_4^3$, $\tau(n) \equiv \sigma_{11}(n) \pmod{691}$, and Euler pentagonal partition congruences $\bmod 5, 7, 11$ + the $\bmod 13$ non-congruence witness!
   - `WHY_ANALYSIS.md`: peel WHY finite-dimensionality of $M_k(SL_2(\mathbb{Z}))$ ($\dim M_{12} = 2$!) forces exact algebraic identities ($E_4^3 - E_6^2 = 1728\Delta$, $691 E_{12} = 441 E_4^3 + 250 E_6^2$), WHY one-dimensionality of $S_{12}$ forces $\Delta$ to be a simultaneous Hecke eigenform (multiplicativity of $\tau(n)$!), and WHY Bernoulli denominators/numerators trigger congruence primes like `691`, stopping cleanly at valence-formula & Hecke-algebra bedrock. Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5C_MODULAR_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified $SL_2(\mathbb{Z})$/Heegner/$\Delta$-Hecke/691/$j$/partition results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
