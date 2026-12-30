# Door 66 — Exact-Integer Combinatorial Optimality Blitz: Maximal ±1 Determinants (Orrick's Table), Open Legendre Pairs, Weighing & Butson Hadamard Matrices, and Low-Autocorrelation Binary Sequences (LABS)

**Environment & Rules:**
- **CPU-ONLY!** ZERO GPU usage (`CUDA_VISIBLE_DEVICES=""`). Do NOT run `lake build` or `leanchecker` here (write `OrthogonalDesigns.lean` cleanly as pure-`Init` Lean `v4.37.1` `uncompiled_source` for our dedicated `--pool lean` compiler worker).
- **Zero-Float-Trust Exact Integer & Cyclotomic Arithmetic (Law 3):** Every single claim MUST be verified in exact integer arithmetic (`int`, exact Bareiss/exact integer determinant $\det(M) \in \mathbb{Z}$, exact $W W^T = w I$, exact periodic autocorrelation $\mathrm{PAF}_A(s) + \mathrm{PAF}_B(s) = -2$, exact aperiodic sidelobe energy $E(N) = \sum_{k=1}^{N-1} C_k^2 \in \mathbb{Z}$, exact Butson cyclotomic orthogonality $H H^* = n I$).
- **Live Literature Freshness & Honest Novelty Accounting (Law 4):** Fetch live public benchmark tables where accessible (e.g., Will Orrick's maximal determinant table, Lampio–Östergård–Szöllősi Butson Hadamard tables, Kotsireas–Koukouvinos–Turner open Legendre-pair list, Mertens–Packebusch–Bošković LABS tables). Label every result strictly: `N1` ONLY for a verified strict improvement over the live/published best known record OR first exact-integer existence witness for an open parameter tuple; `N0` for exact verification/reproduction of known records; `OBSTRUCTION` for proved exact non-existence / upper bound.
- **R4 Parity & Negative Mutation Suite:** Every Python verifier must pass `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with `0` bare `assert`s and a mutation test suite proving every tampered matrix/sequence fails verification.

---

## Mission: Four Exact-Integer Record Hunts with Instant 1-Second Exact Verification

Use fast compiled C/C++ (`gcc -O3 -march=native` / OpenMP with bounded threads <= 4 so host stays responsive!) + exact Python/GMP verification to hunt genuine **`N1`** records across four classic high-impact combinatorial optimization benchmarks:

### Pillar A — Hadamard's Maximal $\pm 1$ Determinant Problem (`g(n)` for `n <= 45`, Orrick's Table)
- For $n \equiv 1, 2, 3 \pmod 4$, the exact maximal determinant $g(n) = \max_{M \in \{\pm 1\}^{n \times n}} |\det M|$ (equivalently D-optimal $\{0, 1\}$-designs of order $n-1$) has sharp Ehlich–Wojtas / Barba upper bounds and MANY open entries for $n \in \{19, 22, 23, 25, 26, 27, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43\}$!
- Specifically probe:
  - $n \equiv 2 \pmod 4$: Ehlich–Wojtas $2$-block circulant / block-symmetric Gram structures $M^T M = \mathrm{diag}(A, B)$ with $A = (n-2)I + 2J$, plus Goethals–Seidel / Brouwer / Orrick bordered-Hadamard perturbations & exact rank-1/rank-2 Sherman–Morrison determinant updates in C!
  - $n \equiv 3 \pmod 4$ (especially $n = 19, 23, 27, 31, 35, 39$) and $n \equiv 1 \pmod 4$ ($n = 25, 29, 33, 37, 41$): exact Barba / Ehlich block Gram search + fast incremental `Sherman–Morrison` / `Woodbury` rank-1 flips over $\mathbb{Z}$ / high-precision screening followed by **100% exact integer determinant certification** (`SymPy`/`Python` exact Bareiss algorithm or exact modular CRT determinant)!
- Compare EVERY found $|\det M|$ against live/published Orrick records! Even **one** strict improvement on Orrick's table is a classic headline pure-math `N1` record!

### Pillar B — Open Legendre Pairs (`LP(ℓ)` for Odd `ℓ`) & Weighing Matrices `W(n, w)` / Butson Hadamard `BH(n, q)`
1. **Legendre Pairs of Odd Length $\ell$:** Two $\{\pm 1\}$ sequences $A, B$ of odd length $\ell$ with $\sum A_i = \sum B_i = 1$ and $\mathrm{PAF}_A(s) + \mathrm{PAF}_B(s) = -2$ for all $1 \le s \le (\ell-1)/2$ (equivalently $|\hat{A}(k)|^2 + |\hat{B}(k)|^2 = 2\ell + 2$ for all $k \not\equiv 0 \pmod \ell$), which immediately construct Hadamard matrices of order $2\ell + 2$!
   - Check the exact live list of open lengths $\ell < 200$ (classic open lengths after Turner–Kotsireas–Koukouvinos–Seberry / Bright–Kotsireas–Ganesh 2020–2025: check specifically $\ell \in \{85, 87, 115, 117, 129, 133, 145, 147, 159, 161, 169, 175, 177, 185, 187, 195\}$ — verify which ones are STILL open in live literature!).
   - Use **exact compression factors** ($d \mid \ell$, e.g., $85 = 5 \times 17$, $87 = 3 \times 29$, $115 = 5 \times 23$, $117 = 9 \times 13$, $129 = 3 \times 43$, $133 = 7 \times 19$, $145 = 5 \times 29$, $147 = 3 \times 49$): solve the compressed PAF equations first (small integer vectors with exact PSD constraints) and decompress via fast C meet-in-the-middle / SAT-style backtracking / FFT-guided tabu search!
   - Also certify exact **non-existence / compression obstructions** (exact PSD / integer sum-of-squares impossibility for specific compression divisors or symmetry subgroups) if any arise!
2. **Weighing Matrices $W(n, w)$ & Butson Hadamard Matrices $BH(n, q)$:**
   - Hunt open entries in $W(n, w)$ (especially odd $n$ or $n \equiv 2 \pmod 4$, e.g. $W(2n, w)$ via two-circulant / four-circulant Goethals–Seidel arrays) and **Butson Hadamard matrices $BH(n, q)$** ($n \times n$ matrices of $q$-th roots of unity with $H H^* = n I$, checking open parameters for $q \in \{3, 4, 5, 6, 7, 8, 9, 10, 12\}$, $n \le 36$, e.g., $BH(14, 6)$, $BH(18, 6)$, $BH(21, 6)$, $BH(22, 6)$, $BH(26, 6)$, $BH(15, 5)$ etc. — verify live status first!). Every witness verified in exact cyclotomic ring $\mathbb{Z}[\zeta_q]$!

### Pillar C — Low-Autocorrelation Binary Sequences (LABS) & Merit-Factor Records ($N \ge 67$)
- Minimizing the aperiodic sidelobe energy $E(N) = \sum_{k=1}^{N-1} C_k^2$ (maximizing merit factor $F(N) = N^2 / (2 E(N))$) is a flagship benchmark in statistical physics (Bernasconi spin-glass model), radar/6G waveform design, and quantum optimization!
- Check live/published best-known energies for $N \in [67, 130]$ (Packebusch–Mertens 2016 exact through $N=66$, Bošković–Brglez–Brest skew-symmetric & general records for $N \ge 67$!).
- Run fast compiled C incremental-autocorrelation tabu/memetic/skew-symmetric & non-skew search for $N \in [67, 115]$ (both general and skew-symmetric for odd $N$). Any strict energy drop $E(N) < E_{\text{best}}(N)$ is a 100% exact-integer verified `N1` record!

### Pillar D — Pure-`Init` Lean 4 Kernel (`OrthogonalDesigns.lean`, `uncompiled_source`)
Write a clean, self-contained pure-`Init` Lean 4 (`v4.37.1`, `import Init` only, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`) module `OrthogonalDesigns.lean` formalizing:
1. Exact Hadamard / Weighing matrix orthogonality identities & Kronecker product closure ($W(n_1, w_1) \otimes W(n_2, w_2) = W(n_1 n_2, w_1 w_2)$).
2. Exact two-circulant / Goethals–Seidel array algebraic identity constructing $W(2n, w)$ or $H_{4n}$ from complementary/Legendre pairs ($\mathrm{PAF}_A + \mathrm{PAF}_B = -2 \implies$ exact Hadamard matrix of order $2\ell + 2$!).
3. Exact Parseval / Golay complementary pair identity ($|\hat{A}|^2 + |\hat{B}|^2 = 2N$) and exact integer lower bound on aperiodic energy $E(N) \ge \lfloor (N-1)/2 \rfloor$ parity constraint ($C_k \equiv N - k \pmod 2 \implies E(N)$ parity/congruence invariant!).
*(Do NOT invoke `lake` here — leave syntactically pristine as `uncompiled_source` for `--pool lean` compilation.)*

---

## Deliverables (write ALL inside current working directory)
1. `DOOR66_MAXDET_LEGENDRE_WEIGHING_LABS_REPORT.md` — concise, rigorous report with exact tables, live literature provenance, `N1`/`N0`/`OBSTRUCTION` verdicts, and `file:line` pointers.
2. Exact zero-float verifiers + negative mutation suite:
   - `verify_door66_exact.py` (verifies every maximal determinant matrix via exact Bareiss/integer det, every Legendre pair PAF, every Weighing/Butson matrix $H H^* = n I$ in exact $\mathbb{Z}[\zeta_q]$, and every LABS energy $E(N)$ + mutation tests!)
   - `run_r4.py` -> `R4.txt` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s)
3. Exact witness files (`results/maxdet/*.json`, `results/legendre/*.json`, `results/weighing_butson/*.json`, `results/labs/*.json`, `results/summary.csv`).
4. `OrthogonalDesigns.lean` (`uncompiled_source`, pure-`Init` Lean `v4.37.1`, `0 sorry`, `0 axiom`).
5. `SHA256SUMS` (100% verified via `sha256sum -c SHA256SUMS`).
