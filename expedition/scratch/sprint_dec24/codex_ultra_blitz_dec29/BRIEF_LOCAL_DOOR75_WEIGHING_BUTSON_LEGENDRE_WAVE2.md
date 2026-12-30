# Wave 2 Breakthrough Brief: Mass Closing of Open Weighing Matrix Gaps (Kharaghani 8-Block & Group-Developed Arrays), Open Butson Hadamard Matrices BH(n,q) & Open Legendre Pairs

## Context & Prior Breakthrough to Unlock
A prior exact-certificate run (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door66_maxdet_legendre_weighing_labs/`, READ-ONLY — NEVER modify!) just constructed **4 exact `N1` weighing matrices at order `n = 184`** (`W(184, 95)`, `W(184, 127)`, `W(184, 143)`, `W(184, 159)`) filling 4 of the 39 open gaps in Perreault's Table 3 (`https://github.com/mik-tf/weighing-matrices-160`), using 8 symmetric length-23 circulants — AND proved an **exact obstruction** showing 8 *symmetric* length-23 circulants cannot reach odd $w \ge 169$!

**KEY MATHEMATICAL UNLOCK:** Kharaghani's 8-block orthogonal array (`OD(8; 1,1,1,1,1,1,1,1)` with back-circulant reversal $R$) requires **ONLY that the 8 circulants commute pairwise** (which ALL circulants automatically satisfy — **NO symmetry restriction on the 8 sequences!!**) and have total periodic autocorrelation $\sum_{i=1}^8 \mathrm{PAF}(a_i, s) = 0$ for $s \ne 0$ and $= w$ at $s = 0$! Removing the symmetry restriction completely bypasses the symmetric-only obstruction AND opens the ENTIRE frontier of open weighing matrices $W(8m, w)$ and $W(4m, w)$ across $n \in [100, 264]$!

Inspect `door66_maxdet_legendre_weighing_labs/DOOR66_MAXDET_LEGENDRE_WEIGHING_LABS_REPORT.md` and `designs/` (read-only!) first so you do NOT duplicate `W(184, 95/127/143/159)` or any already-known weights in `mik-tf/weighing-matrices-160` / Perreault / Arithmoi / Koukouvinos–Seberry!

Write all new code, matrices, certificates, proofs, and reports strictly inside your current working directory (`door75_weighing_butson_legendre_wave2/`).

## Three High-Impact Pillars

### Pillar A — Mass Closing of Open Weighing Matrix Gaps $W(n, w)$ Across Orders $n = 104..248$ (Targeting 15–40+ Brand-New `N1` Matrices!)
1. **Fetch Live Open-Gap Frontier Tables:** Retrieve exact known vs. open $(n, w)$ tables from live public sources (recording exact URLs, commit SHAs, and UTC date):
   - `https://github.com/mik-tf/weighing-matrices-160` (and Perreault's Table 3 / `library.arithmoi.org` weighing matrix tables for orders `n <= 200+`, plus newer surveys for `n = 180, 184, 188, 196, 200, 216, 232`!).
   - Build an explicit verified list of **genuinely OPEN $(n, w)$ gaps** (explicitly excluding `W(184, 95/127/143/159)` and every entry already in any located public table or survey!).
2. **Blazing-Fast C++17 FFT/DFT-PSD + Meet-in-the-Middle + Simulated Annealing / Tabu Engine (`g++ -O3 -march=native`):**
   - **Engine 1 — Non-Symmetric Kharaghani 8-Circulant Array (`n = 8m`):** Attack ALL remaining open gaps at **`n = 184` ($m = 23$, including odd $w \ge 169$ that bypassed the symmetric obstruction!)**, plus **`n = 136` ($m=17$), `n = 152` ($m=19$), `n = 168` ($m=21$), `n = 184` ($m=23$), `n = 200` ($m=25$), `n = 216` ($m=27$), `n = 232` ($m=29$), `n = 248` ($m=31$)**!
     - Use exact **row-sum decomposition** $\sum_{i=1}^8 r_i^2 = w$ + exact **DFT/PSD sum condition** $\sum_{i=1}^8 |\hat{a}_i(k)|^2 = w$ ($\forall k$) + fast C++17 incremental PAF-energy tabu/walksat/meet-in-the-middle matching of pairs/quadruples of ternary `{-1,0,+1}` sequences!
     - Notice: for any 8 circulants $A_1, \dots, A_8$ of order $m$ satisfying $\sum A_i A_i^T = w I_m$, verify BOTH the exact PAF sum AND construct the full explicit $8m \times 8m$ Kharaghani block matrix $W$ using $R$ (reversal matrix) so that $W W^T = w I_{8m}$ holds **exact entry-by-entry in integer arithmetic**!
   - **Engine 2 — Goethals–Seidel 4-Block & Non-Cyclic Group-Developed (`C_a x C_b`, `D_m`, `Q_8`) Weighing Matrices (`n = 4m`):** Attack open gaps at $n = 4m$ (especially $n = 116, 124, 132, 140, 148, 156, 164, 172, 180, 188, 196$) using 4-circulant / 4-group-developed arrays with non-symmetric sequences and exact row-sum decomposition $r_1^2 + r_2^2 + r_3^2 + r_4^2 = w$!
   - Target **at least 15–30+ brand-new exact `N1` weighing matrices** filling live open gaps!

### Pillar B — Open Butson Hadamard Matrices $BH(n, q)$ & Open Binary Legendre Pairs ($\ell < 200$)
1. **Open Butson Hadamard Matrices $BH(n, q)$:**
   - Fetch the live Lampio–Östergård–Szöllősi / Egan–Flannery–Ó Catháin open $BH(n, q)$ existence table (recording exact URL & table date).
   - Search open $(n, q)$ cells (especially $q \in \{3, 4, 5, 6, 7, 8, 9, 10, 12\}$ and $n \le 64$) via cocyclic / 2-circulant / 4-circulant / bordered-circulant / group-developed C++17 search + exact cyclotomic polynomial remainder verification modulo $\Phi_q(x)$ (zero floats!). Also prove exact number-theoretic / determinant-norm **OBSTRUCTIONS** for any ruled-out $(n, q)$ cell (extending `Door 66`'s `BH(15,5)` proof to other open cells where prime-ideal factorization in $\mathbb{Z}[\zeta_q]$ obstructs $\alpha \bar\alpha = n^n$!).
2. **Open Binary Legendre Pairs ($\ell \in \{115, 145, 147, 159, 161, 169, 175, 177, 185, 187, 195\}$):**
   - For composite open lengths $\ell = a \cdot b$ (especially **`115 = 5 \times 23`**, **`145 = 5 \times 29`**, **`147 = 3 \times 49 = 7 \times 21`**, **`161 = 7 \times 23`**, **`169 = 13 \times 13`**, **`175 = 5 \times 35 = 7 \times 25`**), deploy **compression + exact PSD-constant filtering** (compressing length $\ell$ to divisors $a$ and $b$, finding exact integer compressed pairs $(A, B)$ with $\mathrm{PAF}(A, s) + \mathrm{PAF}(B, s) = -2$ for $s \ne 0$, then lifting to full length $\ell$ via C++17 SAT/backtracking/tabu)!
   - Even **ONE** solved open binary Legendre pair below 200 (like $\ell = 115$, the smallest remaining open length on Earth after Kotsireas–Koutschan–Turner solved 77, 85, 87, 117, 129, 133, 143!) would be an **INSTANT WORLD-HISTORIC COMBINATORICS BREAKTHROUGH**! Honestly report any new pair (`N1`) OR exact new compression-class / fixed-multiplier `OBSTRUCTION`s!

### Pillar C — Pure-`Init` Lean `4.37.1` Formalization `KharaghaniWeighing.lean`
- Write a completely self-contained pure-`Init` Lean `4.37.1` module `KharaghaniWeighing.lean` (`0 sorry`, `0 axiom`, `0 native_decide`, `0 Mathlib`; clearly marked `uncompiled_source` unless compiled cleanly).
- Formalize:
  1. **Exact Kharaghani 8-Block Orthogonal Array Identity:** Given 8 commuting matrices $A_1, \dots, A_8$ and an involution $R$ satisfying $R^2 = I$, $R^T = R$, and $A_i R = R A_i^T$ (automatically satisfied by ALL circulants with reversal $R$!), prove algebraically that the $8\times 8$ Kharaghani block matrix $K(A_1, \dots, A_8, R)$ satisfies $K K^T = (\sum_{i=1}^8 A_i A_i^T) \otimes I_8$ — **WITH ZERO SYMMETRY ASSUMPTION ON $A_i$**!
  2. **Exact Goethals–Seidel 4-Block Identity:** Prove $GS(A, B, C, D, R) \cdot GS^T = (A A^T + B B^T + C C^T + D D^T) \otimes I_4$!
  3. **Exact Periodic Autocorrelation -> Circulant Gram Identity** and **Exact Legendre-Pair Bordered Hadamard Identity**!

## Verification, Honesty & Hygiene Standards
- **Zero-Shared-Code Independent Verifier:** Write `verify_wave2_weighing_exact.py` and `run_r4_all.py` using Python standard library only (`int`, `json`, `hashlib`), checking EVERY single claimed matrix from scratch:
  1. For every weighing matrix $W(n, w)$: verify entries strictly in $\{-1, 0, +1\}$, expand the full $n \times n$ matrix $W$ from its compact generator specification, and check **exact integer matrix product $W W^T = w I_n$** (every diagonal $= w$, every off-diagonal $= 0$)!
  2. For every Butson Hadamard matrix $BH(n, q)$: verify exact integer exponent entries in $\{0, \dots, q-1\}$ and exact polynomial remainder $\equiv 0 \pmod{\Phi_q(x)}$ for every off-diagonal Hermitian inner product!
  3. For every Legendre pair $(\ell, A, B)$: verify entries strictly in $\{-1, +1\}$, exact sums, every periodic shift $\mathrm{PAF}(A, s) + \mathrm{PAF}(B, s) = -2$, and full $(2\ell+2) \times (2\ell+2)$ bordered Hadamard orthogonality $H H^T = (2\ell+2) I$!
- **Strict 3x R4 Parity:** Run `run_r4_all.py` across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, confirming byte-identical receipts and **ZERO bare `assert` statements** anywhere!
- **Adversarial Mutation Suite:** Reject 100% of single-entry flips, alphabet corruptions (`+2`), wrong weights, non-commuting block corruptions, and cyclotomic phase shifts across all 3 R4 modes.
- **No `.zip` archives or compiled binaries in results:** Store compact generator JSONs (so `results/` stays clean & lightweight while expanding to full verified $n \times n$ matrices at replay time!) with a verified `SHA256SUMS` manifest.
- **Honest Novelty & Clean Prose:** Tag `N1` ONLY for genuinely open parameters against the live retrieved frontier tables (citing exact URL, commit SHA/table, and UTC date — never claiming worldwide priority unconditionally). Zero internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), zero `/home/<user>` paths, zero model/vendor/CLI names, zero em dashes (`—`).

## Deliverables (in current working directory)
1. `DOOR75_WEIGHING_BUTSON_LEGENDRE_WAVE2_REPORT.md` — concise, publication-grade summary with complete comparator table, every new `N1` weighing matrix / $BH(n,q)$ / Legendre pair + compact generator index, proved obstructions, mutation audit, and Lean theorem index.
2. `run_r4_all.py`, `verify_wave2_weighing_exact.py`, `R4.txt`, `SHA256SUMS`.
3. `results/` containing compact verified generator JSONs & summary CSV.
4. `KharaghaniWeighing.lean` (pure-`Init` Lean `4.37.1`).
