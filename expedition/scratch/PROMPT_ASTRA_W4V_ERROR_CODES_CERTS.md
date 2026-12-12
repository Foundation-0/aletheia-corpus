# Wave 4V — NEW PARALLEL RESEARCH REPO: `Foundation-0/error-codes-certs` (Exact-Fq Classical & Quantum Stabilizer Coding Theory, MacWilliams Dual Weight Enumerator, Delsarte-LP & Quantum Singleton/Hamming Certifier)

You are an autonomous frontier coding-theory, quantum-error-correction & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4v-error-codes-certs` (target new public repo: `Foundation-0/error-codes-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified exact-$\mathbb{F}_q/\mathbb{Q}$ + standalone C11 (`__int128`) classical & quantum stabilizer error-correcting code certification engine:

1. **Exact Classical Linear Codes Over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$ & MacWilliams Identity Certifier:**
   - Certify generator/parity-check orthogonality $G H^\top = 0$, exact minimum distance $d_{\min}$ (by exhaustive codeword/syndrome certification), exact weight enumerator $W_C(x,y)$ AND dual weight enumerator $W_{C^\perp}(x,y)$, verifying the **exact MacWilliams polynomial identity** $W_{C^\perp}(x,y) = \frac{1}{|C|} W_C(x + (q-1)y, x - y)$ coefficient-by-coefficient in exact $\mathbb{Z}$!
   - Cover canonical extremal codes: Hamming `[7,4,3]_2`, extended Hamming `[8,4,4]_2` (self-dual!), ternary Golay `[11,6,5]_3` & extended `[12,6,6]_3` (self-dual!), binary Golay `[23,12,7]_2` & `[24,12,8]_2`, Reed–Solomon MDS `[6,3,4]_7` & `[8,4,5]_9` (or `[6,2,5]_7` over prime $\mathbb{F}_7$!), and First-Order Reed–Muller `RM(1,4) = [16,5,8]_2`!
2. **Exact-$\mathbb{Q}$ Singleton, Hamming, Plotkin, Griesmer & Krawtchouk / Delsarte Linear-Programming Upper-Bound Certifier:**
   - Implement exact rational Krawtchouk polynomials $K_k(x; n, q)$ and certify exact rational **Delsarte LP dual feasibility certificates** $\alpha(x) = \sum_{k=0}^n \alpha_k K_k(x; n, q)$ ($\alpha_0 = 1$, $\alpha_k \ge 0$, $\alpha(j) \le 0$ for $j \ge d$) proving **zero-slack optimality** for `[7,4,3]_2`, `[8,4,4]_2`, `[11,6,5]_3`, `[12,6,6]_3`, `[16,5,8]_2`, `[23,12,7]_2`, `[24,12,8]_2`!
   - Also certify **non-existence / impossibility refutations** via exact Griesmer & Delsarte dual witnesses (e.g., proving `[15, 8, 5]_2` and `[8, 5, 4]_2` CANNOT exist, AND exhibiting exact rational cases where Delsarte LP strictly beats Singleton, Hamming, AND Griesmer simultaneously!).
3. **Exact Symplectic $\mathbb{F}_2^{2n}$ Quantum Stabilizer & CSS Code Certifier (`[[5,1,3]]`, `[[7,1,3]]`, `[[9,1,3]]`, `[[15,7,3]]`, `[[23,1,7]]` Quantum Golay):**
   - Represent $n$-qubit Pauli stabilizers as binary symplectic matrices $S = (X \mid Z) \in \mathbb{F}_2^{r \times 2n}$ with exact symplectic inner product $S J S^\top = 0 \pmod 2$ ($J = \begin{pmatrix} 0 & I_n \\ I_n & 0 \end{pmatrix}$ — proving exact commutativity of ALL stabilizer generators!).
   - Certify exact **quantum distance $d$** (checking EVERY weight-$<d$ Pauli error $E$ either anticommutes with at least one stabilizer $S J E^\top \ne 0$, OR lies in the stabilizer group itself — proving exact **degeneracy** of Shor `[[9,1,3]]` where weight-2 $Z_i Z_j$ stabilizers lie inside $\mathcal{S}$, vs non-degenerate perfection of Laflamme `[[5,1,3]]` saturating BOTH the Quantum Hamming bound $1 + 3\cdot 5 = 16 = 2^{5-1}$ AND the Quantum Singleton bound $n - k \ge 2(d-1)$!).
   - Certify exact **Quantum MacWilliams / Shor–Laflamme weight enumerators** $A(z)$ and $B(z)$ satisfying $B(z) = \frac{1}{2^{n-k}} (1+3z)^n A\!\left(\frac{1-z}{1+3z}\right)$ identically in exact $\mathbb{Z}[z]$!
   - Certify an explicit **Quantum Singleton violation refutation** (proving no `[[4,1,3]]` quantum code can exist, and verifying a deliberately non-commuting broken stabilizer fails $S J S^\top = 0$!).
4. **Standalone Zero-Dependency C11 (`__int128`) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/error_codes_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently verifying EVERY classical linear code, MacWilliams dual identity, Krawtchouk/Delsarte dual LP optimality & impossibility certificate, binary symplectic Pauli commutativity, quantum distance/degeneracy (`[[5,1,3]]`, `[[7,1,3]]`, `[[9,1,3]]`, `[[23,1,7]]`), and Shor–Laflamme quantum MacWilliams identity!
   - `WHY_ANALYSIS.md`: peel WHY both classical MacWilliams duality and quantum Shor–Laflamme duality arise from the EXACT SAME finite-Abelian Fourier transform (Pontryagin / Krawtchouk association scheme) on $\mathbb{F}_q^n$ and symplectic $\mathbb{F}_2^{2n}$, AND WHY quantum codes pay the factor-of-2 Singleton penalty $n - k \ge 2(d-1)$ (no-cloning theorem!), stopping cleanly at information-theoretic & harmonic-analysis bedrock. Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package + CLI passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4V_ERROR_CODES_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified classical/Delsarte/Quantum-CSS/Shor-Laflamme results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
