# Wave 4U — NEW PARALLEL RESEARCH REPO: `Foundation-0/lattice-certs` (Exact-Z/Q Sphere-Packing, E8 & Leech Lambda24 Even-Unimodular Lattice, Golay G24, Theta-Series Modular Identities & Delsarte Kissing-Number Certifier)

You are an autonomous frontier lattice-geometry, sphere-packing & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4u-lattice-certs` (target new public repo: `Foundation-0/lattice-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified Python (`fractions.Fraction` / `int`) + standalone C11 (`__int128`) sphere-packing, unimodular-lattice & harmonic-analysis kissing-number certification engine:

1. **Exact Basis, Determinant, Evenness, Dual & Kissing-Shell Certifier for Canonical Optimal Lattices ($A_2, D_4, E_8, \Lambda_{24}$ Leech):**
   - Certify exact rational/scaled-integer Gram matrices $G = B B^\top$, exact Bareiss determinant ($\det G = 1$ for unimodular $E_8$ and $\Lambda_{24}$, $3/4$ for $A_2$, $4$ for $D_4$ in integer scale), exact **evenness** ($v^\top G v \in 2\mathbb{Z}$ for all $v \in \mathbb{Z}^n$), and exact **Hermite packing invariants** $\gamma_n = \lambda_1^2 / (\det G)^{1/n}$ ($\gamma_2^2 = 4/3$, $\gamma_4^4 = 4$, $\gamma_8^8 = 256 \implies \gamma_8 = 2$, $\gamma_{24}^{24} = 4^{24} \implies \gamma_{24} = 4$!).
   - Explicitly enumerate and certify ALL minimal vectors (exact norm, exact count, exact pairwise inner-product distribution!) for $A_2$ (`6`), $D_4$ (`24`), **$E_8$ (`240` roots of norm² `2`, inner products $\in \{\pm 2, \pm 1, 0\}$, zero shorter nonzero vectors proved via exact Babai/LLL/Cholesky-rational sphere bound!)**, AND construct the exact **Extended Binary Golay Code $\mathcal{G}_{24}$ (`[24, 12, 8]_2`, `4,096` codewords, exact weight enumerator $1 + 759 x^8 + 2576 x^{12} + 759 x^{16} + x^{24}$)** and its **Construction-A / Leech Lattice $\Lambda_{24}$** (`196,560` minimal vectors of norm² `4`: `97,152` shape $(\pm 2^8, 0^{16})$ + `98,304` shape $(\pm 3, \pm 1^{23})$ + `1,104` shape $(\pm 4^2, 0^{22})$, proving **ZERO norm² `2` roots** in $\Lambda_{24}$!!).
2. **Exact-$\mathbb{Z}$ Theta-Series & Modular-Form Identities ($E_4, \Delta$):**
   - Certify exact coefficient-by-coefficient theta-series equality:
     - $\Theta_{E_8}(q) = E_4(q) = 1 + 240 \sum_{m \ge 1} \sigma_3(m) q^{2m}$ verified by direct exact lattice enumeration through $q^{10}$ (`1 + 240 q^2 + 2160 q^4 + 6720 q^6 + 17520 q^8 + 30240 q^{10}`) AND exact self-dual Poisson summation consistency!
     - $\Theta_{\Lambda_{24}}(q) = E_4(q)^3 - 720 \Delta(q) = 1 + 196560 q^4 + 16773120 q^6 + 398034000 q^8 + \dots$ where $\Delta(q) = q^2 \prod_{m \ge 1}(1-q^{2m})^{24}$ (confirming the exact `0` coefficient on $q^2$, `196,560` on $q^4$, and exact **Ramanujan $\tau(n)$** arithmetic consistency!).
3. **Exact-$\mathbb{Q}$ Delsarte–Odlyzko–Sloane Linear-Programming Kissing-Number Sharpness Certifier (Dimensions `8` and `24` — Zero Floats!):**
   - Implement exact rational Gegenbauer polynomials $C_k^{(\alpha)}(t)$ ($\alpha = n/2 - 1$) and certify Odlyzko–Sloane's **EXACT rational magic polynomials** $f_8(t) = \sum_{k=0}^6 c_k C_k^{(3)}(t)$ and $f_{24}(t) = \sum_{k=0}^{10} c_k C_k^{(11)}(t)$ satisfying:
     - $c_0 = 1$, $c_k \ge 0$ for all $k \ge 1$ (exact rational non-negativity!),
     - $f_n(t) \le 0$ for ALL $t \in [-1, 1/2]$ — proved with ZERO floating point by exact rational factorization $(t - 1/2) \cdot (\text{exact squared factors}) \cdot (\text{exact positive remainder})$ / exact Sturm root-isolation on $[-1, 1/2]$!
     - Evaluating $f_8(1) = 240$ and $f_{24}(1) = 196,560$ in exact $\mathbb{Q}$ — giving an airtight **exact rational proof** that $\tau_8 \le 240$ (hence $= 240$ via $E_8$) and $\tau_{24} \le 196,560$ (hence $= 196,560$ via $\Lambda_{24}$)!
   - Also certify the exact **sharpness failure / non-tight gap** in $d = 4$ (Delsarte bound `25.55...` vs actual $\tau_4 = 24$, showing why `1`-variable LP is sharp at `d=8, 24` yet leaves a strict gap at `d=4` where Musin's extension is needed!).
4. **Standalone Zero-Dependency C11 (`__int128`) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/lattice_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently verifying $A_2, D_4, E_8, \Lambda_{24}$ Gram determinants/evenness, Golay `G24` `[24,12,8]` weight enumerator (`4,096` words + `0` weight-4 words), Leech `196,560` count & zero-root check, $E_4 / \Delta$ theta-series identities, and the exact rational Odlyzko–Sloane Gegenbauer polynomials proving $\tau_8 = 240$ and $\tau_{24} = 196,560$!
   - `WHY_ANALYSIS.md`: peel WHY dimensions `8` and `24` sit at miraculous exact sharpness (`E_8` & `Lambda_24` spherical 7- and 11-designs, modular-form space $\dim M_4 = 1$, $\dim M_{12} = 2$ forcing unique theta series, zero-slack root coincidence of the Odlyzko–Sloane polynomials with the exact inner-product sets $\{-1, -1/2, 0, 1/2\}$ and $\{-1, -1/2, -1/4, 0, 1/4, 1/2\}$!), stopping cleanly at harmonic-analysis & modular-form bedrock. Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package + CLI passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan` (perturbed Gegenbauer coefficient making $f(t)>0$ on $[-1,1/2]$, broken Golay parity bit, altered Leech norm²=2 vector, broken theta coefficient, non-unimodular determinant).
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4U_LATTICE_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified $E_8$/Golay/Leech/theta/Odlyzko–Sloane $\tau_8=240, \tau_{24}=196560$ results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
