# Local ULTRA Door 35 — Exact Fast Matrix Multiplication World Records Over Q (<9, 13, 16> <= 1,143 Products + CRT Bilinear Schemes)

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door35_fmm_records_q`
**Target report:** `DOOR35_FMM_RECORDS_Q_REPORT.md`
**Strict constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`). ZERO bare asserts in verification scripts (R4 3/3 compliant: `-I -B`, `-I -O -B`, `-I -B -W error`). ZERO Claude mentions/calls. Honest `N0`/`N1`/`N2` prior-art audit against ALL public FMM rank tables (`fmm.univ-lille.fr` / Sedoglavic, `dronperminov/fastmatrixmultiplication`, `heht24-cyber/fmm-oblique-records`, Kauers–Moosbauer, AlphaTensor, AlphaEvolve, and 2024–2026 arXiv papers).

## Context & Objective
Lowering the exact bilinear rank $R_{\mathbb{Q}}(\langle m, n, p \rangle)$ of small-to-medium rectangular matrix multiplication over $\mathbb{Q}$ (with **zero floating-point approximation** — exact integer/rational factors $U, V, W$ satisfying $\sum_{r=1}^R (U_r \cdot A)(V_r \cdot B) W_r = A B$ identically!) directly beats decades-old algebraic complexity records AND yields hardware-deployable structured GEMM schemes for `Moissanite-Labs/kernels`!

## Required Deliverables
1. **Live Prior-Art Table Pin:**
   - Fetch and pin the live FMM tables from `dronperminov/fastmatrixmultiplication`, `heht24-cyber/fmm-oblique-records`, and Sedoglavic's FMM table (`fmm.univ-lille.fr` / GitHub mirrors), recording exact URLs, commit SHAs, and current best ranks over $\mathbb{Q}$ (and $\mathbb{Z}$ / $\mathbb{F}_2$ / $\mathbb{C}$) for every target format!
2. **Exact Rational Constructions Beating Live Tables:**
   - **Primary Target 1:** Construct an exact bilinear scheme over $\mathbb{Q}$ (and check $\mathbb{Z}$ denominator minimal height!) for **$\langle 9, 13, 16 \rangle$ with $\le 1,143$ multiplications** (vs `1,167` in published tables — a `-24` product improvement!), plus check all neighbor rectangular shapes $\langle m, n, p \rangle$ unlocked by the same algebraic decomposition / block-composition / trilinear / Chinese Remainder Theorem (CRT) / oblique-base lifting!
   - **Primary Target 2:** Construct exact **CRT / cyclotomic / polynomial-multiplication bilinear schemes** (e.g., `96`-product CRT schemes or better rectangular shapes in the $4\le m,n,p\le 16$ range) that beat the live public tables over $\mathbb{Q}$ or $\mathbb{Z}$ with small exact rational coefficients (`{0, ±1, ±2, ±1/2, ...}` preferred for hardware utility!).
   - Check EVERY candidate against ALL table permutations $(m,n,p), (m,p,n), (n,m,p), (n,p,m), (p,m,n), (p,n,m)$ and against trivial direct-sum / Kronecker compositions of existing table records (so we ONLY claim genuine records that beat both the live table AND all compositions of published table entries!).
3. **Zero-Shared-Code Exact Integer/Rational Tensor Expansion Verifier (`verify_door35_fmm.py`):**
   - Independently reconstructs the full bilinear tensor $T_{i,j; k,l; u,v} = \sum_{r=1}^R U_{r,i,j} V_{r,k,l} W_{r,u,v}$ using **EXACT integer arithmetic** (clearing exact common denominators once and checking $D \cdot \delta_{i,u}\delta_{j,k}\delta_{l,v}$ identically on ALL $m \cdot n \cdot n \cdot p \cdot m \cdot p$ tensor entries — ZERO random probing, 100% exhaustive algebraic identity verification!).
   - Also compiles or runs a fast exact integer check for every scheme AND checks `>= 12` adversarial corruption tests (drop 1 rank-1 term, flip 1 sign, perturb 1 entry by 1, swap two indices, drop denominator) that MUST ALL fail.
   - Runs R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare asserts) with byte-identical outputs!
4. **Save All Exact Schemes** in canonical JSON/compressed-text format under `./schemes/` with `SHA256SUMS`, ready for PR to `Foundation-0/math0` and `Moissanite-Labs/kernels` (and optional upstream submission to `dronperminov/fastmatrixmultiplication` after PI review).
5. **Write `DOOR35_FMM_RECORDS_Q_REPORT.md`** with live table comparison (including all 6 permutations and Kronecker closure check), exact coefficient/denominator/additive-complexity stats, prior-art `N0`/`N1`/`N2` table, and R4 3/3 verification receipt.
