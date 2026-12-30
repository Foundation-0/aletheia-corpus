ALETHEIA-SCOPE: pure-lean

# Infinite 2D Half-Filled Square-Lattice Hubbard Hamiltonian Across the Mott Crossover ($U \in \{2, 4, 6, 12\}, n = 1, t' = 0$): Exact Rational CAR Sum-of-Squares Lower Bounds & Certified Double-Occupancy Brackets

## Pure Condensed-Matter Physics & Exact Algebraic Objective
Establish rigorous, exact-rational ground-state energy-per-site lower bounds $e_{\text{std}}(U)$ for the infinite 2D square-lattice Hubbard Hamiltonian at half filling ($n = 1, t' = 0, t = 1$):
$$h_{\text{std}}(U) = -\sum_{\langle x, y \rangle, \sigma \in \{\uparrow, \downarrow\}} (c_{x\sigma}^\dagger c_{y\sigma} + c_{y\sigma}^\dagger c_{x\sigma}) + U \sum_x n_{x\uparrow} n_{x\downarrow}$$
(ordered nearest-neighbor hopping sum per bond as in Han eq. 5; particle-hole shifted form $h_{\text{PH}}(U) = h_{\text{std}}(U) - \frac{U}{2} \sum_x (n_{x\uparrow} + n_{x\downarrow}) + \frac{U}{4} \sum_x 1$, so at $n = 1$, $e_{\text{std}}(U) = e_{\text{PH}}(U) + \frac{U}{4}$ — verify this exact constant shift on finite bipartite clusters before generating any certificate!).

Wait: check the sign and coefficient of the PH shift carefully!
At $n_x = n_{x\uparrow} + n_{x\downarrow}$:
$$U \left(n_{x\uparrow} - \tfrac{1}{2}\right)\left(n_{x\downarrow} - \tfrac{1}{2}\right) = U n_{x\uparrow} n_{x\downarrow} - \frac{U}{2}(n_{x\uparrow} + n_{x\downarrow}) + \frac{U}{4}.$$
Since $\langle n_{x\uparrow} + n_{x\downarrow} \rangle = 1$ at half filling,
$$e_{\text{PH}}(U) = e_{\text{std}}(U) - \frac{U}{2}(1) + \frac{U}{4} = e_{\text{std}}(U) - \frac{U}{4} \implies e_{\text{std}}(U) = e_{\text{PH}}(U) + \frac{U}{4}.$$
Verify that at $U = 8$: $U/4 = 2$, matching $e_{\text{std}}(8) - e_{\text{PH}}(8) = +2$! Check this relation explicitly against exact diagonalization on small clusters for every $U \in \{2, 4, 6, 12\}$.

## Verified Literature Targets (Read `LITERATURE_BENCHMARKS.md` in CWD)
From Xizhi Han, *Quantum Many-body Bootstrap*, `arXiv:2006.06002v2` (Table 2 & Table 3, numerical floating-point SDP, $K = 7$) and LeBlanc et al., PRX 5, 041041 (2015, `arXiv:1505.02290`, AFQMC):
- **$U = 2$:** Han $K = 7$ lower bound **`-1.221`** (AFQMC `-1.1763(2)`, $D_{\text{AFQMC}} = 0.1923(3)$, Han Table 3 $D \in [0.160, 0.224]$).
- **$U = 4$:** Han $K = 7$ lower bound **`-0.913`** (AFQMC `-0.8603(2)`, $D_{\text{AFQMC}} = 0.1262(2)$, Han Table 3 $D \in [0.106, 0.169]$).
- **$U = 6$:** Han $K = 7$ lower bound **`-0.705`** (AFQMC `-0.6568(3)`, $D_{\text{AFQMC}} = 0.0810(1)$, Han Table 3 $D \in [0.071, 0.117]$).
- **$U = 8$ (already certified separately):** Han $K = 7$ **`-0.565`**, AFQMC `-0.5247(2)`, already beaten at $e_{\text{std}}(8) \ge -\frac{41933872420224234341557}{75557863725914323419136} = -0.554990\dots$ and $-\frac{669497305724815777794505}{1208925819614629174706176} = -0.553795\dots$.
- **$U = 12$:** **NO published bootstrap lower bound** (Han Table 2 stops at $U = 8$; AFQMC `-0.3693(2)`, $D_{\text{AFQMC}} = 0.0278(1)$).

## Read-Only Reference Implementation
`$HOME/.cache/aletheia-snaps/hubbard_mott_ref/` contains the previously certified $U = 8, n = 1$ half-filled CAR SOS solver (`search/{ops.py,prob.py,sfprob.py,fam.py,fam2.py,final.py,final2.py,elim.cpp,ipm.cpp,sf.cpp,mkver.py,prune3.py,unfold.py,...}` and `verify_halffilled_hubbard.py`, `ed_sanity.py`).
- Copy whatever C++ / Python search sources you need into your local `./search/` working subdirectory and compile fresh binaries there with `OMP_NUM_THREADS=4` (keep CPU concurrency modest, max 4 threads, so host load remains gentle).
- **DO NOT invoke `lean`, `lake`, or `leanchecker` in this run!** Lean formalization will run in a separate later phase. Focus 100% of your budget on exact rational CAR SOS certificates, pure-Python zero-float verification, concavity / double-occupancy theorem & brackets, and mutation testing!

## Incremental Execution Cadence (Strict Checkpoints — Do Not Stall!)
You have `2400s` (40 minutes). Deliver working certified files continuously on disk:
1. **Minutes 0–10 (`U = 4` first!):** Generalize the PH + neutral spin-triplet CAR SOS search to arbitrary rational $U > 0$, verify exact ED sanity (`ed_sanity.py` at $U = 2, 4, 6, 12$), solve & rationalize **$U = 4$** to smash Han's `-0.913` cleanly (target `>= -0.900`, push as high as exact rational SDP allows), save `cert_u4.json.gz`, update `PROGRESS.md`.
2. **Minutes 10–18 (`U = 12` second!):** Solve & rationalize **$U = 12$** (first rigorous bootstrap bound in the strong-coupling Mott regime, target `>= -0.390`, push as close to AFQMC `-0.3693` as possible), save `cert_u12.json.gz`, update `PROGRESS.md`.
3. **Minutes 18–24 (`U = 6` third!):** Solve & rationalize **$U = 6$** to smash Han's `-0.705` (target `>= -0.692`, push as high as possible), save `cert_u6.json.gz`, update `PROGRESS.md`.
4. **Minutes 24–30 (`U = 2` fourth!):** Solve & rationalize **$U = 2$** to smash Han's `-1.221` (target `>= -1.208`, push as high as possible; check whether weak coupling benefits from longer-range 1-body hopping / particle-hole pair orbits in the basis!), save `cert_u2.json.gz`, update `PROGRESS.md`.
5. **Minutes 30–36 (Concavity Curve + Double-Occupancy Hellmann-Feynman Bounds + Unified Verifier):**
   - **Exact Continuous Mott Curve:** Since $e_{\text{std}}(U) = \inf_\rho \operatorname{Tr}[\rho (h_{\text{hop}} + U d)]$ is concave in $U$, the chord between any two certified points $(U_a, L_a)$ and $(U_b, L_b)$ is a **rigorous exact rational lower bound for every $U \in [U_a, U_b]$**! Include the exact $U = 0$ free-fermion lower bound $e_{\text{std}}(0) = -16/\pi^2$ (using an exact rational lower bound on $-16/\pi^2$, e.g., from $\pi > 3141592653589793/10^{15}$, proved in pure `Fraction` arithmetic!) together with $U \in \{2, 4, 6, 8, 12\}$ to certify $L(U) \le e_{\text{std}}(U)$ on the entire continuous interval $[0, 12]$.
   - **Exact Double-Occupancy Brackets $D(U) = \langle n_{0\uparrow} n_{0\downarrow} \rangle$:**
     By concavity of $e_{\text{std}}(U)$, for any $\delta > 0$ and any upper bound $E_{\text{ub}}(U) \ge e_{\text{std}}(U)$:
     $$\frac{L(U + \delta) - E_{\text{ub}}(U)}{\delta} \le D_+(U) \le D_-(U) \le \frac{E_{\text{ub}}(U) - L(U - \delta)}{\delta}.$$
     * If time permits (~2-3 min), also compute exact rational SOS certificates at narrow offsets $U \pm \delta$ (e.g., $\delta = 1/2$ or $1/4$ around $U = 4, 6, 8$ — or test whether the same orbit basis re-solves in seconds!) to tighten the Hellmann-Feynman double-occupancy slopes!
     * Compute BOTH:
       (a) **Direct comparison with Han Table 3** using LeBlanc AFQMC upper bound $E_{\text{AFQMC}}(U) + 2\sigma$ (state clearly that this bracket is conditional on $e_{\text{std}}(U) \le E_{\text{AFQMC}} + 2\sigma$, matching Han's Table 3 convention), AND
       (b) **Fully unconditional rigorous double-occupancy brackets** using an exact rational infinite-lattice variational upper bound $E_{\text{var}}(U) \ge e_{\text{std}}(U)$ (for example, exact rational open $2 \times 2$ or $2 \times 4$ tiled cluster upper bound, OR exact rational AF Hartree-Fock variational state evaluated rigorously in `Fraction` arithmetic — prove the variational inequality cleanly!).
   - **Zero-Float Standalone Verifier (`verify_mott_curve.py`):**
     * Pure Python standard library only (`int`, `fractions.Fraction`, `gzip`, `json`, `hashlib`, zero floats in any verification arithmetic, zero bare `assert` statements — raise explicit `ValueError`).
     * Independently reconstructs the CAR algebra, checks every Gram matrix via exact rational $LDL^\top$ (positive semidefinite, zero negative pivots), checks exact polynomial identity $h_{\text{PH}}(U) - e_{\text{PH}} = \text{SOS} + \text{Ward/translation coboundaries}$, checks exact shift $e_{\text{std}} = e_{\text{PH}} + U/4$, verifies the continuous piecewise-linear concavity envelope, verifies the double-occupancy inequalities, and runs `>= 20` deterministic mutations per certificate (`>= 80` total mutations, `100%` kill rate, including `1-ULP` bound tightening, wrong $U$, wrong sign, rank-1 negative perturbation, dropped Ward term, swapped spin index).
     * Run `3× R4` parity checks (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical stdout SHA-256 across all 3 invocations!
6. **Minutes 36–40 (Final Report):**
   - Write `OPUS21_MOTT_CURVE_REPORT.md` containing:
     * Exact rational fractions & 15-digit decimals for every certified $U$, exact gains over Han Table 2 (`K = 7`), gap to AFQMC, orbit counts, Ward row counts, and SHA-256 digests of every `.json.gz` certificate.
     * Continuous concavity lower bound table across $U \in [0, 12]$ and exact double-occupancy brackets (both AFQMC-conditional vs Han Table 3 and unconditional variational).
     * Exact `3× R4` stdout SHA-256 receipts, exact ED cluster cross-check table, and mutation kill count (`X/X`, `0` survived).
     * Honest scope accounting (`N0`/`N1`/`N2`), noting clearly which results are exact-rational Python-verified (ready for subsequent pure-`Init` Lean 4.37.1 formalization).

## Strict Hygiene Rules
- Pure CPU only (`OMP_NUM_THREADS=4`, `OPENBLAS_NUM_THREADS=4`); keep peak RAM `< 6 GiB`.
- Zero `lean` / `lake` / `leanchecker` calls in this run.
- Zero external network calls; zero edits outside your working directory.
- Do not leave stray temporary files or `__pycache__` directories (`PYTHONDONTWRITEBYTECODE=1`).
