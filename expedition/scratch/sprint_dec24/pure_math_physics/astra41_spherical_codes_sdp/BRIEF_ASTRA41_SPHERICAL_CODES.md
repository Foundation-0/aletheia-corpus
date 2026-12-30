# ASTRA-41 · Exact-Rational 3-Point Semidefinite & Positivstellensatz Certificates for Spherical Codes and the Tammes Problem (`Foundation-0/quotient-lp-bounds`)

## 1. Scientific Mandate
Discover, prove, and certify exact-rational, zero-float upper bounds on **spherical codes $A(d, s)$** (maximum cardinality of a subset $C \subset S^{d-1}$ with pairwise inner products $\langle x, y \rangle \le s$ for all $x \neq y \in C$) and the **Tammes problem** on $S^2$ and $S^3$ (maximum minimum angular separation $\theta_N$ / minimum $s_N = \cos\theta_N$ of $N$ points on $S^{d-1}$), using **Bachoc–Vallentin 3-point semidefinite programming** paired with **exact-rational Putinar/Schmüdgen Sum-of-Squares (SOS) Positivstellensatz certificates** over $\mathbb{Q}[u, v, t]$ (and, where helpful, higher-order or geometric cap-packing cuts).

Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra41_spherical_codes_sdp/` (CPU-only: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`).

## 2. Exact Mathematical Architecture (Zero Floating-Point Trust!)
Recall Bachoc–Vallentin's 3-point SDP bound on $S^{d-1}$:
- Let $P_k^{(d)}(t)$ be the normalized Gegenbauer (ultraspherical) polynomials with $P_k^{(d)}(1) = 1$, and let $S_k^{(d)}(u, v, t)$ be the exact-rational Bachoc–Vallentin symmetric harmonic matrix polynomials of size $(D - k + 1) \times (D - k + 1)$ (symmetrized over the $S_3$ permutations of $(u, v, t)$).
- For any code $C \subset S^{d-1}$ with pairwise inner products in $[-1, s]$, the triple-inner-product distribution lies inside the compact basic closed semialgebraic triangle domain:
  $$\Delta_s = \{(u, v, t) \in \mathbb{R}^3 : -1 \le u, v, t \le s, \; g(u, v, t) := 1 + 2uvt - u^2 - v^2 - t^2 \ge 0\}.$$
- If there exist exact-rational scalars $a_k \ge 0$ ($1 \le k \le D_2$), exact-rational symmetric PSD matrices $F_k \succeq 0$ ($0 \le k \le D_3$), and an **EXACT-RATIONAL PUTINAR/SCHMÜDGEN SOS DECOMPOSITION** proving that:
  1. $f_2(t) := 1 + \sum_{k=1}^{D_2} a_k P_k^{(d)}(t) + \langle F_0, S_0^{(d)}(t, t, 1) \rangle \le 0$ for all $t \in [-1, s]$ (via exact univariate Lukács/Markov-Lukács SOS identity on $[-1, s]$: $-f_2(t) = \sigma_0(t) + (s - t)(t + 1)\sigma_1(t)$ or $(s-t)\sigma_a(t) + (t+1)\sigma_b(t)$ with exact-rational PSD Gram matrices!), AND
  2. $f_3(u, v, t) := \sum_{k=0}^{D_3} \langle F_k, S_k^{(d)}(u, v, t) \rangle \le 0$ for all $(u, v, t) \in \Delta_s$ (via exact $S_3$-invariant trivariate Putinar/Schmüdgen SOS identity:
     $$-f_3(u, v, t) = \sigma_0 + g \cdot \sigma_g + \sum_{\text{sym}} (s - u)(u + 1)\sigma_1 + \dots \quad \text{over } \mathbb{Q}[u, v, t]$$
     where EVERY polynomial identity holds **EXACTLY coefficient-by-coefficient in $\mathbb{Q}[u,v,t]$** and EVERY Gram matrix $Q_\alpha \succeq 0$ is verified by exact-rational $LDL^T$!),
  then **WITHOUT ANY FLOATING-POINT ASSUMPTION**, for EVERY spherical code $C \subset S^{d-1}$ with maximum inner product $\le s$:
  $$|C| \le 1 + \sum_{k=1}^{D_2} a_k + \text{exact rational constant from } F_0(1,1,1) = U \in \mathbb{Q} \implies A(d, s) \le \lfloor U \rfloor!$$
- **Bonus Structural Unlock (Check if Valuable!):**
  - Can you sharpen specific Tammes / spherical-code bounds BEYOND standard 3-point SDP using **exact-rational geometric/local cuts** (e.g., forbidden-distance intervals on $\Delta_s$, exact contact-degree upper bounds $\deg(x) \le \kappa$ on the kissing/near-kissing cap $\{(u,v,t) : u, v \in [s_0, s]\}$, or **symmetry-reduced 4-point / 3-point-plus-cap constraints** that STILL verify 100% in exact $\mathbb{Q}$ arithmetic with zero floats)? If a geometric cut yields a strictly tighter bound, prove every single step of the reduction cleanly in `ASTRA41_SPHERICAL_CODES_REPORT.md` so an independent blinded auditor can re-derive and stress-test it on explicit point configurations!

## 3. Portfolio Strategy: Exact Controls (`N0`) + High-Value Frontier (`N1` / `N2`)
Use fast floating-point SDP solvers (e.g., `cvxpy`/`scipy`/`clarabel`/`scs`/`mosek` if installed in `$HOME/.venvs/aletheia-gpu/` or your own clean interior-point / ADMM / Frank-Wolfe / primal-dual solver) ONLY in the **offline generator** (`generate_spherical_codes.py`), then **EXACTLY RATIONALIZE** the dual variables and SOS Gram matrices into pure-rational certificates (absorbing any rounding residual into the identity/constant SOS slack so the exact polynomial identity holds with ZERO error in $\mathbb{Q}$ and every Gram matrix has exact rational $LDL^T$ with strictly nonnegative pivots)!

Target a cohesive, deeply verified portfolio of **12–18 exact-rational certificates**:
1. **Exact Sharpness Controls (`N0`, MANDATORY):**
   - **$S^2$ Icosahedron ($N = 12$):** $s = 1/\sqrt{5}$ (rational upper bound $s_0 = p/q > 1/\sqrt{5}$ or exact quadratic-field/rational tightening certifying $A(3, 1/\sqrt{5}) = 12$, i.e., $A(3, s) < 13$ for rational $s$ arbitrarily close above $1/\sqrt{5}$, proving $N=12$ optimal!).
   - **$S^3$ Kissing Number ($\tau(4) = 24$):** $s = 1/2$, exact-rational 3-point Bachoc–Vallentin certificate proving $A(4, 1/2) < 25 \implies \tau(4) = 24$ (exact Musin / Bachoc–Vallentin theorem, zero floats!).
   - **$S^7$ Kissing Number ($\tau(8) = 240$):** $s = 1/2$, exact-rational Delsarte LP / SOS certificate proving $A(8, 1/2) = 240$.
2. **Primary Frontier Targets (Aim for Genuine `N2` World-Record Improvements AND First-Ever Zero-Float `N1` Rational Proofs!):**
   - **Track A — Open Tammes Problem Upper Bounds on $S^2$ ($N \in \{15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32\}$):**
     - First do an exhaustive, honest literature check (Bachoc–Vallentin 2009 Table 1, Musin–Tarasov 2012/2015 for $N=13, 14$, Cohn–Jiao–Kumar–Torino 2011, Machado–Oliveira 2018, Barg–Musin, Cohn's live spherical-code tables, and 2020–2026 arXiv preprints!).
     - Push high-degree $S_3$-symmetry-reduced 3-point Bachoc–Vallentin + Putinar SOS (degrees $D = 12, 14, 16, \dots$ as high as exact-rationalization runs cleanly!) — plus any valid exact geometric cuts — to test whether you can strictly tighten the best known rigorous upper bound $s_N$ (or equivalently $\theta_N$) for open Tammes cases $N \ge 15$!
     - Also pair every Tammes upper bound with an explicit verified **rational/exact spherical-code lower bound** (or cited best known construction) to report the exact remaining optimality gap!
   - **Track B — Benchmark Spherical Codes $A(d, \cos\theta)$ in $d = 3, 4, 5, 6, 7$:**
     - Test classic benchmark angles from Bachoc–Vallentin (2008, 2009), Mittelmann–Vallentin (2010), Machado–Oliveira (2018), and Cohn's kissing-number / spherical-code tables (e.g., $\tau(5) \le 44$, $\tau(6) \le 78$, $\tau(7) \le 134$, plus key non-kissing angles in $d = 3, 4, 5$ such as $\theta = 40^\circ, 45^\circ, 50^\circ, 55^\circ, 65^\circ, 70^\circ, 75^\circ$ or rational $\cos\theta \in \{1/3, 1/4, 2/5, 3/5, 2/3, 3/4, 4/5\}$ where integer floor reductions `U_new <= U_prior - 1` or first zero-float rational certificates of floating-point bounds are achievable!).
   - **Track C — Honest Prior-Art Audit (`PRIOR_ART_SPHERICAL_CODES.md`):**
     - Check actual primary papers/tables (NEVER rely on memory!). Record exact references, dates, exact table entries, and exact scope (3-point vs 4-point, floating-point SDP vs rigorous interval-arithmetic vs exact-rational, general spherical codes vs antipodal/projective).
     - **Law 4 Honesty (STRICT):**
       - Tag **`N2`** ONLY if our exact-rational certificate strictly beats EVERY located public upper bound (floating-point OR rigorous) for that exact $(d, s)$ or Tammes $N$!
       - Tag **`N1`** ONLY if our exact-rational zero-float certificate matches or sharpens a previously floating-point-only SDP bound (first exact-rational / zero-float machine-verified proof of a nontrivial bound, explicitly stating the floating-point prior value!).
       - Tag **`N0`** on controls and matched/weaker rigorous bounds!

## 4. Mandatory Verification, AST Purity, & Reproducibility Standards
1. **Zero-Float Pure-Stdlib Verifier (`verify_spherical_codes.py`):**
   - Imports ONLY Python stdlib (`fractions`, `json`, `hashlib`, `math`, `pathlib`, `sys`, `os` — NO `numpy`, `scipy`, `cvxpy`, `sympy`, `float`!).
   - **AST Purity Gate (CHECK EXPLICITLY!):** ZERO float literals, ZERO `/` true-division operators (use `Fraction(a, b)` and `//` ONLY!), ZERO bare `assert`s!
   - Independently builds exact Gegenbauer polynomials $P_k^{(d)}(t)$ and Bachoc–Vallentin harmonic matrices $S_k^{(d)}(u, v, t)$ over $\mathbb{Q}$, verifies EVERY univariate and trivariate polynomial SOS identity **EXACTLY term-by-term in $\mathbb{Q}[t]$ and $\mathbb{Q}[u,v,t]$**, checks EVERY harmonic matrix $F_k \succeq 0$ and EVERY SOS Gram matrix $Q_\alpha \succeq 0$ by **exact-rational $LDL^T$**, checks all domain sign/nonnegativity conditions, and confirms the certified rational upper bound $U$ and integer floor $\lfloor U \rfloor$!
   - Include clean JSON-intake hardening (`UnicodeDecodeError`, `JSONDecodeError`, `RecursionError`, `ValueError`, duplicate keys, non-canonical rationals, booleans/floats -> clean controlled `Invalid` rejection!).
2. **Adversarial Mutation Suite (`mutate_spherical_codes.py`):**
   - At least `30` distinct negative mutation families (perturbed polynomial coefficient, sign flip on $a_k$, non-PSD $F_k$, non-PSD SOS Gram block, tampered domain parameter $s$, altered integer floor $U$, invalid rational string, duplicate JSON key, malformed UTF-8/nesting, swapped dimension $d$, tampered `SHA256SUMS`), requiring **100% kill rate (`0` survivors)**!
3. **Explicit Point-Configuration Sanity Check (`check_known_codes.py`):**
   - Independently evaluate the certified polynomials $f_2(t)$ and $f_3(u, v, t)$ on explicit known spherical codes (icosahedron $12$, 24-cell $24$, $E_8$ $240$, optimal/near-optimal Tammes configurations, random feasible triples in $\Delta_s$) to verify every single inequality holds with zero violations (and hits exact tightness $= 0$ on sharp controls!).
4. **3x R4 Parity & Sealing (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`):**
   - Run `-I -B`, `-I -O -B`, `-I -B -W error` on `verify_spherical_codes.py`, `mutate_spherical_codes.py`, and `check_known_codes.py`: exit `0`, `0` stderr bytes, byte-identical stdout, logged in `parity.txt` and `verification.txt` / `mutation_audit.txt`!
   - Seal `SHA256SUMS` (`LC_ALL=C` sorted, relative paths, excluding `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` (`100% OK`) AFTER all transcripts are written!
5. **Final Report (`ASTRA41_SPHERICAL_CODES_REPORT.md`):**
   - Complete, self-contained mathematical proof of the exact-rational Bachoc–Vallentin + Putinar SOS verification theorem (and any geometric cuts), full portfolio summary table (`d`, `s` or `N`, exact rational bound `U`, integer bound, prior rigorous & floating-point bounds, `N0`/`N1`/`N2` tag, polynomial degrees, PSD block counts), explicit point-configuration checks, AST audit, `3x R4` digests, and mutation kill count.
