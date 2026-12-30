ALETHEIA-SCOPE: pure-lean

# Research Brief: Open Conjecture Exact-Proof & Exact-Certificate Strike (`solved-conjectures` Convergence Wave)

## 0. Scope & Mandate
Pure mathematics — CPU only (`CUDA_VISIBLE_DEVICES=""`). Target genuinely open, verifiable mathematical problems from the active `1337isnot1337/solved-conjectures` research frontier where exact-rational arithmetic, holonomic recurrences / certified intervals, Flag Algebras / exact SDP, or finite exact witnesses can deliver an unconditional, zero-float, independently machine-checkable theorem, bound improvement, or counterexample.

## 1. Environment & Verification Hygiene
- Working directory: current directory (`opus51_solved_conjectures_strike/`).
- Read-only inspection of GitHub issues (`gh issue view`) is permitted to fetch exact problem statements and literature references. **DO NOT** post any GitHub comment, issue, or PR during this research run (verification & blinded audit must happen first!).
- **Untrusted search/numerical helper (optional):** `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""` (has `sympy`, `scipy`, `numpy`, `cvxpy`, `clarabel`, `scs`).
- **Trusted verifier & mutation suite:** System `/usr/bin/python3` stdlib ONLY (`int`, `fractions.Fraction`, `json`, `hashlib`, `ast`, `sys`, `os`, `pathlib`, `re`).
  - **ZERO** Python `float` literals or `float()` calls, **ZERO** `/` division operator (use `Fraction(a, b)` or `//`), **ZERO** bare `assert` statements, self-auditing AST check!
  - Strict canonical JSON & rational parsing.
  - Mutation suite killing `100%` of adversarial mutations (`0` survivors, `0` crashes) + zero-shared-code `independent_recheck.py`.
  - `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`, `rc=0`, `0` stderr, byte-identical stdout) recorded in `R4.json` and sealed in `SHA256SUMS`.
  - Remove all `.npy`/`.npz`/`__pycache__` before sealing; keep total certificate directory `< 4 MiB`.

## 2. Target Open Problems (Inspect Exact Issue Statements First!)

Fetch the full issue text via `gh issue view` for all four candidates FIRST, check exact prior art and definitions (`PRIOR_ART_CONJECTURES.md`), and focus deep proving firepower on the highest-payoff target(s) where you can produce **rigorous, zero-float, genuinely novel (`N1`/`N2`) or sharp exact results**:

### Primary Target 1 — `1337isnot1337/solved-conjectures#3904` (Hagihara `arXiv:2611.10920`, Example 3.7 / Conjecture 3.3)
$$f(n, t) \;=\; \sum_{k=0}^{\lfloor n/2 \rfloor} t^k \binom{2n-k}{n+k} \binom{n}{k}, \qquad -1 < t < 0.$$
- Known baseline in `#3904`: Hagihara proves $f(n, t) > 0$ for all $n$ at $t = \alpha \approx -0.150645$ (and expects non-positivity for $t < \alpha$, resting on open Conjecture 3.3). Issue `#3904` certifies non-positivity unconditionally only on $(-1, \beta]$ with $\beta = -200065405507 / 2^{40} \approx -0.181958$ (611 intervals), leaving the entire open gap $(\beta, \alpha) \approx (-0.181958, -0.150645)$!
- **Your mission on Target 1:**
  1. Derive the **exact algebraic definition of $\alpha$** and the **exact holonomic linear recurrence** (Zeilberger / P-recursive operator) satisfied by $f(n, t)$ in $n$ (verify the recurrence algebraically AND on exact symbolic polynomials in $\mathbb{Z}[t]$!).
  2. Analyze the characteristic equation / Poincaré-Perron / saddle-point discriminant of the recurrence! Determine **WHY** $f(n, t)$ oscillates and changes sign below $\alpha$:
     - Does the dominant characteristic root pair become complex conjugate precisely for $t < \alpha$ (or for a strictly defined algebraic threshold $\alpha^*$)?
     - Can you prove **unconditionally** (e.g., via Pringsheim's theorem on the generating function $F(z, t) = \sum_{n \ge 0} f(n, t) z^n$!!)?
     - **STOP AND CHECK PRINGSHEIM'S THEOREM!!** Look at the generating function $F(z, t) = \sum_{n \ge 0} f(n, t) z^n$:
       - If $f(n, t) \ge 0$ for all $n \ge 0$, then by **Pringsheim's Theorem** (classical complex analysis!), the radius of convergence $R(t)$ MUST be a singularity of $F(z, t)$ on the positive real axis $z = +R(t)$!
       - Conversely, if the algebraic/rational-radical generating function $F(z, t)$ has a strictly smaller-modulus complex-conjugate singularity $|z_\pm(t)| < z_{\text{real}}(t)$ (or NO real positive singularity at radius $R(t)$, or complex singularities on the circle of convergence with strictly smaller modulus than any positive real singularity!), then **Pringsheim's Theorem IMMEDIATELY PROVES $f(n, t)$ CANNOT BE NONNEGATIVE FOR ALL $n$ — FOR EVERY SINGLE REAL $t$ IN THE ENTIRE OPEN INTERVAL $(-1, \alpha)$ SIMULTANEOUSLY!!**
       - **WAIT A SECOND!! TEST THAT HYPOTHESIS IMMEDIATELY!** Compute the exact algebraic equation for $F(z, t) = \sum_{n\ge 0} f(n, t) z^n$! Compute its discriminant $\Delta_z(t)$ in exact $\mathbb{Z}[z, t]$! Check whether for EVERY $t \in (-1, \alpha)$ the closest branch point(s) of $F(z, t)$ to $z=0$ are non-real complex conjugate roots (or negative real), which would give a **100% ELEMENTARY, COMPLETELY UNCONDITIONAL PROOF CLOSING THE ENTIRE OPEN GAP $(-1, \alpha)$ — AND CHECK WHETHER IT EVEN RESOLVES HAGIHARA'S OPEN CONJECTURE 3.3 OR EXAMPLE 3.7 COMPLETELY!!**
       - ALSO check what happens AT $t = \alpha$ (exact algebraic equation for $\alpha$, exact minimal polynomial, exact sign-change behavior as $t \to \alpha^-$), AND compute certified exact-rational intervals + explicit exact integer negative witnesses $f(n, t) < 0$ pushing well inside $(-0.181958, \alpha)$ (e.g. down to $-0.16$, $-0.155$, $-0.151$, etc.)!
       - Be 100% rigorous about branch cuts / principal sheet of $F(z, t)$! A discriminant root of the algebraic curve $P(z, F, t) = 0$ is ONLY a singularity of the principal analytic branch $F(z, t)$ if it actually lies on the **principal sheet** (not a secondary sheet)! Verify sheet membership rigorously (e.g., via exact monodromy / certified numerical continuation + rigorous exact Cauchy-integral / certified rational interval / exact Rouché / power-series sign check + exact Sturm proof of singularity ordering)! If Pringsheim fails or hits a secondary-sheet obstruction, diagnose the obstruction honestly and still deliver the strongest certified exact-rational interval extension + exact algebraic theorem!

### Secondary Targets (Inspect ALL Three; Execute Any That Yield Clean Exact Theorems / Counterexamples Within Time Budget!)
2. **`1337isnot1337/solved-conjectures#3655` (Cappallo sharp digit-complexity bound, irrationality exponent 2):**
   - Inspect the exact issue statement (`gh issue view 3655 --repo 1337isnot1337/solved-conjectures`). Check whether exact algebraic / continued-fraction / Ostrowski / Mahler-measure analysis yields an exact proof, counterexample, or sharp exact certificate.
3. **`1337isnot1337/solved-conjectures#3644` (Fang-Huang Q7.1: vertex-transitive $H \iff$ max $H$-intersecting density $= 2^{-e(H)}$?):**
   - Inspect exact issue statement (`gh issue view 3644 --repo 1337isnot1337/solved-conjectures`). Test small non-vertex-transitive graphs $H$ (4-vertex, 5-vertex, 6-vertex — e.g., $P_3$, $P_4$, $K_{1,3}$, paw, diamond, bull, banner, etc.) via exact-rational / exact-integer constructions or Flag Algebras to test whether a concrete counterexample or exact characterization emerges!
4. **`1337isnot1337/solved-conjectures#3657` (Jung-Lew: which complete multipartite graphs are $d$-rigid?):**
   - Inspect exact issue statement (`gh issue view 3657 --repo 1337isnot1337/solved-conjectures`). Test small borderline complete multipartite graphs $K_{a_1, \dots, a_r}$ in exact $\mathbb{Q}$-arithmetic (generic rational-coordinate rigidity matrix rank via exact Bareiss / Gaussian elimination over $\mathbb{Q}$ — a single exact rational realization of full rank $\binom{d+1}{2}$ co-dimension is a **100% rigorous proof of generic $d$-rigidity** by lower semicontinuity of rank!!).

## 3. Honesty, Novelty & Deliverable Standards
- Write `PRIOR_ART_CONJECTURES.md` first (checking full issue texts and exact papers referenced; tag conservatively `N0` / `N1_provisional` / `N2_provisional`).
- Do NOT split effort thinly across 4 half-baked sketches! Inspect all 4 issues first (first ~5 min), then **go ALL-IN on Target 1 (`#3904` Hagihara Example 3.7 / Conjecture 3.3)** plus **1-2 secondary targets ONLY if they yield a clean, complete, machine-verified exact proof or counterexample**.
- Every claimed theorem, interval certificate, recurrence, algebraic discriminant, witness, or rigidity rank MUST be checked by:
  1. Standalone pure-stdlib zero-float self-auditing verifier (`verify_conjectures_exact.py`),
  2. Adversarial mutation suite (`mutate_conjectures_exact.py`, `100%` kill rate, `0` survivors, `0` crashes),
  3. Zero-shared-code independent verifier (`independent_recheck.py`),
  4. `3x R4` parity (`R4.json`) + `SHA256SUMS`.
- Write `OPUS51_SOLVED_CONJECTURES_REPORT.md` documenting every exact theorem, every certified algebraic/rational witness, exact proofs, honest caveats/scope boundaries, and novelty tags.
