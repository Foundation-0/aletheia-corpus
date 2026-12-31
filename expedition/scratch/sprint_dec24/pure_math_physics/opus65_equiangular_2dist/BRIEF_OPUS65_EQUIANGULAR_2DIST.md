# Frontier Pure-Math Strike: Real Equiangular Lines & Spherical Two-Distance Sets via Exact Seidel Spectral Obstructions and Zero-Float SDP/Interlacing Certificates

## Mission
Target a high-impact open frontier in discrete geometry and algebraic graph theory: **sharp upper bounds, exact forbidden-substructure classifications, and new exact-rational certificates for real equiangular lines $N_\alpha(\mathbb{R}^d)$ (specifically $\alpha = 1/5$ in dimensions $d = 17, 18, 19, 20$ and $\alpha = 1/7$ in dimensions $d = 21..43$) AND spherical two-distance sets in $\mathbb{R}^d$ ($d = 7..23$)**!

## Strict Mathematical Honesty & Prior-Art Anchoring (Law 4)
Do NOT claim novelty where prior art already closed a bound! Benchmark honestly against known results:
- **Real equiangular lines at $\alpha = 1/5$:**
  - Known exact values: $N_{1/5}(\mathbb{R}^{14}) = 28$ (Greaves–Syatriadi–Yatsyna 2021), $N_{1/5}(\mathbb{R}^{15}) = 36$, $N_{1/5}(\mathbb{R}^{16}) = 40$ (GSY 2021), $N_{1/5}(\mathbb{R}^{17}) = 48$ (GSY 2023; note GSY 2023 also established $N_{1/5}(\mathbb{R}^{18}) \le 60$ or $59$? Verify exact known bounds honestly and cite Greaves–Syatriadi–Yatsyna 2021/2023, Azarija–Marc, Cao–Koolen–Lin–Yu, Jiang–Polyanskii 2020, Jiang–Tidor–Yao–Zhang–Zhao 2021!).
  - Open gap regimes to attack with exact arithmetic:
    1. **$\alpha = 1/5$ in $d \in \{18, 19, 20\}$** (e.g., tightening upper bounds via exact Seidel characteristic-polynomial compatibility, Type-2 / $\lambda$-minimal forbidden induced subgraphs, Cauchy interlacing, pillar-decomposition / orthogonal-projection constraints, and exact-rational 3-point/block-diagonalized SDP).
    2. **$\alpha = 1/7$ in $d \in \{21..43\}$** (specifically the regime around $d = 22..29$ and the $2d-2$ / $3(d-1)/2$ transitions — classify ALL minimal forbidden switching classes & exact spectral-radius obstructions with $\lambda_1(G) \le 3$ and $7$-compatible integer characteristic polynomials!).
    3. **Spherical two-distance sets in $\mathbb{R}^d$ ($d = 7..23$):** Exact harmonic / Seidel / Gram-matrix obstructions and tight upper bounds beyond the Barg–Yu / Glazyrin–Yu / Musin–Nozaki baselines (e.g., ruling out borderline cardinalities for $s(d)$ at $d = 8, 9, 10, 11, 12, \dots$ or proving exact structural rigidity / uniqueness of extremal configurations!).

## Methodology & Exact-Arithmetic Discipline (Laws 2, 3, 5 & SOP-27)
1. **Start with a fast structural reconnaissance** (exact integer / `Fraction` / `SymPy` Python scripts, zero floats in any proof or oracle!) to identify WHERE a genuine, rock-solid, self-contained theorem or new/tightened exact bound (`N1`/`N2`) can be proved unconditionally — NOT numerical speculation!
2. **Apply SOP-27 Recursive "Why?" Peeling** to the obstruction mechanism: isolate the exact algebraic / spectral / lattice reason why a borderline cardinality $(d, n, \alpha)$ fails (e.g., discriminant/squarefree parity of $\det(kI + S)$, integer-eigenvalue multiplicity forcing a forbidden induced subgraph or contradicting the trace/sum-of-squares/third-moment identities $\operatorname{tr}(S^2) = n(n-1)$, $\operatorname{tr}(S^3) \equiv 0 \pmod 6$ with parity $\operatorname{tr}(S^3) \equiv ?$, exact pillar-graph degree/eigenvalue constraints, or an exact rational sum-of-squares / LDL^T PSD certificate!).
3. **Every single theorem, obstruction, classification, and bound MUST be backed by:**
   - Complete human-readable mathematical proof in `MANUSCRIPT.md` (and `OPUS65_EQUIANGULAR_2DIST_REPORT.md`), stating every hypothesis, quantifier, prior-art citation, and novelty tag (`N0` baseline reproduction / `N1` new exact proof or structural classification / `N2_provisional` tightened bound awaiting full-text literature sweep) honestly.
   - **Zero-float exact verifier** (`verify_equiangular.py`) using ONLY `int`, `fractions.Fraction`, exact modular/polynomial arithmetic, or exact `SymPy` rationals — ZERO float literals, ZERO true division `/`, ZERO bare `assert`s, and a **strict fail-closed fixed `EXPECTED_CHECKS` manifest** (so dropping, duplicating, or collapsing any check or case coverage MUST fail closed!).
   - **Genuine adversarial mutation suite** (`mutate_equiangular.py`, `>= 60` structural + completeness-guard mutants, 100% killed by their assigned named check, 0 survivors, 0 misattributions).
   - **3-mode `R4` parity runner** (`run_r4.py` verifying `-I -B`, `-I -O -B`, `-I -B -W error` produce byte-identical stdout & JSON with 0 stderr bytes, plus `--check` verifying exact final source SHA-256 digests).
   - **`SHA256SUMS.txt`** covering all deliverable files (`sha256sum -c SHA256SUMS.txt` RC=0).

## Strict Hygiene Rules
- Pure mathematics, CPU-only, exact arithmetic, zero `__pycache__` (`PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`).
- Do NOT claim a bound as `N2` if it already appears in published papers; explicitly separate `N0` (exact zero-float re-certifications of known benchmarks like $N_{1/5}(\mathbb{R}^{14})=28, N_{1/5}(\mathbb{R}^{16})=40, N_{1/5}(\mathbb{R}^{17})=48$) from genuinely new structural theorems (`N1`) or tightened bounds (`N2_provisional`).
- Keep `MANUSCRIPT.md` clean and free of internal tags/paths so it can be audited read-only immediately.
