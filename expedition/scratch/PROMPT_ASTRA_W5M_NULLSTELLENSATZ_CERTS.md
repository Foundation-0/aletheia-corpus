You are an autonomous frontier-mathematics & exact-verification research engineer building a brand-new standalone public repository for `Foundation-0`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5m-nullstellensatz-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Foundation-0/nullstellensatz-certs`
- **License:** MIT (`LICENSE` file with copyright `Foundation-0 Contributors`, 2026)

### Mission — Exact Hilbert Nullstellensatz Certificates, Gröbner / Buchberger S-Polynomial Soundness, Sylvester Resultants & Grassmannian Plücker Ideal Certifier
Build an exact, zero-float, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` sparse-multivariate polynomial verifier) certificate engine for exact algebraic-geometry infeasibility, ideal membership, and elimination theory:

1. **Exact Hilbert Nullstellensatz Algebraic Infeasibility Certificates ($\sum_i g_i f_i = 1$):**
   - Exact sparse multivariate polynomial arithmetic over $\mathbb{Q}[x_1,\dots,x_n]$ and $\mathbb{F}_p[x_1,\dots,x_n]$ (canonical sorted monomial representation, zero floats).
   - **Exact Combinatorial Graph Non-Colorability via Nullstellensatz** (De Loera–Lee–Malkin–Margulies algebraic encoding: $x_v^3 - 1 = 0$ for every vertex $v$ and $x_u^2 + x_u x_v + x_v^2 = 0$ for every edge $(u,v)$):
     - Certify explicit exact rational polynomial cofactors $g_i \in \mathbb{Q}[x_1,\dots,x_n]$ proving $\sum_i g_i f_i = 1$ identically (zero nonzero terms except constant `1`!) for:
       - **$K_4$** (non-3-colorable, degree-`1` / minimal Nullstellensatz degree proof!),
       - **5-Wheel $W_5$** (6 vertices, non-3-colorable — minimal degree Nullstellensatz certificate!),
       - **Moser Spindle** (7 vertices, unit-distance graph of chromatic number `4` — exact algebraic proof of non-3-colorability!),
       - **Odd cycles $C_3, C_5, C_7$ non-2-colorability** ($x_v^2 - 1 = 0, x_u + x_v = 0$) with explicit degree-1 exact Nullstellensatz certificates!
     - Contrast with **exact satisfiable / 3-colorable witnesses** ($C_6$, Petersen graph, $K_{3,3}$) over $\mathbb{Q}[\omega]/(\omega^2+\omega+1)$ (evaluating every ideal generator to `0`, thereby proving NO Nullstellensatz certificate $\sum g_i f_i = 1$ can exist!).
   - **Exact Nonlinear Polynomial System Infeasibility** over $\mathbb{C}$ (e.g., circle-line/parabola-hyperbola non-intersecting systems, twisted cubic vs hyperplane misses, plus exact **Strong Nullstellensatz radical membership** $h^m = \sum_i g_i f_i$ showing $h \in \sqrt{I}$ with minimal exponent $m = 2, 3$ while $h \notin I$!).

2. **Exact Reduced Gröbner Basis & Buchberger S-Polynomial Reduction Certificates:**
   - Given a monomial order (`lex` or `grevlex`) and a claimed reduced Gröbner basis $G = \{g_1, \dots, g_t\} \subset \mathbb{Q}[x_1,\dots,x_n]$ for an ideal $I = \langle F \rangle$:
     - Certify **all 4 properties** in $O(1)$ algebraic checks (no search needed at verification time!):
       1. Every $g_k$ is monic and reduced with respect to $G \setminus \{g_k\}$ (no term of $g_k$ divisible by $\operatorname{LT}(g_j)$ for $j \ne k$),
       2. **Two-way ideal equality:** explicit cofactor expressions $g_k = \sum_i a_{ki} f_i$ (proving $\langle G \rangle \subseteq \langle F \rangle$) AND $f_i = \sum_k b_{ik} g_k$ with $\operatorname{LM}(b_{ik} g_k) \preceq \operatorname{LM}(f_i)$ (proving $\langle F \rangle \subseteq \langle G \rangle$),
       3. **Buchberger Criterion:** for EVERY unordered pair $(g_i, g_j)$, certify the explicit exact cofactor representation $S(g_i, g_j) = \sum_k q_{ijk} g_k$ with $\operatorname{LM}(q_{ijk} g_k) \prec \operatorname{lcm}(\operatorname{LM}(g_i), \operatorname{LM}(g_j))$ (or exact coprime-leading-monomial Buchberger 1st criterion!), proving $G$ IS a valid reduced Gröbner basis!
     - Include rich classical benchmarks: **twisted cubic** $\langle y - x^2, z - x^3 \rangle$ (`lex` vs `grevlex`), **cyclic-3** $\langle x+y+z, xy+yz+zx, xyz-1 \rangle$, **Katsura-3**, and **Steiner/circle-ellipse elimination**!
     - Include sharp negative controls: drop 1 generator from $G$, flip one monomial order (`lex` vs `grevlex`), alter a single cofactor term, or omit a non-coprime S-pair — all caught identically!

3. **Exact Sylvester Resultant, Discriminant & Bézout Elimination Certificates:**
   - Exact **Sylvester matrix** $\operatorname{Syl}(f, g)$ and exact Bareiss determinant $\operatorname{Res}_x(f, g) \in \mathbb{Z}[y]$ + explicit **Bézout identity cofactors** $A(x) f(x) + B(x) g(x) = \operatorname{Res}(f, g)$:
     - Certify exact **univariate coprimality / common-root detection**, exact **cubic & quartic discriminants** ($\Delta_3 = -4 p^3 - 27 q^2$, $\Delta_4$ of $x^4 + p x^2 + q x + r$), and **exact 2D algebraic curve intersection elimination** (e.g., circle $x^2+y^2-25=0$ & hyperbola $xy-12=0$ yielding exact degree-4 eliminant $(x^2-9)(x^2-16)=0$, plus exact tangent multiplicity-2 witness where resultant has a double root!).
     - Certify **Bézout's Theorem multiplicity accounting** on projective plane curves (including a case with intersection points at infinity where affine intersection count $< d_1 d_2$ and exact projective homogenization restores $\sum m_P = d_1 d_2$!).

4. **Exact Grassmannian Plücker Ideal & Exterior-Algebra Decomposability Certificates:**
   - Certify the exact **Plücker quadric relations** defining the Grassmannian $\operatorname{Gr}(k, n) \hookrightarrow \mathbb{P}^{\binom{n}{k}-1}$:
     - $\operatorname{Gr}(2, 4)$: single Plücker quadric $p_{12} p_{34} - p_{13} p_{24} + p_{14} p_{23} = 0$ (Klein quadric!) — certify explicit maximal minors of rational $2\times 4$ matrices satisfy it identically, PLUS certify an explicit **indecomposable bivector** $\omega = e_1 \wedge e_2 + e_3 \wedge e_4$ violates it ($p_{12} p_{34} = 1 \ne 0$, proving $\omega$ is NOT a pure 2-blade!).
     - $\operatorname{Gr}(2, 5)$: all `5` Plücker quadrics + exact **syzygy identity** among the 5 quadrics!
     - $\operatorname{Gr}(3, 6)$: exact 3-term and 4-term Plücker quadrics verified on rational $3\times 6$ subspaces + explicit indecomposable 3-form witness (`e1^e2^e3 + e4^e5^e6`)!

5. **Exact `binary64` Catastrophic Cancellation Contrast (Wilkinson / Near-Tangent Resultant):**
   - Contrast naive `binary64` evaluation of a near-singular Sylvester resultant (where `binary64` erroneously reports nonzero or flips sign) against exact integer Bareiss resultant + Bézout cofactor identity (`0` error!).

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in verification logic** (only in the clearly isolated `binary64` cancellation contrast demo).
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic (explicit overflow guards!), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11, achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Benchmarking:** measure median wall-clock speedup of standalone C11 `-O3` vs Python on the full verification corpus (3 runs after warmup) and verify peak RSS `< 250 MiB` (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` mathematics, `N1` engineering candidate for independent cross-language exact certification).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5m-nullstellensatz-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5M_NULLSTELLENSATZ_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact record/test counts, verified mathematical highlights, 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, C11 speedup, peak RSS, and Law-4 novelty tag.
