Exact-$\mathbb{Z}/\mathbb{Q}$ Pure-Math Discovery Probe (`SOP-28` Orthogonal, `U-3` Threshold-Break): **`P672` (`arXiv:2612.20038` Kusner's $\ell_1$ Equidistant Conjecture Disproof) — Exact Walsh-Character Sign-Pair Cut-Cone Algebra & Threshold-Lowering Optimization**!

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p672_kusner_l1_cutcone/`.

CRITICAL PACING RULE: Do NOT do lengthy algebra in prose! On your FIRST tool turn, create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p672_kusner_l1_cutcone/verify_p672_kusner_l1.py` and iterate directly via exact Python (`int`, `fractions.Fraction`, `math` ONLY — ZERO floats, ZERO bare `assert`s). Keep every file/context read `<=60` lines so the entire run, `3× -I`, `FINDINGS.md`, `audit-check`, and receipt finish well inside 500s!

MATHEMATICAL OBJECTIVES (EXACT $\mathbb{Z}/\mathbb{Q}$ ONLY):
1. **Exact Sign-Pair Cut-Cone Operator (`Stage A -> B`):**
   - Over $\mathbb{F}_2^t$, let $\chi_a(x) = (-1)^{\langle a, x \rangle} \in \{-1, +1\}$. Given 4 characters $a, b, c, d \in \mathbb{F}_2^t$, define the Chalmers–Ziegler sign-pair functions
     $$g_\pm(x) := \frac{1}{2}\big(\chi_a(x) - \chi_b(x) \pm (\chi_c(x) + \chi_d(x))\big) \in \{-2, -1, 0, +1, +2\}.$$
   - **Compute the EXACT Walsh–Fourier expansion of the $\ell_1$-distance kernel**
     $$K_{a,b;c,d}(x \oplus y) := |g_+(x) - g_+(y)| + |g_-(x) - g_-(y)|$$
     over all 16 truth-table assignments of $(\chi_a(x)\chi_a(y), \chi_b(x)\chi_b(y), \chi_c(x)\chi_c(y), \chi_d(x)\chi_d(y)) \in \{-1, +1\}^4$ (and also check whether $g_\pm$ depends on the pair $(x,y)$ only through $x \oplus y$ OR ALSO on the individual signs $\chi_a(x), \dots$ — **CHECK THIS EXACTLY!!** Notice $g_+(x) - g_+(y) = \frac{1}{2}[\chi_a(x)(1-\chi_a(z)) - \chi_b(x)(1-\chi_b(z)) + \chi_c(x)(1-\chi_c(z)) + \chi_d(x)(1-\chi_d(z))]$ where $z = x \oplus y$! Verify whether $|g_+(x)-g_+(y)| + |g_-(x)-g_-(y)|$ is translation-invariant on $\mathbb{F}_2^t$, or ONLY after averaging/summing over the orbit of a subgroup $T$, or on the restricted domain where $g_\pm \in \{-1, 0, +1\}$!).
   - **Exact Cayley/Cut-Cone Characterization:** Check EVERY subset of characters / nested cut indicators $f(x) = \sum w_i \mathbf{1}_{S_i}(x)$ and verify in exact `int`/`Fraction`:
     - Which functions $g: \mathbb{F}_2^t \to \mathbb{R}$ produce a **translation-invariant** $\ell_1$ metric $d(x, y) = \sum_{j=1}^d |g_j(x) - g_j(y)| = \phi(x \oplus y)$?
     - Prove/verify the **exact sign-pair dimension-halving identity** when $\chi_a \chi_b \chi_c \chi_d = 1$ (affine 4-tuple $a \oplus b \oplus c \oplus d = 0$!) vs when $a, b, c, d$ are linearly independent!
     - **CHECK THAT AFFINE 4-TUPLE MAGIC (`a + b + c + d = 0` in $\mathbb{F}_2^t$):** When $\chi_d = \chi_a \chi_b \chi_c$, check EVERY assignment of $(\chi_a, \chi_b, \chi_c) \in \{\pm 1\}^3$ — does $g_\pm(x) \in \{-1, +1\}$ or $\{-2, 0, +2\}$? Compute the exact Walsh spectrum of $|g_+(x)-g_+(y)| + |g_-(x)-g_-(y)|$!

2. **Exact Small-Dimension Extremal $\ell_1$ Equilateral Sets & `U-3` Threshold-Break Analysis:**
   - Verify exact equilateral sets in $\ell_1^d$ for small $d$ (e.g., $d=1: 2$, $d=2: 4$ [cross-polytope $\pm e_i$], $d=3: 6$, $d=4: 8$, $d=5: 10$, $d=6: 12$, etc., AND test Guy's / Petty's / Alon–Pudlák's / Swanepoel's exact binary Hadamard / Walsh constructions for $d = 2^k - 1$ and $d = 4m - 1$ where the simplex + cross-polytope achieves $2d$ or $d+1$!).
   - **Exact Symbolic Recursion for Superlinear Ratio $N(d)/d > 2$ (`U-3` Crossover Analysis):**
     - Implement the **exact $\mathbb{Q}$ Walsh-spectrum LP** over cut-cone coordinates (for $t = 3, 4, 5$, i.e., $N = 8, 16, 32$ points on $\mathbb{F}_2^t$, or over orbit-symmetrized cut functions!): minimize the number of $\ell_1$-coordinates $d$ (or minimize $\sum w_j$ of normalized cut indicators of $\ell_1$-diameter $\le 1$) needed to realize the **exact uniform equilateral metric** $D(x, y) = 1$ for all $x \neq y$!
     - For a **weighted cut-cone embedding** $D(x,y) = \sum_S w_S |\mathbf{1}_S(x) - \mathbf{1}_S(y)|$, note that by the exact trace/variance bound on $\ell_1$-metrics, the **sum of weights** $\sum w_S$ is bounded, while **dimension $d$** counts the number of nonzero coordinates (NOT $\sum w_S$!).
     - Test explicitly in exact $\mathbb{Q}$: what is the **minimum $d$** achievable on $N = 2^t$ vertices using (i) pure linear characters $\chi_a$ ($d = 2^t - 1$, ratio $N/d = \frac{2^t}{2^t-1} \approx 1$), (ii) Chalmers–Ziegler sign-paired coordinates $g_\pm$, AND (iii) **generalized $k$-character or $\mathbb{F}_2$-symmetric bent/quadratic cut coordinates** $f(x) \in \{-1, 0, +1\}$ (`t = 3, 4, 5`)!
     - Derive the **exact closed-form dimension-vs-size recurrence** of the sign-pair construction (and test whether higher-order Walsh sign-pairing — e.g. $2^m$-character Sylvester/Hadamard blocks or optimal $t$-level nesting — strictly lowers the $N > 2d$ crossover threshold below $d = 2^{183} - 1$, OR proves an exact obstruction for small $t$!). Be 100% honest (`Law 4`): report exact algebraic bounds and any obstructions/falsifications directly!

3. **5-Lens Neighbor Excavation (`U-1..U-5`):**
   - Compare **$\ell_1$ vs $\ell_2$ vs $\ell_\infty$ equilateral bounds** ($e(\ell_2^d) = d+1$, $e(\ell_\infty^d) = 2^d$, $e(\ell_1^d)$ breaking $2d$ via sign-pair Walsh cancellation) and classify `Law 5` cross-track link to `P663` (`OddHulls` $L^1$ CND kernel) and `Foundation-0/gfq-codes` (Walsh–Hadamard spectral duality) strictly into `EXACT_ISOMORPHISM`, `STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION`, or `REJECTED_VOCAB_SMUGGLING`.

4. **Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p672_kusner_l1_cutcone/`:**
   - `verify_p672_kusner_l1.py` (exact `int`/`Fraction`, 0 floats, 0 bare `assert`s), emitting `P672_KUSNER_L1_CERT.json` with `all_checks_passed: true`.
   - Run `3× -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming bit-identical SHA-256 and `all_checks_passed: true`.
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on `verify_p672_kusner_l1.py`, `P672_KUSNER_L1_CERT.json`, and `FINDINGS.md` (ALL MUST PASS).
   - Write compact `FINDINGS.md` (`<=30` lines) + concise `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p672_kusner_l1_receipt.txt`.
