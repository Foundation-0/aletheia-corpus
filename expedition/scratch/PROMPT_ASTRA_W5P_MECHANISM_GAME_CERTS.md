You are an autonomous frontier-mathematics & algorithmic-economics research engineer building a brand-new standalone public repository for `Foundation-0`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5p-mechanism-game-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Foundation-0/mechanism-game-certs`
- **License:** MIT (`LICENSE` file with copyright `Foundation-0 Contributors`, 2026)

### Mission — Exact Game Theory, Minimax LP Duality, Nash Equilibria, Cooperative Core / Bondareva–Shapley Obstructions, VCG Truthfulness & Arrow Impossibility Certifier
Build an exact, zero-float, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` verifier) certificate engine covering exact algebraic and combinatorial proofs across non-cooperative games, cooperative games, mechanism design, and social choice:

1. **Exact Zero-Sum von Neumann Minimax LP Duality Certificates:**
   - Given an exact rational payoff matrix $A \in \mathbb{Q}^{m \times n}$, primal mixed strategy $x \in \Delta_{m-1} \cap \mathbb{Q}^m$, dual mixed strategy $y \in \Delta_{n-1} \cap \mathbb{Q}^n$, and exact game value $v \in \mathbb{Q}$:
     - Certify $x \ge 0, \sum x_i = 1$, $y \ge 0, \sum y_j = 1$, $(A^\top x)_j \ge v$ for all $j$, AND $(A y)_i \le v$ for all $i$ — giving an $O(mn)$ exact rational proof of global minimax optimality $x^\top A y = v$!
     - Include rich classical & subtle benchmarks: Rock–Paper–Scissors (`3×3`, $v=0$), asymmetric RPS (`v ≠ 0`), Matching Pennies, **Colonel Blotto** (`5`-soldier / `3`-battlefield exact equilibrium!), **Hide-and-Seek / Inspection Game**, and a **`6×6` skewed matrix** with non-uniform rational probabilities and binding complementary slackness, PLUS sharp negative controls (deviating pure action gains $10^{-7}$ over $v$, or sum $\ne 1$).

2. **Exact Bimatrix Nash Equilibrium & Correlated Equilibrium Certificates (Including Degenerate & Multi-Equilibrium Games):**
   - Given exact payoff matrices $(A, B) \in \mathbb{Q}^{m \times n}$ and mixed strategies $(x, y)$:
     - Certify **exact Nash best-response inequalities** $(A y)_i \le x^\top A y$ for all $i$ (with exact equality on $\operatorname{supp}(x)$) and $(B^\top x)_j \le x^\top B y$ for all $j$ (with exact equality on $\operatorname{supp}(y)$).
     - Certify ALL equilibria of Battle of the Sexes (`3` equilibria), Hawk–Dove (`3`), Prisoner's Dilemma (strict dominance certificate showing cooperation is strictly dominated!), **Shapley's `3×3` non-convergent fictitious-play game** (exact unique mixed Nash equilibrium `(1/3, 1/3, 1/3)`), AND a **bimatrix game with irrational vs exact rational correlated equilibrium** — specifically certify an exact **Aumann Correlated Equilibrium** $\pi \in \Delta_{mn-1}$ on Chicken (`(1/3, 1/3, 1/3, 0)` achieving higher exact social welfare than ANY Nash equilibrium of the game!) via exact rational obedience inequalities $\sum_j \pi_{ij} (A_{ij} - A_{i' j}) \ge 0$!
     - Certify exact **support-enumeration infeasibility witness**: prove via exact Farkas dual multipliers that a claimed support pair $(S_1, S_2)$ admits NO Nash equilibrium!

3. **Exact Cooperative TU-Game Core, Shapley Value & Bondareva–Shapley Empty-Core Obstructions:**
   - For $N$-player transferable-utility (TU) games $v : 2^N \to \mathbb{Q}$ ($n \in \{3, 4, 5\}$):
     - Certify **exact Shapley value** $\phi_i(v) \in \mathbb{Q}$ verifying efficiency ($\sum \phi_i = v(N)$), symmetry, dummy-player, and exact coalition marginal sum identity (`n! * \phi_i = \sum_\pi (v(S_\pi \cup \{i\}) - v(S_\pi))`).
     - **Non-Empty Core Witnesses:** explicit exact allocation $x \in \mathbb{Q}^n$ with $\sum_{i \in N} x_i = v(N)$ and $\sum_{i \in S} x_i \ge v(S)$ for ALL $2^n - 2$ proper coalitions (e.g., exact convex / supermodular **airport cost-sharing game** and **glove game** where Shapley value lies strictly inside the core vs **asymmetric glove game** where Shapley value lies OUTSIDE the non-empty core!).
     - **Sharp Empty-Core Bondareva–Shapley Certificates:** explicit exact **balanced collection** weights $\lambda_S \in \mathbb{Q}_{>0}$ satisfying $\sum_{S \ni i} \lambda_S = 1$ for every player $i \in N$ AND $\sum_S \lambda_S v(S) > v(N)$ — proving in $O(2^n)$ exact rational arithmetic that the **Core is EMPTY** for `3`-player majority voting (`v(S)=1` if `|S|>=2`, `λ_{12}=λ_{13}=λ_{23}=1/2`, sum `3/2 > 1`), `4`-player apex/veto-free games, and `5`-player weighted voting games!

4. **Exact VCG Auction Dominant-Strategy Incentive Compatibility (DSIC) & Myerson Revenue-Equivalence Witness:**
   - **Exact Vickrey–Clarke–Groves (VCG) Combinatorial Auction** (`4` bidders, `3` items, exact rational valuations):
     - Certify the exact **social-welfare-maximizing allocation** $x^*$ against ALL feasible allocations (exhaustive exact integer check!), exact Clarke pivot payments $p_i = W_{-i}^* - \sum_{j \ne i} v_j(x^*)$, **Individual Rationality** ($v_i(x^*) - p_i \ge 0$), **No-Positive-Transfers** ($p_i \ge 0$), AND **exact DSIC verification** certifying that across an adversarial grid of misreports $b_i' \ne v_i$, truthful bidding $b_i = v_i$ achieves weakly higher utility than EVERY misreport — contrasting directly with a **first-price / pay-your-bid auction** where an explicit underbid witness strictly beats truth-telling!
   - Certify the exact **Gale–Shapley Deferred Acceptance Stable Matching** (`6×6` and `8×8` markets): certify ZERO blocking pairs across all `n^2` pairs AND certify **men-optimality / manipulability** (explicit misreport by a woman strictly improves her stable partner — exact Roth impossibility witness proving no stable mechanism is strategy-proof for both sides!).

5. **Exact Combinatorial Arrow's Impossibility Theorem Witness (`3` Alternatives, `2` & `3` Voters):**
   - For $m = 3$ alternatives (`6` strict rankings), certify the exact **Condorcet cycle** (`A > B > C`, `B > C > A`, `C > A > B`) proving pairwise majority is cyclic!
   - Certify an **exact finite-profile Arrow Impossibility proof** for `n = 2` voters & `m = 3` alternatives (`36` preference profiles): verify explicitly via an exact finite case-table / algebraic deduction certificate that EVERY voting rule satisfying Unanimity and Independence of Irrelevant Alternatives (IIA) on the `36` profiles MUST be a dictatorship (`v_1` or `v_2`), AND certify an explicit **non-dictatorial rule violating IIA** at a concrete pair of profiles!

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in the repository.**
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic (explicit overflow guards!), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11, achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Benchmarking:** measure median wall-clock speedup of standalone C11 `-O3` vs Python on the full verification corpus (3 runs after warmup) and verify peak RSS `< 250 MiB` (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` mathematics/economics, `N1` engineering candidate for independent cross-language exact certification).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5p-mechanism-game-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5P_MECHANISM_GAME_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact record/test counts, verified mathematical highlights, 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, C11 speedup, peak RSS, and Law-4 novelty tag.
