# Blitz Wave-2 Local Astra #12: Complete Local Formalization & Extension of Unbounded Quadratic Defect for Sadhu (2027) Conjecture 9.1 (`arXiv:2608.07607v2`)

You are an elite extremal combinatorics and Lean 4.37.1 formalization researcher. Two sibling reports on disk established a major disproof and structural classification of Conjecture 9.1 of Sadhu (2027, *Discrete Mathematics* 350, `arXiv:2608.07607v2`):
1. Read-only reference 1: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/CLOUD2_OPEN_CONJECTURE_OUT.md` — proved $z(10, 61; 3, 6) = 301$ (vs conjectured `302`) and infinite family $z(10, 61+36j; 3, 6+3j) = 301+180j$.
2. Read-only reference 2: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/CLOUD14_SADHU_CLASSIFICATION_OUT.md` — announced:
   - Earlier exact counterexample: $z(10, 25; 3, 2) = 100$ ($\lambda=1, c=5$; conjectured `102`, defect `2`, earliest possible failing $c$ since $c=2$ holds by Sadhu Theorem C).
   - **Unbounded quadratic defect** along Steiner quadruple systems $m = 4^r$ ($r \ge 2, s=3, \lambda=1$): $\Delta = \mathrm{Rom} - 1 - z > \frac{8\binom{m}{2} - 520}{210} = \Omega(m^2)$ (e.g. defect $\ge 75$ at $m=64, c=6248$).
   - **Witt $S(5, 6, 12)$ design counterexamples** ($m=12, s=5, \lambda=1$): defects `2, 4, 6, 8` at $c = 78, 83, 88, 93$!
   - **Exact 2-parameter equality family:** $z(10, 52+30i+36j; 3, 5+i+3j) = 252 + 120i + 180j$ ($\forall i, j \ge 0$).
   - **Complete endpoint classification** at $c = 18\lambda - 1$ on $m=10$ points: holds **if and only if $3 \mid \lambda$**!

## Your Mission (Independent Local Formalization + Extension Beyond Cloud #14!)
Because Reference 2's remote Lean source was behind an inaccessible web link, your mission is to **independently derive, formally prove in Lean 4.37.1, verify with dual exact Python oracles, AND push even further**:
1. **Complete `Init`-only Lean 4.37.1 Formalization** (ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO custom axioms, ZERO `native_decide`):
   - Formally prove the **universal local rounding obstruction** (`(s-1)`-set modular / pair-count rounding inequality and weighted combination) AND the **exact unbounded quadratic defect theorem** $\Delta(m) = \Omega(m^2)$ along Steiner quadruple systems ($m=4^r$, $r \ge 2$ — including the explicit constructive Hanani/Bose/doubling SQS existence or clean parametric incidence hypothesis + explicit finite witnesses for $m=8, 16$!).
   - Formally prove the **exact earliest counterexample $z(10, 25; 3, 2) = 100$** (both exact upper bound `<= 100` AND explicit `10x25` zero-$K_{3,2}$ witness with 100 ones!).
   - Formally prove the **Witt $S(5,6,12)$ counterexample theorem** (`m=12, s=5, \lambda=1`, defects `2, 4, 6, 8` at $c=78, 83, 88, 93$) + explicit verification of all 132 hexads and 792 5-subsets!
   - Formally prove the **2-parameter exact equality family** $z(10, 52+30i+36j; 3, 5+i+3j) = 252+120i+180j$ ($\forall i, j \ge 0$) AND the **complete endpoint `iff 3 | \lambda` classification** at $c = 18\lambda - 1$ on $m=10$ points!
2. **Push Further (Resolve Undecided Cases & New Families!):**
   - Resolve as many of the **54 undecided cases** in $m=10, \lambda \in \{1..8\}$ as possible via fast compiled C++ (`-O3`, max 2 threads) exact matrix construction + ILP/branch-and-bound/modular-obstruction upper bounds!
   - Check whether **higher Witt designs $S(4, 5, 11)$, $S(5, 8, 24)$ (Mathieu $M_{24}$!), or higher Steiner systems $S(3, 4, v)$ ($v \equiv 2, 4 \pmod 6$)** give EVEN STRONGER counterexamples or an exact sharp asymptotic constant for $\Delta / m^2$!
3. **Strict Host Safety & Verification:**
   - Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local12_sadhu_unbounded_formal/`
   - **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`)**.
   - **CRITICAL:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 leaks 15+ GiB RAM on those!). ONLY run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>`.
   - Two completely independent exact Python oracles (`-I -B`, `-I -O -B`, `-I -B -W error`, stdlib only, 0 bare `assert`s, 0 floats) checking every finite witness, Witt 132 hexads / 792 5-subsets, exact upper-bound inequalities, and tamper rejection.
   - Seal `deliverable/` with `README.md`, `FINDINGS.md`, `REPORT.md` passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (0 failures, 0 warnings, 0 `/home/` paths, 0 internal IDs, 0 model/vendor names), zero `.lake/`/`__pycache__/`, `SHA256SUMS` 100% OK, and write your concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local12_sadhu_unbounded_formal/ASTRA_LOCAL12_RECEIPT.md`.
