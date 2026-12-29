# Pure-Lean Frontier Strike: Binary Krawtchouk Nonvanishing (`google-deepmind/formal-conjectures#12691` / MO 515696)

## Objective
Investigate and resolve (by certified counterexample OR deep universal structural theory) the open MathOverflow conjecture **MO 515696** formalized in `google-deepmind/formal-conjectures#12691` (`Mathoverflow515696.coeff_ne_zero`):

$$\text{coeff}(A, B, k) := [x^k]\,(1 - x)^A (1 + x)^B = \sum_{j=0}^{k} (-1)^j \binom{A}{j} \binom{B}{k - j}.$$

**Conjecture (`#12691`):** For all natural numbers $A, B, k$ with $9 \le A \le k$ and $2k + 9 \le A + B$, $\text{coeff}(A, B, k) \ne 0$.

All formal deliverables MUST be built in **standalone `Init`-only Lean 4.37.1** (zero Mathlib, zero external dependencies, zero `Classical.choice`, zero `sorry`, zero `admit`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, axioms strictly subset of `{propext, Quot.sound}`, `lake build --wfail` and `leanchecker --fresh` `RC=0`).

## Working & Deliverable Paths
- Workspace root: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/`
- Work/scripts dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/work/`
- Clean deliverable package: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/deliverable/` (Lean package name: `KrawtchoukZero`)
- Final report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/OPUS56_KRAWTCHOUK_ZERO_REPORT.md`

## Phase 0: Exact Statement & Honest Prior-Art Check (Law 4, <= 5 min)
1. Fetch the exact PR diff & Lean file of `google-deepmind/formal-conjectures#12691` via `gh api repos/google-deepmind/formal-conjectures/pulls/12691/files` and `gh api repos/google-deepmind/formal-conjectures/issues/12691/comments` so our statement matches 100% verbatim.
2. Note the exact Krawtchouk polynomial connection: with $N = A + B$, $\text{coeff}(A, B, k) = (-1)^k K_k(A; N)$ (check sign convention explicitly!), and by Krawtchouk duality:
   $$\binom{N}{A} K_k(A; N) = \binom{N}{k} K_A(k; N), \qquad \text{with } m := N - 2k = B + A - 2k \ge 9.$$
   Check known literature on integer zeros of binary Krawtchouk polynomials (e.g., Chihara–Stanton 1990, Habsieger–Stanton 1993, Krasikov–Litsyn 1996, Stroeker–de Weger 1999, MO 506180) so we attribute all known results honestly (`N0`/`N1`/`N2`) and NEVER claim prior theorems as new.

## Phase 1: Aggressive Two-Sided Exact Search (Counterexample Hunt + Sharpness Anatomy)
Write fast exact Python (`int`, `math.isqrt`, `fractions.Fraction`) or C/Python scripts in `work/` (remember `PYTHONDONTWRITEBYTECODE=1`) to:
1. **Reconstruct the exact boundary sharpness ($A \le 8$ and $m = N - 2k \le 8$):**
   Find ALL integer zero families for $A \in \{1, 2, \dots, 8\}$ and for $m \in \{0, 1, \dots, 8\}$! Understand *why* the conjecture puts the threshold at $9$ in BOTH $A \ge 9$ AND $m \ge 9$.
2. **Deep counterexample hunt for $9 \le A \le k$ and $m = N - 2k \ge 9$:**
   - Because $K_A(k; N) = 0 \iff \text{coeff}(A, N-A, k) = 0$, for fixed small $A \in \{9, 10, 11, 12, \dots, 25\}$, $K_A((N-m)/2; N)$ is a polynomial of degree $\lfloor A/2 \rfloor$ in $m^2$ and $N$!
   - For $A = 9$, $K_9((N-m)/2; N) / m$ is a **degree-4 polynomial** in $(m^2, N)$!
   - Search far beyond the naive $B \le 1000$ box:
     - Exact root-tracking / integer-root search over $A \in [9, 25]$ and large $N$ (e.g. up to $N = 200{,}000+$ for $A = 9, 10, 11, 12$, plus fixed-$m$ slices $m \in [9, 200]$ solving $P_{A,m}(N) = 0$ in $N$ — a single univariate integer polynomial in $N$ of degree $\lfloor A/2 \rfloor$ where rational root theorem / exact integer Newton finds EVERY integer root $N$ across ALL $N \in \mathbb{N}$ in milliseconds!!).
     - WAIT — READ THAT AGAIN!! For ANY fixed $(A, m)$ with $m = N - 2k \ge 9$, $K_A((N-m)/2; N)$ is a **UNIVARIATE POLYNOMIAL IN $N$** (or in $k$)! We can find **EVERY** integer root $N \ge 2A + m$ (of ANY size — even $N = 10^{100}$!!) for tens of thousands of $(A, m)$ pairs with **100% exactness** via rational root / Sturm / exact integer bisection!!
     - Also check fixed-$k$ and fixed-$B-A$ slices, AND check whether any $A=9$ or $A=10$ curve has positive-rank elliptic factors or Pell parameterizations yielding gigantic solutions!
   - **If a counterexample $(A, B, k)$ is found:** immediately cross-verify with TWO independent exact integer implementations (binomial sum AND polynomial multiplication $(1-x)^A(1+x)^B$ AND recurrence) before proceeding!

## Phase 2: Standalone `Init`-Only Lean 4.37.1 Formalization (`deliverable/KrawtchoukZero`)
Follow the clean architecture of `Foundation-0/math0` studies (e.g. `QldpcHolonomy`, `LubellMulticolour`):
- `lean-toolchain`: exact `leanprover/lean4:v4.37.1`
- `lake-manifest.json`: empty packages (`{"version":"1.1.0","packagesDir":".lake/packages","packages":[],"lakeDir":".lake"}`)
- `lakefile.toml`: clean `KrawtchoukZero` package
- `KrawtchoukZero/*.lean`: modular, `Init`-only, ZERO `Classical.choice` (avoid `omega`/`ac_rfl` where they pull `Classical.choice`; prove cleanly with structural induction & `Nat`/`Int` lemmas!)
- `AxiomAudit.lean`: programmatically inspects EVERY constant in every module and fails if any axiom outside `{propext, Quot.sound}` is used!
- `search/krawtchouk_oracle.py`: independent exact Python oracle (zero bare `assert`s — use explicit `if not ...: raise RuntimeError(...)` so R4 `-I -B`, `-I -O -B`, `-I -B -W error` all pass identically!).

### What to Prove in Lean 4.37.1
- **If a counterexample $(A^*, B^*, k^*)$ IS found (DISPROOF!):**
  1. Certify the exact disproof theorem `exists_counterexample : ∃ A B k, 9 ≤ A ∧ A ≤ k ∧ 2 * k + 9 ≤ A + B ∧ coeff A B k = 0` in `Init`-only Lean 4.37.1 (using a clean certificate / exact modular or binary-tree arithmetic proof that runs fast in kernel with zero `Lean.ofReduceBool`/`native_decide`!).
  2. Prove the core Krawtchouk algebra (generating function identity, exact duality $\binom{A+B}{A}\text{coeff}(A,B,k) = \binom{A+B}{k}\text{coeff}(k, A+B-k, A)$, symmetries, 3-term recurrence) AND exact sharpness / boundary classification for $A \le 8$ and $m \le 8$ AND analyze whether the counterexample is isolated or part of an infinite family!
- **If NO counterexample is found (STRUCTURAL THEORY + SHARP CLASSIFICATION):**
  1. Prove the full exact `Init`-only Krawtchouk algebraic toolkit: generating-function equivalence (`coeff` equals $[x^k](1-x)^A(1+x)^B$), exact symmetry/duality $\binom{A+B}{A}\text{coeff}(A,B,k) = \binom{A+B}{k}\text{coeff}(k, A+B-k, A)$, Pascal/3-term recurrences, parity/sign laws (`m = 0` forces `coeff = 0` for odd `A`, etc.).
  2. Prove **exact sharpness at the boundary $A \le 8$ and $m \le 8$** (explicit verified infinite families / sporadic zeros explaining the exact threshold `9`!).
  3. Prove the **strongest possible universal nonvanishing theorems** in `Init`-only Lean 4.37.1:
     - Exact $2$-adic / $p$-adic valuation & Lucas/Kummer nonvanishing theorems (covering infinite dense families of $(A, B, k)$ inside the conjecture region!),
     - Exact closed-form algebraic reductions of $K_A((N-m)/2; N)$ for small $A$ (including $A = 9, 10$ if tractable) and exact nonvanishing for infinite stripes of $m = N - 2k$ or $A$,
     - Exact real/rational root bounds proving that for any fixed $(A, m)$ in our certified range, ALL integer solutions $N$ are exhaustively accounted for, plus exact formal certification of boundary stripes (`A = 9` for fixed `m` or exact algebraic/congruence obstructions!).

## Phase 3: Verification, Prose Gate & Seal (Leave Time! Start Sealing by t = 38 min!)
1. Run Lean verification inside the Lean resource guard:
   ```bash
   python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
     --exec --pool lean --wait-seconds 900 --timeout-seconds 420 -- \
     bash -c 'cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/deliverable && lake build --wfail && lake env lean AxiomAudit.lean && lake env leanchecker --fresh KrawtchoukZero'
   ```
2. Run `search/krawtchouk_oracle.py` under all three R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1`.
3. Write `deliverable/README.md` in crisp, plain, honest mathematical prose (no em dashes, no internal IDs, no host paths, concise paragraphs <= 400 chars) and pass:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` (`0` failures, `0` warnings, `RC=0`).
4. Delete `deliverable/.lake/` and any `__pycache__/` BEFORE generating sorted `deliverable/SHA256SUMS` (excluding itself) and verify `sha256sum -c SHA256SUMS`.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/OPUS56_KRAWTCHOUK_ZERO_REPORT.md` (`<= 60` lines) with verdict (`DISPROVED` or `STRUCTURAL_PROGRESS`), exact theorem/module counts, axioms, oracle stats, prior-art status, and `SHA256SUMS` digest.
