# LPI-193 DeepSeek v4.1 Flash Frontier Ceiling Ladder — Rung 2 (`1337isnot1337/solved-conjectures#2074`: Quadratic-Phase Rank of `AND_n`)

## Mission (Open Frontier Combinatorics/Algebra + Exact Verification + Pure-`Init` Lean `4.36.0`)
Investigate open owner-invited research issue **`1337isnot1337/solved-conjectures#2074`** (*Constant Degree Hypothesis: quadratic-phase rank of `AND_n`*) and attack its open frontier:
- What is the minimum number $\tau(n)$ of degree-$\le 2$ Boolean phases $(-1)^{P(x)}$ ($P : \mathbb{F}_2^n \to \mathbb{F}_2$, $\deg P \le 2$) whose linear combination over $\mathbb{Q}$ (or $\mathbb{R}$ / $\mathbb{Z}[1/2]$ / $\mathbb{Z}_3$) equals $\mathrm{AND}_n(x) = \prod_{i=1}^n x_i$?
- Known baseline in `#2074`: classical $2^{n/2}$, Tsukiji conjecture (refuted at $n=6$), and recursive block construction $\tau(8j) \le 3 \cdot 2^{3j}$ giving asymptotic exponent $\le 3/8 = 0.375$.
- **Open frontier target:** Beat exponent **`3/8 = 0.375`** via an exact finite-block / recursive / tensor / symplectic / Gauss-sum quadratic-phase decomposition (giving $\lim_{n\to\infty} \frac{\log_2 \tau(n)}{n} < \frac{3}{8}$), **OR** discover sharper finite-$n$ exact identities ($n \le 24$ or beyond) and exact structural obstructions / lower bounds — AND formally certify the exact identities in **Pure-`Init` Lean 4.36.0** + exact-`Fraction` Python!

## Working Directory
Create and work ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/rung2_quadphase_and/` (do NOT clone `solved-conjectures` yet or push anything!).

## Required Steps
1. **Read the Exact Upstream Portal First (`Laws 1 & 4`):**
   - Run `gh issue view 2074 --repo 1337isnot1337/solved-conjectures --comments` (read-only) to extract the EXACT normalization, coefficient field, exact $n=6$ Tsukiji refutation, exact $\tau(8j) \le 3 \cdot 2^{3j}$ construction, and every detail of what the owner requested for a PR against the `research` branch.
2. **Exact-`Fraction` Reconstruction & Independent Verification:**
   - Write an exact-`Fraction`/`int` Python script (`scripts/verify_quadphase_and.py`, zero floats, zero bare `assert`s) that independently verifies on ALL $2^n$ inputs (by exact evaluation over $\mathbb{F}_2^n$ AND algebraic/Walsh–Hadamard / Kronecker block proof for arbitrary $j$):
     - The $n=6$ Tsukiji refutation,
     - The $\tau(8j) \le 3 \cdot 2^{3j}$ base & inductive block identity,
     - Any improved identities we discover in Step 3.
3. **Frontier Attack — Beat Exponent `3/8 = 0.375` (or Certify Sharp Exact Bounds!):**
   - Strip `#2074`'s $\tau(8j) \le 3 \cdot 2^{3j}$ recursion to its bare algebraic operator (how does a finite basis of symmetric/structured functions on $\mathbb{F}_2^k$ close under tensor product with rank multiplier $M < 2^{3k/8}$?).
   - Systematically search (via exact $\mathbb{Q}$ linear algebra / rank-1 & low-rank quadratic-form projections / block-diagonal + cross-term couplings / finite-field Gauss sums / recursive coupled systems $F_1, \dots, F_r$ where $M = \text{spectral radius}$ of the transition matrix satisfies $\frac{\log_2 M}{k} < \frac{3}{8}$!) for:
     - **Target A (Breakthrough):** An exact coupled recursion or tensorable finite-block identity achieving asymptotic exponent **strictly $< 3/8 = 0.375$** (verified algebraically for all $j \ge 1$ AND numerically by brute force on all $2^n$ inputs for the base block!).
     - **Target B (Sharp Finite Improvements / Exact Obstruction):** If no coupled recursion beats $3/8$ within this strike, search for strictly tighter exact finite-$n$ identities (e.g. smaller $\tau(n)$ for $n = 6, 7, 8, 9, 10, 12, 16, 24$ or tighter prefactor $c < 3$ in $\tau(8j) \le c \cdot 2^{3j}$) AND prove exact algebraic lower bounds / basis-closure obstructions explaining WHY $3/8$ arises (e.g. exact rank of the Walsh / quadratic-phase Gram matrix or exact minimal rank over restricted symmetric/block-coupled subspaces!).
   - **HONESTY RULE (`Law 4`):** NEVER fudge or claim an exponent $< 3/8$ unless EVERY base identity and inductive step is 100% EXACT over $\mathbb{Q}$ and machine-checked on all $2^n$ inputs AND formally proved for all $j$! If `3/8` survives our search, report the exact minimal obstruction / tightest verified identity honestly.
4. **Pure-`Init` Lean `4.36.0` Formal Certification:**
   - Initialize a standalone Pure-`Init` Lean `4.36.0` package (`lean/`) using the local `leanprover/lean4:v4.36.0` toolchain (`-DautoImplicit=false -DwarningAsError=true`, NO Mathlib!).
   - Formally prove (with ZERO `sorry`/`admit`/`axiom`/`native_decide`/`partial`/`unsafe`):
     - The exact algebraic recursion theorem for all $j \in \mathbb{N}$ (proving our sharpest achieved bound — either `< 3/8` if achieved, or $\tau(8j) \le 3 \cdot 2^{3j}$ + any improved finite/prefactor identities + exact algebraic obstruction theorems!),
     - Exact finite-input verification of the base identities (using clean structural algebra or `decide`, NEVER `native_decide`!).
   - Verify: `lake build --wfail` (RC=0, 0 warnings), `$HOME/.local/bin/leanchecker --fresh` on all modules (RC=0), `#print axioms` strictly subsets of `{propext, Classical.choice, Quot.sound}`.
5. **Python R4 3-Mode Parity:**
   - Run `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `scripts/verify_quadphase_and.py` confirming RC=0 and identical stdout SHA-256 across all 3 modes.

## Output Receipt
Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG2_QUADPHASE_AND.md` stating:
- Exact `#2074` baseline reconstructed (field, normalization, $n=6$ refutation, $\tau(8j)$ formula),
- Exact best exponent / finite $\tau(n)$ / obstruction theorem achieved (BEATS `3/8` vs MATCHES `3/8` + sharper finite/prefactor/obstruction),
- Exact Lean theorem count, `lake build --wfail` + `leanchecker --fresh` + `#print axioms` status,
- Exact 3× R4 Python SHA-256,
- Concrete verdict on whether this is ready to package as a PR against `1337isnot1337/solved-conjectures` `research` branch.
