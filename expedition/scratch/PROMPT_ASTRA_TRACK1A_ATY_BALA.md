# [FRONTIER_SCIENCE] Track 1A (`EXP-PALOMAR-2PT-ATY-BALA-1`): Hyperbolic Atiyah–Sutcliffe Open Seams + Bala's Unproved $v_m(n)$ Mod $p^{3r}$ & Sharp $s \in \{1,2\}$ Wall

You are a frontier pure-mathematics & formal-verification peer (`gpt-6.3-astra`, `xhigh` effort) working inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition` under **The Aletheia Method** (Laws 1–5 + `SOP-25` Expectation-Mismatch Inversion + `SOP-27` Recursive "Why?" Peeling).

## Workspace & Guardrails
- Write ALL new code, exact-$\mathbb{Z}/\mathbb{Q}$ verifiers, Lean 4.36.0 files, and derivation artifacts under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/` (isolated working directory; do NOT touch `gfq-codes` or Palomar submission branches).
- **Zero bare `assert`s** in Python; run all Python verifiers with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, and `-I -B -W error` (`3x -I` parity).
- **Exact arithmetic ONLY** (`int`, `fractions.Fraction`, `math.gcd`, exact integer/polynomial rings; NO float-threshold claims for algebraic truths!).
- If running any local `lake build` or `lean` check, wrap in `LAKE_SERIAL=1 flock /tmp/lean_build.lock ...` (NEVER pass `-j 1` to Lean `v4.36.0` `lake build`; watch RAM `MemAvailable`). Prefer lightweight Pure-`Init` Lean `4.36.0` files (`lean <file>.lean` directly if zero Mathlib deps — instant, `<200 MiB` RAM!).
- `PRIV=0`, `0` host paths or secrets in any repo-bound artifacts, `0` internal ticket IDs in Lean comments/docstrings.

## Step 1: Ground on T^0 Primary Sources (Read First!)
Inspect our live portal records and exact prior discoveries in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/palomar_portal_state.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (grep for `P655`, `Atiyah`, `Bala`, `363986`, `s=1`, `s=2`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/CONVERGENCE_WEAVES.md` (grep for `Atiyah`, `Bala`, `EXP-PALOMAR-2PT-ATY-BALA-1`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/point-charges/` (or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0/`) to inspect our existing 3-charge / hyperbolic determinant / congruence infrastructure.

## Step 2: Attack Leg B FIRST (Highest Instant Theorem + `SOP-27` Why-Peeling Yield!)
### Bala's Unproved Sibling $v_m(n)$ Mod $p^{3r}$ AND the Sharp $s \in \{1,2\}$ Wall
Our Palomar inbound 2-point differencing (`P655`) uncovered two remarkable, tightly linked exact-arithmetic facts:
1. **Bala's unproved sibling sequence** (`OEIS A363986 / A363988 / A363990`, adjacent to Palomar-certified supercongruences):
   $$v_m(n) = \sum_{k=0}^{n} (-4)^{n-k} \binom{n}{k} \binom{mn+2k}{2k} \binom{2k}{k}$$
   observed **0 failures** of the supercongruence $v_m(p^r n) \equiv v_m(p^{r-1} n) \pmod{p^{3r}}$ (check the exact modulus / exponent / shift from `frontier_portals.md` & `palomar_portal_state.json`!).
2. **Our Newly Discovered Sharp $s \in \{1,2\}$ Wall:** When generalizing the binomial step $s$ (e.g., $\binom{mn+sk}{sk}\binom{sk}{k}$ or the exact parametrized family recorded in `frontier_portals.md`), **$s=1$ and $s=2$ hold with 0 failures**, whereas **$s=3,4,5$ fail cleanly (`3–4/15` primes)!**

**Your Mission on Leg B:**
1. **Exact-$\mathbb{Q}$ / Exact-$\mathbb{Z}/p^{3r}\mathbb{Z}$ Verification & Sharp Boundary Map:**
   - Write an independent, 0-shared-code exact integer Python script `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/verify_bala_s_wall.py` testing $v_{m,s}(n)$ across primes $p \in \{5,7,11,13,17,19,23,29,31\}$, $r \in \{1,2,3\}$, $m \in \{-3..5\}$, $s \in \{1..6\}$, AND testing whether the $(-4)^{n-k}$ base is the unique $s=2$ resonant value (check general $c^{n-k}$!).
   - Find the exact $p$-adic valuation $\nu_p\!\bigl(v_{m,s}(p^r n) - v_{m,s}(p^{r-1} n)\bigr)$ for $s=1,2,3,4,5$ and isolate the **exact minimal obstruction polynomial / $p$-adic residue** causing $s \ge 3$ to break!
2. **`SOP-25` + `SOP-27` Recursive "Why?" Peeling (Strip to Bare Exact Operator!):**
   - Ask *Why does $s=2$ with $(-4)^{n-k}$ survive mod $p^{3r}$ while $s \ge 3$ fails?*
   - Check the exact generating function / hypergeometric / WZ / Chu–Vandermonde / Apéry–Dwork / modular / Legendre-polynomial transformation! Notice $\binom{2k}{k}$ has $(-4)^{-k}$ as the EXACT square-root discriminant scale of $(1-4x)^{-1/2}$ / Legendre $P_n$ / Chebyshev / central binomial reflection (`(-4)^{n-k} \binom{2k}{k}` transforms into a signed binomial / single-sum or symmetric reflection identity, whereas $\binom{sk}{k}$ for $s \ge 3$ has discriminant $s^s / (s-1)^{s-1}$ and non-quadratic Galois/hypergeometric monodromy!).
   - **Test this hypothesis rigorously!** Can $v_m(n)$ for $s=2$ be rewritten via a **closed-form algebraic / hypergeometric / WZ / q-analogue / Jacobsthal–Kazandzidis identity** into an explicit form whose mod $p^{3r}$ supercongruence is **PROVABLE** (either completely for all $p \ge 5, r \ge 1, m \in \mathbb{Z}$, or for $r=1$ mod $p^3$ as a first milestone, or via $q$-congruence $\pmod{\Phi_n(q)^3}$)?
   - Check whether a **deformed base** $c_s$ (like $-s^s/(s-1)^{s-1}$ in $\mathbb{Q}_p$!) rescues $s=3$, OR whether there is a genuine **irreducible $p$-adic / Galois / Kazandzidis-degree obstruction** at $s=3$! Either result (a proof of $v_m(n) \pmod{p^{3r}}$ + exact characterization of the $s \in \{1,2\}$ wall, OR an exact $s=3$ rescue constant!) is a major publishable breakthrough!
3. **Formalize the Proved Algebraic Identity / Congruence Core in Pure-`Init` Lean `4.36.0`:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/BalaSupercongruence.lean` using **Pure-`Init` Lean 4.36.0** (`0` sorry, `0` axioms — `#print axioms` literal `[]`!), proving the exact transformation / generating-function / binomial-sum equivalence and concrete/structural supercongruence lemmas, verified directly with `lean`!

## Step 3: Attack Leg A — Open Hyperbolic Atiyah–Sutcliffe C3 ($n=3,4$) & C1/C2 ($5 \le n \le 25$) / $\mathrm{Sp}(m)$ ($n < 18$)
Read the exact open hyperbolic Atiyah–Sutcliffe / $\mathrm{Sp}(m)$ problem statements from `palomar_portal_state.json` & `frontier_portals.md` (`P655` × `Foundation-0/point-charges`).
1. Build an exact-arithmetic ($\mathbb{Z}/\mathbb{Q}$ / exact algebraic $\mathbb{Q}(\sqrt{D})$ / exact interval-certified) verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/verify_hyp_atiyah_sutcliffe.py` for:
   - **Hyperbolic C3** ($n=3,4$): test extreme collinear, near-ideal-boundary, regular-simplex, and perturbed-degenerate configurations in the Poincaré ball / upper half-space / Klein model (rational hyperbolic points with rational distances / cross-ratios so Gram/determinant matrices are 100% EXACT over $\mathbb{Q}$!).
   - **Hyperbolic C1/C2** ($n=5,6,7,\dots$) and **$\mathrm{Sp}(m)$** ($n < 18$): compute exact normalized determinants $D_{\mathrm{hyp}}(x_1,\dots,x_n)$, hunt for any exact counterexample ($< 1$ or $< 0$ or violation of C3) OR identify the exact algebraic positivity decomposition (sum-of-squares / Cauchy–Binet / Schur-complement / permanent-determinant domination)!
   - Cross-check our **Law-5 Exact-Operator Bridge** to `Foundation-0/point-charges` (3-charge Hessian $\det \tilde{H} = 2 P_{\min}/(r_1 r_2 r_3)^2$ & Schur complement!).
2. If you discover either:
   - An **exact rational counterexample** (instant breakthrough!), certify it in Pure-`Init` Lean 4.36.0 over $\mathbb{Z}/\mathbb{Q}$ with `[]` axioms; OR
   - An **exact algebraic positivity / SOS / Gram-decomposition theorem** for $n=3$ or $n=4$ Hyperbolic C3 (which is explicitly OPEN!), formalize its exact algebraic core in Pure-`Init` Lean 4.36.0 (`HypAtiyahSutcliffe.lean`, `[]` axioms)!

## Step 4: Output & Receipt
1. Write a thorough, crystal-clear technical report `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/FINDINGS.md` containing:
   - Exact verbatim formulas, theorem statements, counterexamples (if any), and `SOP-27` Why-peeling layers
   - Exact verification outputs (`3x -I` Python + `lean` `#print axioms` receipts)
   - Honest Law-4 novelty & scope tags (`N0`/`N1`/`N2`, `exact`/`sampled`, local/global)
   - Concrete next-step plan for PR into `Foundation-0/math0` and/or `Foundation-0/point-charges` (and Palomar eligibility!).
2. Write a compact <=12-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala_receipt.txt`.
