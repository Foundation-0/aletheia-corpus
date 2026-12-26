# LPI-193 DeepSeek Rung 2 Part 2 (Timeboxed Closure on `1337isnot1337/solved-conjectures#2074`)

Continue inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/rung2_quadphase_and/` (your `scripts/explore.py` and `scripts/anneal.py` are already there — do NOT re-read huge issue threads from scratch; check your existing scripts first!).

## Strict Timebox (Total <= 520s — ALWAYS Write Receipt Before 540s!)
1. **0–180s — Finish Exact Search & Exact-`Fraction` Verification:**
   - Check what `scripts/explore.py` and `scripts/anneal.py` already discovered on `#2074` (exact normalization, $n=6$ Tsukiji refutation, $\tau(8j) \le 3 \cdot 2^{3j}$ recursion, and whether ANY finite block / coupled recursion beats exponent `3/8 = 0.375` or sharpens finite-$n$ $\tau(n)$ or prefactor $c < 3$!).
   - Also check the exact algebraic structure of the Obara $n=8$ recursion (how 3 states / symmetric subspaces propagate with multiplier $8 = 2^3$ per 8 bits): test exact algebraic improvements (e.g., smaller $n=6,7,8,9,10,12$ exact decompositions via `Fraction` / exact linear algebra, or coupled 2-state/4-state recursions on $k=6,7,9,10,11,12$ bits).
   - **STOP exploring at 180s** and lock in your best **100% exact, brute-force-verified** identities (plus any exact algebraic obstruction/lower bound proved!).
2. **180–300s — Exact-`Fraction` Python Checker (`3× R4`):**
   - Write `scripts/verify_quadphase_and.py` (exact `int`/`Fraction` ONLY, zero floats, zero bare `assert`s) that checks:
     - Exact $n=6$ Tsukiji refutation over $\mathbb{Z}_3$ / $\mathbb{Q}$,
     - Exact $\tau(8j) \le 3 \cdot 2^{3j}$ base & inductive transition identity (all $2^8 = 256$ inputs + algebraic tensor step),
     - Every new sharper finite-$n$ identity, improved exponent $< 3/8$ (if found!), OR exact subspace obstruction found in Step 1.
   - Run 3× R4 parity (`PYTHONDONTWRITEBYTECODE=1`): `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` confirming RC=0 and identical stdout SHA-256!
3. **300–500s — Pure-`Init` Lean `4.36.0` Formal Certification:**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/rung2_quadphase_and/lean/`, initialize a clean Pure-`Init` Lean `4.36.0` package (`leanprover/lean4:v4.36.0`, `-DautoImplicit=false -DwarningAsError=true`, NO Mathlib!).
   - Prove (with ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`) ALL exact theorems:
     - Exact finite evaluation identities for the $n=6$ Tsukiji refutation and base quadratic-phase decompositions,
     - Exact inductive recursion theorem for all $j : \mathbb{N}$ proving our sharpest achieved upper bound ($\tau(8j) \le 3 \cdot 2^{3j}$, or strictly sharper if achieved!) + any exact algebraic obstruction theorem proved,
     - Clean `#print axioms` verification (`{propext, Classical.choice, Quot.sound}` only), `lake build --wfail` (RC=0, 0 warnings), and `$HOME/.local/bin/leanchecker --fresh` (RC=0 on all modules).
4. **500–540s — Write Receipt:**
   - Write `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG2_QUADPHASE_AND.md` reporting:
     - Exact `#2074` baseline vs our sharpest verified result (honestly: `BEATS_3_8` / `SHARPENS_FINITE_N` / `CERTIFIES_3_8_PLUS_OBSTRUCTION`),
     - Exact Lean theorem list & count, `lake build --wfail` + `leanchecker --fresh` + `#print axioms` status,
     - 3× R4 Python SHA-256,
     - Exact readiness for PR against `1337isnot1337/solved-conjectures` `research` branch.
