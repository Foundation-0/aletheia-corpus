You are **Wave-2 Strike C** (`LPI-162`): Formalize and fresh-verify **Effective Hall's Conjecture (1970)** and **Pillai's Conjecture (1936)** in Lean 4 (`v4.36.0`) directly on top of our pre-built `abc-lean` checkout!

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/hall_pillai/` (create it).
Complete in <= 420 seconds.

## References (Read ONLY the relevant sections fast!)
1. Read the Hall & Pillai (#4) section of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/hunt/REPORT_HEADLINE_HUNT.md`.
2. Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src/Theorems/Abc.lean` and `PerfectPowers.lean` (ensure ZERO duplication — build strictly beyond what's already there!).

## Fast Lean Compilation (DO NOT RUN `lake build` ON MATHLIB!)
Use the ALREADY-BUILT `.olean` cache in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo`:
```bash
dest=$(mktemp -d)
export LEAN_PATH="$dest:$(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo && lake env printenv LEAN_PATH)"
lean +leanprover/lean4:v4.36.0 -o "$dest/HallPillai.olean" HallPillai.lean
leanchecker +leanprover/lean4:v4.36.0 --fresh -v HallPillai
```
Ensure `0 sorry`, `0 admit`, `0` custom `axiom`s (`#print axioms` shows ONLY standard Lean axioms; note `Theorems.Abc` dependency honestly).

## Targets in `HallPillai.lean`
1. **Effective Hall's Conjecture (`effective_hall_explicit` + `hall_conjecture`):**
   - For all positive integers $x, y$ with $x^3 \ne y^2$ (FIRST coprime, THEN general via gcd removal!), and any $n \in \mathbb{N}$ (setting $r = 1 + 1/(n+1)$, $\varepsilon = 3/(n+2)$ or exact sharp exponent), prove an explicit lower bound on $|x^3 - y^2|$ in terms of $\max(x^3, y^2)$ (and $x^{1/2 - \varepsilon}$) with explicit constant $\exp(-D_n/r)$!
2. **Effective Pillai's Conjecture (`pillai_explicit_bound` + `pillai_finite`):**
   - For every fixed $c \ne 0$, prove an explicit height bound (at $n=5$) AND finiteness of all tuples $(a, b, x, y)$ with $a, b \ge 2$, $x, y \ge 2$, $(x, y) \ne (2, 2)$ and $a^x - b^y = c$ (coprime & general)!

## Required Deliverables
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/hall_pillai/HallPillai.lean` (compiled & `leanchecker --fresh` PASS!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/hall_pillai/SUMMARY_HALL_PILLAI.md` (**STRICTLY <= 25 lines**: exact theorem names/signatures, explicit bounds, `lean` + `leanchecker --fresh` exit codes, `#print axioms`, SHA-256, honest Law-4 scope).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/hall_pillai/receipt.txt` (5 lines).
