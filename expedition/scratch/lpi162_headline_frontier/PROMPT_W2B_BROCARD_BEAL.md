You are **Wave-2 Strike B** (`LPI-162`): Formalize and fresh-verify TWO 100-year-old headline Diophantine breakthroughs in Lean 4 (`v4.36.0`) directly on top of our pre-built `abc-lean` checkout:
1. **Brocard's Problem (1876):** Explicit finite bound $n \le N_0$ AND finiteness `{(n, m) : ℕ × ℕ | n.factorial + 1 = m ^ 2}.Finite` (`BrocardBound.lean`).
2. **Fermat–Catalan & Beal's Conjecture (1993/1995):** Explicit universal upper bounds ($\log(c^r) \le 1764 D_{41}$ for Fermat–Catalan with $\frac{1}{p}+\frac{1}{q}+\frac{1}{r} < 1$, and $\log(c^r) \le 144 D_{11}$ for Beal with $p,q,r \ge 3$, $(p,q,r) \ne (3,3,3)$ + FLT3 closure if in Mathlib!) AND finiteness of coprime solutions (`FermatCatalanBeal.lean`).

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/brocard_beal/` (create it).
Complete in <= 420 seconds. **Ship `BrocardBound.lean` FIRST (compile + fresh-check it), then `FermatCatalanBeal.lean`!**

## References (Read ONLY the relevant sections fast!)
1. Read the Brocard (#3) and Fermat–Catalan/Beal (#5) sections of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/hunt/REPORT_HEADLINE_HUNT.md`.
2. Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src/Theorems/Abc.lean`, `Fermat.lean`, and `PerfectPowers.lean` (ensure ZERO duplication — build strictly beyond what's already there!).

## Fast Lean Compilation (DO NOT RUN `lake build` ON MATHLIB!)
Use the ALREADY-BUILT `.olean` cache in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo`:
```bash
dest=$(mktemp -d)
export LEAN_PATH="$dest:$(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo && lake env printenv LEAN_PATH)"
lean +leanprover/lean4:v4.36.0 -o "$dest/BrocardBound.olean" BrocardBound.lean
leanchecker +leanprover/lean4:v4.36.0 --fresh -v BrocardBound
lean +leanprover/lean4:v4.36.0 -o "$dest/FermatCatalanBeal.olean" FermatCatalanBeal.lean
leanchecker +leanprover/lean4:v4.36.0 --fresh -v FermatCatalanBeal
```
Ensure `0 sorry`, `0 admit`, `0` custom `axiom`s (`#print axioms` shows ONLY standard Lean axioms; note `Theorems.Abc` dependency honestly).

## Required Deliverables
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/brocard_beal/BrocardBound.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/brocard_beal/FermatCatalanBeal.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/brocard_beal/SUMMARY_BROCARD_BEAL.md` (**STRICTLY <= 25 lines**: exact theorem names/signatures, explicit bounds, `lean` + `leanchecker --fresh` exit codes, `#print axioms`, SHA-256s, honest Law-4 scope).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/brocard_beal/receipt.txt` (5 lines).
