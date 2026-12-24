# FC ABC-Closable Summary — Wave 4A-1

**Scan:** 1104 ErdosProblems files + Wikipedia/Other. 556 open (with `sorry`).
**Excluded:** 936, 977 (proved); 208, 367, 373, 393, 935 (in flight).

## Top 10 NEW Tier-A Targets (ranked by ease + impact)

| # | Problem | File | Tier | Why ABC works |
|---|---|---|---|---|
| 1 | **Fermat–Catalan** | `Wikipedia/FermatCatalanConjecture.lean` | A | `a^m+b^n=c^k`, `1/m+1/n+1/k<1` → quality `>1/(1/m+1/n+1/k)>1`. Direct `of_abc`. |
| 2 | **Weak Hall** | `Wikipedia/Hall.lean` | A | `|y²-x³|>C·x^(1/2-ε)`. ABC on `(x³,k,y²)` gives exactly this. Needs gcd lemma. |
| 3 | **Brocard finiteness** | `ErdosProblems/398.lean` | A- | `n!+1=m²`. `rad(n!)≤4^n` → quality→1. Effective ABC bounds `n`. |
| 4 | **Brocard exact set** | `ErdosProblems/398.lean` | B | ABC bounds `n≤N`, then finite computation. Needs Stirling. |
| 5 | **Beal (partial)** | `Wikipedia/BealConjecture.lean` | B | ABC gives finiteness of coprime solutions; Beal claims zero. Needs modular methods. |
| 6 | **Pillai** | `Wikipedia/Catalan.lean` | B | `a·xⁿ-b·yᵐ=c`. Needs S-unit theorem, not just ABC. |
| 7 | **Erdős 1108.ii** | `ErdosProblems/1108.lean` | B | Sums of distinct factorials that are powerful → finite. Needs custom radical bound. |

## Tier C (obstructed) — key examples

- **364** (3 consecutive powerful): `rad(n)≤√n` → quality→1, fails (b).
- **938** (3 powerful in AP): `a+b=2c` form, quality→2/3<1, fails (b).
- **940/943** (additive bounds for powerful numbers): not abc-type equations.
- **Hall (full, exp=1/2)**: ABC only gives `1/2-ε`, not exactly `1/2`.

## Files written

- `FC_ABC_CLOSABLE_CATALOG.md` — full ranked catalog with theorem signatures + 2B math
- `scan_fc_abc_targets.py` — scanning script (run with `python3 -I -B`)
- `scan_results.json` — raw scan output
