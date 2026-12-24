# LPI-144 Wave 2C-Prep — Executive Summary: Top Erdős Corollary Targets

**Source:** `lsernau/abc-lean` pure-Mathlib theorems. **Method:** Local-only analysis (1221-problem DB, 1104 FC files).

## Top 10 Ranking (kill-gate: OPEN + zero-extra-hypothesis + ≤250 lines)

| # | Erdős# | Dependency | FC Path | Proof | ABC in FC? | Verdict |
|---|---|---|---|---|---|---|
| 1 | **936** (×4) | `Theorems.abc` | `ErdosProblems/936.lean` | 30–50 lines each | **NO** | ★★★ Cleanest, unmapped ★★★ |
| 2 | **373** | `Theorems.abc` | `ErdosProblems/373.lean` | 100–200 lines | YES (`of_abc`) | ★★ Strong ★★ |
| 3 | **935** | `Theorems.abc` | `ErdosProblems/935.lean` | 80–150 lines | YES (`parts_i_of_abc`) | ★★ Strong ★★ |
| 4 | **977** | `Theorems.abc` | `ErdosProblems/977.lean` | 100–200 lines | YES (`factorial_of_abc`) | ★★ Strong ★★ |
| 5 | **393** | `Theorems.abc` | `ErdosProblems/393.lean` | 80–150 lines | YES (`luca`) | ★★ Strong ★★ |
| 6 | **367** | `Theorems.abc` | `ErdosProblems/367.lean` | 80–150 lines | YES (`higher_full_parts_abc_two`) | ★★ Strong ★★ |
| 7 | **208** | `Theorems.abc` | `ErdosProblems/208.lean` | 150–250 lines | **NO** | ★ Good, longer proof ★ |
| 8 | **1108** | `Theorems.abc` | `ErdosProblems/1108.lean` | Unknown, >250? | **NO** | ☆ Speculative ☆ |
| 9 | 398 | `Theorems.abc` | `ErdosProblems/398.lean` | N/A | NO | ✗ KILL: FC asks exact {4,5,7} |
| 10 | 11 | `Theorems.abc` | `ErdosProblems/11.lean` | N/A | NO | ✗ KILL: not known from ABC alone |

## #936 Detail (strongest target — 4 independent theorems)

**Statement:** `EventuallyNotPowerful` for `2^n+1`, `2^n-1`, `n!+1`, `n!-1` (each is powerful for only finitely many n).

**Proof sketch (each ~30–50 lines):** One ABC application with ε=1/2.
- `2^n-1` powerful ⇒ `rad(2^n-1) ≤ √(2^n-1)`. ABC on `(1, 2^n-1, 2^n)`: `2^n ≤ K·(2·√(2^n))^(3/2)` ⇒ `2^(n/4) ≤ K·2^(3/2)` ⇒ n bounded.
- Same pattern for `2^n+1` (triple `(1,2^n,2^n+1)`), `n!+1` (triple `(1,n!,n!+1)`), `n!-1` (triple `(1,n!-1,n!)`).

**DB confirms:** Cushing–Pascoe [CuPa16] and CrowdMath [Cr20] proved ABC implies all four.

**FC status:** All 4 theorems `sorry`, `[category research open]`, NO ABC mention in FC file.

## Key Kill-Gate Rejections (prompt-listed IDs)

- **#364** (consecutive powerful triples): FC asks `¬∃n` (NONE). ABC gives FINITELY MANY, not NONE. FAIL.
- **#366** (2-full n, 3-full n+1): FC asks `∃n` (EXISTENCE). ABC gives finiteness. FAIL (opposite direction).
- **#398** (Brocard n!+1=m²): FC asks exact `{4,5,7}`. ABC gives only finiteness. FAIL.
- **#850** (Erdős–Woods): FC asks `∃x≠y`. ABC gives finiteness of pairs. FAIL (opposite direction).
- **#405** ((p-1)!+a^(p-1)=p^k): Not a fixed-coefficient Pillai instance. FAIL.
- **#1058**, **#937**, **#1081**: Already marked `solved` in FC. FAIL.
- **#677** (LCM distinctness), **#1107** (Waring for powerful): Not ABC corollaries. FAIL.

## RH/GRH / Sum-Product / Pillai / Fermat-Catalan / Skolem

No OPEN Erdős problem is a direct zero-extra-hypothesis corollary of `Theorems.riemannHypothesis`, `Theorems.generalizedRiemannHypothesis`, `Theorems.erdos_szemeredi`, `Theorems.pillai`, `Theorems.fermat_catalan`, or `Theorems.skolem_decidable`. RH consequences require hundreds of lines of additional analytic machinery.

## Recommended Action

1. **#936 first** — 4 theorems, cleanest proofs, ABC connection not yet in FC.
2. **#373, #935, #977, #393, #367** — ABC-conditional variants exist in FC (still `sorry`); fill by composing with `Theorems.abc`.
3. **#208** — Granville's squarefree gaps theorem; longer but well-understood.

Full analysis: `ERDOS_COROLLARY_TARGETS.md`
