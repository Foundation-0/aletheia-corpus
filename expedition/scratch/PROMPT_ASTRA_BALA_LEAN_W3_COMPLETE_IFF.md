Complete Wave 3 of the Pure-Init Lean 4.36.0 (`0` Mathlib) formalization in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bala_full_lean/` to close the ONLY remaining open gap from Wave 2:

**Goal:** Prove general rational unit-base necessity at $s \in \{1, 2, 3, 4\}$ (including perturbation around $c = -4$), completing the **100% universal rational `iff` classification of the Bala supercongruence tower (`∀ s ≥ 1, ∀ c ∈ ℚ` reduced, `TowerQ s c ↔ c = 0 ∨ (s ≤ 2 ∧ c = -4)`)** in Pure-`Init` Lean `v4.36.0` with `0` sorry, `0` warnings, `0` non-standard axioms (`[]` / `[propext]` only), and `leanchecker --fresh RC=0`!

EXACT KEY ALREADY PROVED IN PROSE:
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/FINDINGS.md` (specifically the **Exact $p=5$ $\mathbb{Q}_5$-Locus Theorem**: for all $c \in \mathbb{Q}_5$, all $s, R \ge 1$, the supercongruence tower at $p=5$ forces $c \equiv 0 \pmod{5^{R+2}}$, OR — exclusively when $s \le 2$ — $c \equiv -4 \pmod{5^{R+2}}$) AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bala_full_lean/FINDINGS.md` (`Bala.zeroRigidity`, `Bala.largeIff`, `Bala.rationalMinusFourIff`, `Bala.rationalSufficient`).

PROOF STRATEGY (Pure-Init Lean 4.36.0):
1. Translate the exact $p=5$ $\mathbb{Q}_5$-locus argument into Pure-`Init` Lean arithmetic over `Rat`/`Int` (for reduced $c = a/b$ with $5 \nmid b$, `TowerQ s c` at $p = 5$ forces $5^{R+2} \mid a$ for all $R \ge 1 \implies a = 0$, OR when $s \in \{1, 2\}$, $5^{R+2} \mid (a + 4b)$ for all $R \ge 1 \implies a = -4b \implies c = -4$!).
2. Verify that at $s \in \{3, 4\}$, the $p=5$ locus eliminates $c \equiv -4$ as well as all non-zero unit residues, forcing $5^{R+2} \mid a$ for all $R \ge 1 \implies a = 0$!
3. Combine with Wave 2's `Bala.largeIff` ($s \ge 5$), `Bala.rationalSufficient`, and denominator obstruction (`p ≥ 5` cannot divide reduced denominator $b$) to prove the SINGLE flagship theorem:
   - `Bala.rationalClassification` (universal `iff` for ALL $s \ge 1$ and ALL reduced $c \in \mathbb{Q}$!)
   - `Bala.integerClassification` (universal `iff` for ALL $s \ge 1$ and ALL $c \in \mathbb{Z}$!)
   - Plus explicitly expose the `p = 5` locus rigidity lemma (`Bala.fiveAdicLocus`) so both Bala and the $p=5$ $\mathbb{Q}_5$-locus are formally certified!
4. Run `flock /tmp/lean_build.lock lake build` (NO `-j 1`), `flock /tmp/lean_build.lock $HOME/.local/bin/leanchecker --fresh Bala`, refresh `axioms.log` and `FINDINGS.md` with exact theorem names, signatures, and axiom counts, and write a compact receipt (`<= 16` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bala_full_lean_w3_receipt.txt`.

STRICT HYGIENE:
- Pure `Init` Lean `v4.36.0` ONLY (`0` Mathlib).
- `0` `sorry`, `0` `axiom`, `0` warnings, `0` bare `assert`s, `PYTHONDONTWRITEBYTECODE=1`.
- Do NOT claim anything not proved by `leanchecker --fresh RC=0`; if any subcase genuinely remains open, report it with complete honesty.
