# Blinded Pre-PR Adversarial Verification Audit — BlockSquare

**Auditor:** Independent adversarial verifier (blinded)
**Source deliverable:** `.../local8_openai_papers1to7_extension/deliverable/` (READ-ONLY)
**Target PR:** `Foundation-0/math0` → `studies/block-square-arrangement/`
**Audit temp copy:** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local8_blocksquare/` (removed after audit)

---

## Check 1 — Integrity & Hygiene: PASS

- `sha256sum -c SHA256SUMS`: **13/13 OK** on both source and temp copy.
- Zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` artifacts.
- Zero `/home/` host paths in any shipped file.
- Zero secrets (password/token/key/credential patterns).
- Zero internal tracking tags (`LPI-`, `SOP-`, `LOCAL8`, `sprint_dec24`, `aletheia`, model/vendor/CLI names).
- File inventory matches SHA256SUMS exactly — no stray files.

## Check 2 — Lean 4.37.1 Fresh Build + Kernel Check: PASS

- `lake build --wfail`: **successful** (5 jobs, BlockSquare built in 1.4s).
- Import scan: only `import Init` — no `Mathlib` or external dependencies.
- Forbidden constructs scan (`axiom|sorry|unsafe|admit|implemented_by|extern|native_decide|sorryAx`): **zero hits**.
- All **84/84** named theorems verified axiom-free via `#print axioms` — every one reports "does not depend on any axioms."
- `leanchecker --fresh BlockSquare`: **exit 0** ("leanchecker --fresh returned 0").

## Check 3 — Python 3-Mode Determinism & AST Audit: PASS

- Both `cells.py` and `frontier.py` run under `-I -B`, `-I -O -B`, and `-I -B -W error`: **all 6 runs byte-identical** to `expected.txt`, RC=0.
- Independent AST audit: **stdlib-only imports**, **0 bare `assert`** statements, **0 float/complex literals**, **0 `float()` calls**.
- Cross-program check: `cells.py` and `frontier.py` produce **byte-identical stdout** (independent implementations agree).
- Output: `profiles decisions fits saved repairable 4845 82365 32179 2254 1671`, digest `903b68b3...181e32`.

## Check 4 — Independent Mathematical & Numerical Spot-Check: PASS

- **Formula** `s_min = ceil(sum_i ceil(2*sqrt(n_i)) / 2)` independently recomputed from scratch for 15 profiles — all match (e.g. `[2,2]→3`, `[3,5]→5`, `[12,20]→8`, `[1,4]→3`, `[3,3]→4`).
- **(3,5) on side 4:** `price(3)=4`, `price(5)=5`, sum=9, `ceil(9/2)=5 > 4`. Independent row/column-assignment brute-force confirms **does not fit**. Yet `sqrt(3/16)+sqrt(5/16) = (sqrt3+sqrt5)/4 ≈ 0.992 < 1` — area/probability alone would admit it; line constraints correctly block it.
- **(12,20) on side 8:** `price(12)=7`, `price(20)=9`, sum=16, `ceil(16/2)=8`. Independent brute-force confirms **fits**.
- **Cross-validation:** full grid enumeration, row/column-assignment search, and the closed-form formula all agree on 10 small-side test cases.
- **Tamper test:** perturbed decision (claiming `(3,5)` fits side 4) is correctly rejected by the oracle; perturbed profile `(3,5)→(3,4)` changes the minimum side (5→4); digest perturbation detected.

## Check 5 — Claim-to-Theorem & Scope Honesty Audit: PASS

- All backtick-quoted theorem names in README/FINDINGS/REPORT (`fits_iff`, `minimum`, `arrange`, `charge`, `digits_iff`, `envMass`, `eventually_iff`, `padBound`, `padCases`, `paintCount`, `save_iff`, `sharpUniform`, `smallSide`, `squareDescent`, `strictFour`) **exist** in `BlockSquare.lean`.
- Counts match exactly: **4,845 profiles / 82,365 decisions / 32,179 fit / 2,254 saved / 1,671 repairable** — prose claims match `expected.txt`.
- README claims "84 named theorems" — Lean source defines exactly 84.
- Novelty disclaimers are honest: FINDINGS.md labels the extension "**N2 candidate**" and states "**Priority in the wider literature remains unverified.**" REPORT.md scope statements are precise about what the result does and does not cover.

## Check 6 — External Prose Gate (apros): PASS

- `verify_apros_gate.py README.md --dupes --strict`: **PASS**, 0 failures, 0 warnings.
- `verify_apros_gate.py FINDINGS.md --dupes --strict`: **PASS**, 0 failures, 0 warnings.
- `verify_apros_gate.py REPORT.md --dupes --strict`: **PASS**, 0 failures, 0 warnings.

## Check 7 — Target PR Repo Readiness: PASS

- Target repo identified: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0` (remote: `https://github.com/Foundation-0/math0.git`).
- **No collision:** `studies/block-square-arrangement/` does not exist in the target repo.
- Git working tree is clean on branch `feat/bala-supercongruence-classification`.
- Deliverable file permissions are clean: scripts `rwxr-xr-x`, data files `rw-r--r--` — no world-writable or setuid files.
- No stray files outside SHA256SUMS + SHA256SUMS itself.

---

## Summary

| # | Check | Result |
|---|-------|--------|
| 1 | Integrity & Hygiene | PASS |
| 2 | Lean 4.37.1 Fresh Build + Kernel Check | PASS |
| 3 | Python 3-Mode Determinism & AST Audit | PASS |
| 4 | Independent Math/Numerical Spot-Check + Tamper Test | PASS |
| 5 | Claim-to-Theorem & Scope Honesty | PASS |
| 6 | External Prose Gate (apros) | PASS |
| 7 | Target PR Repo Readiness | PASS |

Temp copy at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local8_blocksquare/` has been **completely removed**.

**VERDICT: PASS (7/7)**
