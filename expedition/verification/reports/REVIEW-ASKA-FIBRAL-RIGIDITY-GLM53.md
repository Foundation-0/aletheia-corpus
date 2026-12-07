# External Code/Test/R4 PR Review Report: `aska-physical/fibral-rigidity` (`HEAD 4202f7e7`)

- **Report ID:** `REVIEW-ASKA-FIBRAL-RIGIDITY-GLM53`
- **Date (UTC):** `2026-11-25T09:39Z`
- **Reviewer Provenance:** Zhipu **GLM 5.3** (`zai-glm-5-3` via Mistral Vibe CLI `3.1.4`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-fibral-rigidity-physical-fix` (`HEAD 4202f7e793196844b5aa1a3014f09e2565c4bc2c` vs `origin/main`, `5 files, +300/-7`)
- **Cross-Family Companion Review:** `REVIEW-ASKA-FIBRAL-RIGIDITY-GROK47.md` (`REQUEST_CHANGES`) — **INDEPENDENTLY CORROBORATES THE SAME `2,346 -> 2,225.54 MPa` & `4,209 -> 4,230.25 MPa` README/TEST PARITY DEFECT**
- **Verdict:** **`REQUEST_CHANGES`**

---

# Read-only review — `aska-physical/fibral-rigidity` @ `4202f7e7` vs `origin/main`

## VERDICT: REQUEST_CHANGES

One blocking certificate-parity defect (a README figure the certificate does not support) plus verification items that were scheduled but not executed before this review was cut short. Every check that actually executed was green, and the added mechanics are physically sound. Line numbers below are derived from exact hunk arithmetic on the read diff (and the new test file's position in it).

## Evidence ledger (what actually ran)

| Item | Result |
|---|---|
| HEAD | `4202f7e793196844b5aa1a3014f09e2565c4bc2c` — matches requested |
| `git status --porcelain` before runs | Empty (clean) |
| Diff stat | 5 files, +300/−7 — matches stated scope exactly |
| Full diff read | All 5 files, end to end |
| `verify.py` under `-I -B` | rc=0, single line: `[PASS] Symbolic (n=2..7), Numerical (60 cases, discrepancy within 1e-9), CFRP (5 grades), Controls (8/8): OK` |
| `-I -O -B`, `-I -B -W error`, both test files (all modes), `strict_finite_min` runtime probes, final post-run `git status` | **Not executed** — final call was interrupted before producing output; static conclusions below stand, runtime confirmation does not |

`PYTHONDONTWRITEBYTECODE=1` and `-B` were enforced on the one run that executed; `verify.py` was invoked in read mode only; `--write` was never invoked; no files were ever created, edited, or deleted.

## Blocking finding — README/certificate parity

- **README.md:28** claims K13D2U is kink-capped at 350 MPa "(effective gain 1.0×, **vs. 2,346 MPa tensile**)". The certificate of record stores `"sigma_tensile_CFRP_Vf60_MPa": 2225.54` for K13D2U (results/certificate.json:163–184, tensile at ~:183). 2,346 = 0.60 × 3,910 (an external datasheet fiber strength), not the repo's own computed Vf60 value, which back-derives from ~3,709 MPa fiber data. In a repository whose headline rows are labelled `VERIFIED` against the certificate, this is exactly the parity class the review is meant to catch.
- Same stale figure in **tests/test_physical_hardening.py:6** (docstring); and **:51** says T1100G tensile "4,209 MPa" vs the certificate's 4,230.25. 
- Fix: quote certificate numbers (2,225.54; 4,230.25) in all three places, or explicitly recast 2,346 as external datasheet context rather than a repo-verified value. Nothing downstream depends on these prose numbers (the test's ratio checks use the certificate values, tests/test_physical_hardening.py:39–40, 53–54).

## Code audit of the additions (static, from the full diff)

- **`strict_finite_min` — verify.py:91–99.** Every argument, including the first, is forced through `strict_finite` inside the loop and at initialization; empty calls rejected by `require`; winner updated only on strict `<`. A NaN or ±Inf at any position raises; it cannot be silently dropped the way builtin `min` does. Structurally immune to the NaN pitfall. Bool rejection rests on `strict_finite` (the pre-existing gate shared with `strict_finite_max`); the new tests assert `CheckFailure` for `True`, 0, −1, NaN, ±Inf at tests/test_physical_hardening.py:70–77, but those probes did not execute in this session.
- **`evaluate_tubular_compressive_limit` — verify.py:793–876.** Input gating on every parameter plus range requires (η<1, ν12<0.5, ν12·ν21<1). The η=0 branch uses a finite `1.0e12` shell sentinel — deliberate, since `strict_finite_min` would reject `math.inf`. Mode dispatch (verify.py:~851–857) compares the allowable for exact equality against the cap constants; safe today because `strict_finite_min` returns one of its inputs verbatim, but fragile if interpolated minima ever appear — worth a comment (nit).
- **No bare `assert` anywhere in the diff** — all validation is `require(...)` → `CheckFailure`, so nothing added is elidable under `-O`. No raw builtin `min`/`max` calls introduced; `strict_finite_min` carries both new minimums. The AST hygiene test would enforce this going forward (tests/test_physical_hardening.py:79–88) — not executed here.
- **Benchmark integration — verify.py:947–951, 958, 970–983.** Per-fiber kink lookup with fallback `strict_finite_min(σ_tensile, 1100)`; envelope keys emitted match the certificate byte-for-byte in name, rounding (6/2/4 dp), and value. Must-fail control #8 at verify.py:1050–1059 (record ~:1069–1074) verifies both caps jointly; certificate shows `rejected: true`, `k13_eta099_sp8007_shell_MPa: 226.68` (results/certificate.json:253–258).

## Physics audit (independently recomputed by hand)

- Solid rod r_g = r/2 correct; Euler transition r/L = (2K/π)√(σ/E) at K=1 correct.
- Equal-area tube gain (1+η²)/(1−η²) is exact: I_hollow/I_solid = (1−η⁴)/(1−η²)².
- SP-8007 knockdown γ = 1 − 0.901(1 − e^(−√(R/t)/16)) matches the SP-8007 empirical curve; R/t = (1+η)/(2(1−η)) gives 99.5 at η=0.99 exactly as the test docstring states.
- Hand-recomputed: γ(0.80) = 0.8881 (certificate: 0.888123, all five grades); K13D2U η=0.99 shell = 226.7 MPa (certificate 226.68, README "227", mode SP-8007, < σ_kink=350 — all consistent).
- Orthotropic shell σ = √(E1·E2)(t/R)/√(3(1−ν12ν21)) with ν21 = ν12·E2/E1 (reciprocity correct) is a recognized first-term orthotropic cylinder formula.
- Internal consistency: K13D2U `solid_rod_critical_rho_bar_compressive` 0.001154 = 0.007335 × (350/2225.54) exactly; hard-coded E1 values (562.4, 195.8 GPa) match Vf=0.60 ROM of the datasheet moduli; E1_CFRP_Vf60 values.
- All five fibers at ρ̄=5%: kink-governed, effective gain exactly 1.0; caps 1200/1470/1500/750/350 strictly below the per-fiber tensile values.

## Certificate & tests parity

- results/certificate.json is purely additive (+71): every pre-existing value is bit-stable (e.g., `solid_rod_critical_rho_bar` 0.028449/0.039491/0.040048/0.013799/0.007335 unchanged); all −7 deletions are comma-structural. Control count moved 7→8, and the executed verify run printed `Controls (8/8): OK`, matching.
- tests/test_verify_nan_zoneb.py:698–701 correctly replaces the hardcoded "7/7" with a count derived from the disk certificate while keeping the byte-identity `--write` check — necessary and sound for the 7→8 transition.

## Verdict rationale

REQUEST_CHANGES. Two things before merge:

1. Align README.md:28 and tests/test_physical_hardening.py:6,51 with the certificate numbers (2,225.54 / 4,230.25) or explicitly mark 2,346 as external datasheet context.
2. Re-run the interrupted matrix — `verify.py` and both test files under `-I -B`, `-I -O -B`, `-I -B -W error` — plus a final `git status --porcelain`. The only executed configuration (`verify.py -I -B`) passed cleanly with 8/8 controls; the added code contains no `-O`-elidable gates and no unguarded NaN paths by static inspection, so there is no indication of a failure, but this session cannot attest to it.

Physics, test design, certificate construction, and read-only hygiene of everything that executed: no other concerns beyond the nits noted (1e12 sentinel magic number; equality-based mode dispatch; sympy stub at tests/test_physical_hardening.py:26–27 masking a missing dependency).
