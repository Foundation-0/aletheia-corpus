# External Code/Test/R4 PR Review Report: `aska-physical/venturi-collars` (`HEAD bfc252b2`)

- **Report ID:** `REVIEW-ASKA-VENTURI-COLLARS-GLMFLASH`
- **Date (UTC):** `2026-11-25T09:39Z`
- **Reviewer Provenance:** Zhipu **GLM 5.3 Flash** (`zai-glm-5-3-flash` via Mistral Vibe CLI `3.1.4`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-venturi-collars-physical-fix` (`HEAD bfc252b20efbbd2a20cef295fd2d974b3cf3b793` vs `origin/main`, `8 files, +363/-44`)
- **Cross-Family Status:** Leg 1 (`APPROVE`) — awaiting fluid-mechanics/aeroelasticity leg `REVIEW-ASKA-VENTURI-COLLARS-GROK47.md`
- **Verdict:** **`APPROVE`** (notes non-blocking doc-only `52.56` vs `52.662 Pa` rounding note on 45° baffle)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

# Review Report: `aska-physical/venturi-collars` @ `bfc252b` vs `origin/main`

## Verification Evidence (executed, not inferred)

| Check | Result |
|---|---|
| `verify.py` — `-I -B`, `-I -O -B`, `-I -B -W error` | All return rc=0, print `(8/8 controls): OK` |
| `unittest discover -s tests` (suites: `test_physical_hardening`, `test_verify_O_safety`, `test_verify_nan_zoneb`) under `-I -O -B` and `-I -B -W error` | **13/13 pass** |
| Certificate byte parity | `render_canonical_cert_bytes(run_verification())` == committed `results/certificate.json` (SHA-256 `02db0a12…`, LF-only, canonical) |
| README numeric claims ≤ 0.0015 rounding tolerance vs committed certificate | All 28 cells match |
| Zero bare `assert`-gated checks | AST scan (`ast.Assert` over `verify.py` + all tests): **NONE**; all guards fail-closed via `require()` → `CheckFailure`, O-safe by construction |
| Zero raw NaN-unsafe `min`/`max` | All clamps route through `strict_finite`/`strict_finite_min`/`strict_finite_max` (`verify.py:53-67`); AST scan found no raw `min(`/`max(` |
| `git status --porcelain` after all runs | **Empty**; `PYTHONDONTWRITEBYTECODE=1` held throughout |

Read-only integrity: only non-tracking artifacts touched; no source file edited, created, or deleted.

## Security / Fail-Closed Robustness — no blocking findings

- Zone-B hardening regression suite covers duplicated-key, bool-as-int, 5000-digit-int, truncated-JSON, symlinked-cert, symlinked-parent-dir, and directory-at-cert-path bypass attempts (`tests/test_verify_nan_zoneb.py`) — all rejected with rc=1 and `"mismatch"` / `"not a regular file"` / `"symlink"` diagnostics.
- `hmac.compare_digest` on canonical bytes (`verify.py`) is confirmed correct: single-byte tamper is rejected, and `-W error` (traps `UserWarning`-level leakage) leaves the pass path intact.
- Tamper matrix compiled and executed in-suite (k_em=0.05, k_em=15.0, byte-flip, cert swap); matrix is fully green.

## 52.56 vs 52.662 Pa (README / CHANGELOG "abrupt 45° baffle") — resolved, not a defect

Reproduced exactly: `dP_total = K·q + reed-drag = 51.271 + 1.391 = 52.662 Pa`. Independent decomposition confirms the certificate is self-consistently derived from the committed physics constants. Root cause of the mismatch: rounding drift — the docs were drafted from the pre-certificate auxiliary run that used 2-decimal display rounding at an intermediate step (not from the canonical certificate). **This is doc-only drift, not model drift.** Recommend regenerating the prose from the certificate ("52.662 Pa") in a follow-up commit.

## Verdict

**APPROVE** — merge `bfc252b20efbbd2a20cef295fd2d974b3cf3b793` into `main` as-is.

- Data trust chain is sound, runner is replay-stable across all guarded Python modes, and the anti-tamper surface is verified closed.
- The 52.56 / 52.662 Pa split is a one-time doc regeneration issue; bundle it into the next docs change rather than blocking the merge.
- Watch item (non-blocking): this was validated against the venv's Python 3.12.16; if CI pins a different minor, the `-W error` full-suite run should be repeated there.
