# Independent Blinded Audit — Exact Positive-Ray Dichotomy & Third-Order Linear Recurrence Bundle

You are an independent adversarial referee auditing the self-contained mathematical and verification bundle in the current working directory. You are running in read-only mode (no file writes, no shell execution if disabled). Inspect EVERY file in the bundle thoroughly.

## Audit Scope
1. **Mathematical rigor & completeness (`MANUSCRIPT.md` + `README.md`):**
   - Independently re-derive every algebraic reduction, identity, discriminant, block-matrix transformation, asymptotic normal form, orientation/determinant identity, and boundary/witness check claimed in the manuscript.
   - Check whether the stated hypotheses actually imply every claimed conclusion across all regimes (unbounded negative `Q`, `e = 0`, triple-root `e = -1, -2, -3`, double-root `e = -1, -2`, zero-limit boundary, orientation/sign-ratio conclusion), and verify that any errata or scope limits are stated explicitly and honestly without overclaiming.
   - Flag any hidden gaps, symbol clashes, missing hypotheses, unquoted prior claims, or unverified leaps.
2. **Verification & oracle independence (all `.py` files + `.json` certificates/receipts):**
   - Check whether the primary verifier and independent oracle genuinely verify the claimed identities from first principles using independent algorithms (zero self-comparisons of typed expressions, zero hardcoded passes, zero shared helpers, zero floating-point shortcuts or hidden float casts like `int ** negative`).
   - Check whether the mutation suite separates source-logic semantic mutants from certificate-tamper refusals cleanly, whether every semantic mutant genuinely breaks a meaningful step and is killed by BOTH primary and independent verifier, and whether crash controls (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, `OSError`, etc.) guarantee `crash_as_kill == 0`.
   - Check read-only & manifest integrity hygiene: binary manifest reading (rejecting CRLF tampering), symlinked `--root` refusal before `.resolve()`, `TMPDIR`-inside-root guard, unlisted file/dir/dangling-symlink rejection, Python version/platform requirements, and zero stale/stray tracking strings in public code or prose.
3. **Honest execution reporting:**
   - Clearly list which files you read, which checks you verified analytically vs statically, and what you could not execute without shell access.

## Required Output Format
Start your final response with this exact single header line:
`VERDICT: <PASS|PASS_WITH_FIXES|FAIL> | P0:<int> | P1:<int> | P2:<int>`
Followed by concise sections:
- `## Method and execution limits`
- `## P0` (mathematical errors, false theorems, vacuous/tautological verification, or broken guarantees; write `None.` if 0)
- `## P1` (material mathematical presentation/scope gaps, weak mutants, self-comparisons, or verifier/oracle defects)
- `## P2` (minor hygiene, portability, edge-case hardening, or notation polish)
