# Blinded Independent Mathematical and Software-Verification Audit

You are performing a rigorous, adversarial, read-only audit of the standalone research bundle located in the current read-only snapshot directory.

## Scope and Rules
- Read all 9 files in the snapshot directory (`README.md`, `MANUSCRIPT.md`, `verify_weil_purity_hankel.py`, `independent_oracle.py`, `mutate_weil_purity_hankel.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
- Do not modify any files inside the snapshot directory (it is read-only).
- Examine BOTH the mathematical proofs and every detail of the verification engineering.

## Audit Checklist
1. **Mathematical Soundness, Sharpness, and Attribution (P0 if flawed):**
   - Re-derive by hand the palindromic reduction $P(X) = X^g Q(X + q/X)$ for monic real degree-$2g$ $q$-palindromic $P(X) = X^{2g} P(q/X)/q^g$ ($q > 0$), checking that $|z| = \sqrt{q}$ for all complex roots $z$ of $P$ iff all roots $y$ of $Q$ are real and satisfy $y^2 \le 4q$.
   - Check the exact binomial/Newton trace relation between power sums $s_m$ of $P$ and power sums $u_m$ of $Q$ (specifically the $1/2$ symmetry factor, $m=0$, negative-index reflection $s_{-k} = q^{-k} s_k$, and whether $s_1, \dots, s_g$ uniquely determine $P$, $Q$, and $u_0, \dots, u_{2g}$).
   - Re-derive the Dual Hankel PSD characterization ($H^{(0)}_{ij} = u_{i+j}$ and $H^{(1)}_{ij} = 4q\, u_{i+j} - u_{i+j+2}$) in BOTH directions, especially handling repeated roots (singular PSD inertia!) and boundary roots $y = \pm 2\sqrt{q}$ ($z = \pm \sqrt{q}$).
   - Verify the sharpness / minimality of $g$ power traces across genera $g = 1, 2, 3, 4, 5$ and general $g$ (including genus $g=1$ nuance where real-escape vs non-real pair behaves differently!), AND verify the 165 smooth curve models (including 162 monic square-free quintics over $\mathbb{F}_3$ and their Frobenius traces/zeta polynomials).
   - Check attribution and scope honesty (Hermite quadratic forms, Chebyshev/palindromic reduction, Frobenius trace framing; zero overclaims or ungrounded citations).
2. **Independent Oracle and Exactness:**
   - Does `independent_oracle.py` recompute all core mathematical checks independently (e.g. companion-matrix traces, characteristic polynomial / Descartes sign check, square-free Sturm root count) without sharing helper code or hardcoding answers?
   - Is all mathematical arithmetic strictly exact (`int` / `fractions.Fraction`, zero floats)?
3. **Verification Engineering and Hardening:**
   - Paired source-logic mutations: verify each `(primary, oracle)` pair injects the SAME conceptual mathematical error and is rejected by live mathematical checks in pure-math mode (separate from certificate-tamper refusals).
   - Dynamic crash accounting: verify `crash_as_kill == 0` across all 6 exception classes at BOTH math stage and certificate stage, confirm math-stage crashes actually reach math execution (not compile-time syntax failures), and check the live self-test of `crash_as_kill`.
   - Manifest, path, and temp-dir hygiene: binary CRLF rejection, digest-mismatch control, exact 9-file inventory, unresolved-component `os.lstat` walk on root/ancestors/files across all 4 entrypoints, pure-path `TMPDIR`/`TEMP`/`TMP` containment guard that NEVER writes inside `--root`, and guard independence.
   - Allowlist AST exactness scanner: check for direct bypasses (`ast.Pow`/`pow`, `import fractions` re-exports, `json.loads` float parsing, `truediv`, `eval`/`exec`/`getattr`), and check that no private/internal label fragments or repo names appear in public code or prose.
   - Check exit-code/label separation (`MATH-REJECT` vs `GUARD-REJECT` vs `TIMEOUT`), generous timeout handling, `-O` parity coverage, UTF-8 decoding consistency, 3-mode stdout parity, and read-only (`0444/0555`) cleanliness.
4. **Prose, Notation, and Consistency:**
   - Check consistency across `README.md`, `MANUSCRIPT.md`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, and all four Python scripts; verify all symbols are defined on first use and zero host paths or internal labels appear.

## Required Output Format
End your report with a single machine-parseable verdict line in EXACTLY this format:
`VERDICT: <PASS|PASS_WITH_FIXES|FAIL> | P0:<int> | P1:<int> | P2:<int>`

Classify findings clearly under `## P0`, `## P1`, and `## P2`, citing exact file paths and line numbers for every finding.
