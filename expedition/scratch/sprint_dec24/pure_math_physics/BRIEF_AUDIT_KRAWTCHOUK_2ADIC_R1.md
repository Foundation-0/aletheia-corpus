# Blinded Independent Mathematical and Software-Verification Audit

You are performing a rigorous, adversarial, read-only audit of the standalone research bundle located in the current read-only snapshot directory.

## Scope and Rules
- Read all 9 files in the snapshot directory (`README.md`, `MANUSCRIPT.md`, `verify_krawtchouk_2adic.py`, `independent_oracle.py`, `mutate_krawtchouk_2adic.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
- Do not modify any files inside the snapshot directory (it is read-only).
- Examine BOTH the mathematical proofs and every detail of the verification engineering.

## Audit Checklist
1. **Mathematical Soundness, Sharpness, and Attribution (P0 if flawed):**
   - Verify the Krawtchouk convention $K(A, B, k) = [x^k](1-x)^A(1+x)^B = \sum_{j=0}^k (-1)^j \binom{A}{j}\binom{B}{k-j}$ and the binomial identity $(1-x)^A(1+x)^B = (1+x)^n (1 - \frac{2x}{1+x})^A$ with $n = A + B$.
   - Re-derive the main exact 2-adic valuation theorem by hand: for $r = v_2(n) \ge 1$, $1 \le A \le k \le n$, $A < 2^r$, at least one of $A, k$ odd, and $\delta = 1 + v_2(A) + v_2(k) - r \ne 0$, verify that $v_2(K(A, B, k)) = v_2\binom{n}{k} + \min(0, \delta)$ and $K(A, B, k) \ne 0$.
   - Check EVERY boundary step carefully: Kummer's theorem for $v_2\binom{n-1}{j-1} = 0$ when $1 \le j \le A < 2^r$, the $j=2$ parity condition, the $j \ge 3$ inequality $j - 1 > v_2(j)$, the case where some $T_j = 0$ (e.g. $j > A$ or $j > k$), and the edge cases $A=1$, $k=n$, $k=A$, $\delta = 0$, both $A, k$ even, and $A \ge 2^r$.
   - Verify all sharpness / counterexample / boundary-zero witnesses, power-of-two specialization, and offset-7 zero witnesses (`K(2,47,21)=0`, `K(3,14,5)=0`), plus scope and attribution honesty (nothing overclaimed beyond what is proved and checked).
2. **Independent Oracle and Exactness:**
   - Does `independent_oracle.py` recompute all core mathematical claims independently without sharing helper code or bypassing computation via hardcoded certificate shortcuts?
   - Is all mathematical arithmetic strictly exact (`int` / `fractions.Fraction`, zero floats)?
3. **Verification Engineering and Hardening:**
   - Paired source-logic mutations: are semantic logic faults genuinely rejected by live mathematical checks in pure-math mode (strictly separate from certificate-tamper refusals)?
   - Dynamic crash accounting: does `mutate_krawtchouk_2adic.py` genuinely detect and fail on any runtime crash mistaken for a mathematical rejection (`crash_as_kill == 0`), across both math-stage and certificate-stage injections for all tested exception classes?
   - Manifest, path, and temp-dir hygiene: binary CRLF rejection, exact SHA-256 coverage of all 8 non-manifest files, unresolved-component `os.lstat` walk on root/ancestors/files across all entrypoints, pure-path `TMPDIR`/`TEMP`/`TMP` containment guard that NEVER writes inside `--root`, and guard independence.
   - Allowlist AST exactness scanner: check for direct bypasses (`float`/`complex`, `truediv`, `**` negative exponent, `getattr`/`eval`/`exec`, etc.) and verify live negative controls.
   - Check exit-code/label separation between mathematical failures and guard failures, 3-mode stdout parity (`-I -B`, `-I -O -B`, `-I -B -W error`), and read-only (`0444/0555`) cleanliness.
4. **Prose, Notation, and Consistency:**
   - Check consistency across `README.md`, `MANUSCRIPT.md`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, and all four Python scripts; check for any hardcoded claims misdescribed as regenerated, leaked host paths, or ambiguous notation.

## Required Output Format
End your report with a single machine-parseable verdict line in EXACTLY this format:
`VERDICT: <PASS|PASS_WITH_FIXES|FAIL> | P0:<int> | P1:<int> | P2:<int>`

Classify findings clearly under `## P0`, `## P1`, and `## P2`, citing exact file paths and line numbers for every finding.
