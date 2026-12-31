# Blinded Independent Mathematical and Software-Verification Audit

You are performing a rigorous, adversarial, read-only audit of the standalone research bundle located in the current read-only snapshot directory.

## Scope and Rules
- Read all 9 files in the snapshot directory (`README.md`, `MANUSCRIPT.md`, primary verifier, independent oracle, mutation suite, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
- Do not modify any files inside the snapshot directory (it is read-only).
- Examine BOTH the mathematical proofs and every detail of the verification engineering.

## Audit Checklist
1. **Mathematical Soundness, Sharpness, and Attribution (P0 if flawed):**
   - Part I ($K_4^{(3)-}$-free 3-uniform hypergraphs — forbidding 3 edges on 4 vertices): re-derive the elementary finite upper bound $M \le \lfloor n^2(n-1)/18 \rfloor$ and limiting Turan density bound $\le 1/3$, checking every double-counting / Cauchy-Schwarz / link-graph / 4-vertex admissible-edge-set step, boundary values of $n$, and honest prior-art attribution (distinguishing classical elementary bounds from the exact Turan density problem for $K_4^{(3)-}$, e.g. Frankl-Furedi / Mubayi / Razborov / Falgas-Ravry-Vaughan context).
   - Part II ($C_5^{(3)}$-free 3-uniform hypergraphs — forbidding tight 5-cycle): re-derive the recursive $AAB$-type construction density $f(x) = \frac{3x(1-x)^2}{1 - x^3 - (1-x)^3}$ (or exact parametrization used in `MANUSCRIPT.md`), verify that it is strictly $C_5^{(3)}$-free (no tight 5-cycle can form across recursive parts), verify the exact algebraic optimum $2\sqrt{3} - 3$ attained at $x = (\sqrt{3} - 1)/2$ via exact rational / quadratic-field / Pell convergent algebra, and verify the attribution (Mubayi-Rödl / classical recursive lower bound context).
   - Check for any overclaim, hidden assumption, off-by-one, or mismatch between prose proofs and code checks.
2. **Independent Oracle and Exactness:**
   - Does `independent_oracle.py` recompute all core mathematical checks independently without sharing helper code or bypassing computation via hardcoded values?
   - Is all mathematical arithmetic strictly exact (`int` / `fractions.Fraction`, zero floats)?
3. **Verification Engineering and Hardening:**
   - Paired source-logic mutations: are semantic logic faults genuinely paired with the same mathematical error in both engines and rejected by live mathematical checks in pure-math mode (separate from certificate-tamper refusals)?
   - Dynamic crash accounting: does the mutation suite genuinely verify `crash_as_kill == 0` across all 6 exception classes at BOTH math stage and certificate stage, and fail if a crash is mistaken for a mathematical rejection?
   - Manifest, path, and temp-dir hygiene: binary CRLF rejection, digest-mismatch control, exact 9-file inventory, unresolved-component `os.lstat` walk on root/ancestors/files across all 4 entrypoints, pure-path `TMPDIR`/`TEMP`/`TMP` containment guard that NEVER writes inside `--root`, and guard independence.
   - Allowlist AST exactness scanner: check for direct bypasses (`float`/`complex`, `truediv`, `ast.Pow`/`pow`, `import fractions` re-exports like `fractions.math`, `json.loads` float parsing, `eval`/`exec`/`getattr`), and check whether any private-label denylist leaks internal fragments into public code.
   - Check exit-code/label separation (`MATH REJECT` vs `GUARD REJECT` vs `TIMEOUT`), `-O` parity coverage in child runs, 3-mode stdout parity, and read-only (`0444/0555`) cleanliness.
4. **Prose, Notation, and Consistency:**
   - Check consistency across `README.md`, `MANUSCRIPT.md`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, and all four Python scripts; verify all symbols are defined on first use and no host paths or internal labels appear.

## Required Output Format
End your report with a single machine-parseable verdict line in EXACTLY this format:
`VERDICT: <PASS|PASS_WITH_FIXES|FAIL> | P0:<int> | P1:<int> | P2:<int>`

Classify findings clearly under `## P0`, `## P1`, and `## P2`, citing exact file paths and line numbers for every finding.
