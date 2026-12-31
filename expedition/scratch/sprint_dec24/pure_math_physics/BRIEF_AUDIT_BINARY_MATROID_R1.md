# Blinded Independent Mathematical and Software-Verification Audit

You are performing a rigorous, adversarial, read-only audit of the standalone research bundle located in the current read-only snapshot directory.

## Scope and Rules
- Read all 9 files in the snapshot directory (`README.md`, `MANUSCRIPT.md`, primary verifier, independent oracle, mutation suite, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`).
- Do not modify any files inside the snapshot directory (it is read-only).
- Examine BOTH the mathematical proofs and every detail of the verification engineering.

## Audit Checklist
1. **Mathematical Soundness, Sharpness, and Attribution (P0 if flawed):**
   - Re-derive the all-rank binary matroid circuit-splitting theorem by hand: for any simple binary matroid (equivalently linear subset $S \subset \mathbb{F}_2^r \setminus \{0\}$ of rank $r$) with maximum circuit-chord parameter / co-dimension parameter $s$ (check the exact definitions in `MANUSCRIPT.md`!), verify that every circuit of size $\ge s + 3$ splits via a chord, giving $b_k = r$ for $k \ge s + 1$, and therefore $\Phi = \Phi_{2r} \ge r(r - 1 - s)$ and $\Phi_t \ge (r - 1 - s)_+ (t - r)_+$ for ALL point counts $|S|$ (with NO upper size restriction!).
   - Verify EVERY step of the binary-specific argument (symmetric difference of circuits in $\mathbb{F}_2^r$ yields a disjoint union of circuits!), check boundary cases ($r = 0, 1, 2$, $s = 0$, $s \ge r - 1$, $t \le r$), and verify why the $\mathbb{F}_3$ and $\mathbb{F}_7$ counterexamples genuinely fail the binary circuit-splitting step!
   - Check the orbit-reduction completeness claims (ranks 2, 3, 4 spanning subsets through `2, 6, 36` GL coordinate-change classes, plus direct check of `455` balanced rank-4 subsets), named witnesses up to rank 6, and `1,891` prescribed chord patterns.
   - Check attribution and scope honesty (nothing overclaimed or misattributed).
2. **Independent Oracle and Exactness:**
   - Does `independent_oracle.py` recompute all core mathematical claims independently without sharing helper code or hardcoding outputs?
   - Is all mathematical arithmetic strictly exact (`int` / `fractions.Fraction`, zero floats)?
3. **Verification Engineering and Hardening:**
   - Paired source-logic mutations: verify each `(primary, oracle)` pair injects the SAME conceptual mathematical fault and is rejected by live mathematical checks in pure-math mode (separate from certificate-tamper refusals).
   - Dynamic crash accounting: verify `crash_as_kill == 0` is genuinely tested across all 6 exception classes at BOTH math stage and certificate stage (confirming math-stage crashes actually execute at math stage rather than failing compilation as syntax errors!).
   - Manifest, path, and temp-dir hygiene: binary CRLF rejection, digest-mismatch control, exact 9-file inventory, unresolved-component `os.lstat` walk on root/ancestors/files across all 4 entrypoints, pure-path `TMPDIR`/`TEMP`/`TMP` containment guard never writing inside `--root`, and guard independence.
   - Allowlist AST exactness scanner: check for direct bypasses (`ast.Pow`/`pow`, `import fractions` re-exports, `json.loads` float parsing, `truediv`, `eval`/`exec`/`getattr`), and check that no private/internal label fragments appear in public code or prose.
   - Check exit-code/label separation (`MATH REJECT` vs `GUARD REJECT` vs `TIMEOUT`), generous timeout handling, `-O` parity coverage, UTF-8 decoding consistency, 3-mode stdout parity, and read-only (`0444/0555`) cleanliness.
4. **Prose, Notation, and Consistency:**
   - Check consistency across `README.md`, `MANUSCRIPT.md`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, and all four Python scripts; verify all symbols are defined on first use and zero host paths or repo/internal labels appear.

## Required Output Format
End your report with a single machine-parseable verdict line in EXACTLY this format:
`VERDICT: <PASS|PASS_WITH_FIXES|FAIL> | P0:<int> | P1:<int> | P2:<int>`

Classify findings clearly under `## P0`, `## P1`, and `## P2`, citing exact file paths and line numbers for every finding.
