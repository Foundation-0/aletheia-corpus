# Independent Blinded Mathematical & Verification Audit: Quadratic Beta-Map Smith Factors and Golden Conductor Laws

You are an independent mathematical referee conducting a read-only audit of a self-contained 9-file study located at:
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/quadratic_beta_audit_r1/`

## Audit Scope (Read-Only)
1. Inspect ALL 9 files in the read-only directory (README, MANUSCRIPT, both independent verification scripts, mutation/control harness, bundle verifier, certificates JSON, receipt JSON, and SHA-256 manifest).
2. Independently verify every mathematical proof, hypothesis, scope boundary, and exact integer/rational claim in `MANUSCRIPT.md`:
   - The general quadratic $\beta$-map periodic fixed-point / Smith-factor law `#Fix(n, q) = gcd(q, g) * gcd(q, D / g)` over the quadratic denominator lattice $q^{-1}\mathbb{Z}[\beta] \cap [0,1)$ and its relation to classical natural-extension theory (Schmidt 1980) and greedy metallic clocks.
   - The exact $\varphi$ conductor penalty formula $d \cdot f / \gcd(f, F_{hd}/q)$ across all 1,089 verified conductor cases (check every divisibility condition, edge case, and proof step!).
3. Independently verify the two computation engines share zero logic/helpers, use 100% exact `int`/`Fraction` arithmetic with zero float pathways (including `ast.Pow`, `pow`, `json.loads` float parsing, module re-exports, `os.stat` float attrs), and compute every claimed count from first principles rather than trusting hardcoded constants.
4. Audit the paired source-logic mutations, certificate-tamper suite, stage-specific dynamic exception controls (confirming `crash_as_kill == 0` and genuine live self-check), path/symlink containment guards, manifest integrity controls, timeout handling, `-O` parity, and prose clarity/attribution (ensuring zero overclaiming).
5. Do NOT write or modify any files inside the read-only snapshot directory. Report your complete verdict cleanly in stdout:
   - First line: `VERDICT: PASS` or `VERDICT: PASS_WITH_FIXES` or `VERDICT: FAIL` followed by `| P0:<n> | P1:<n> | P2:<n>`
   - Explicit severity-tagged list (`P0-*`, `P1-*`, `P2-*`) with exact file names, line numbers, mathematical or verification root causes, and concrete minimal fixes.
