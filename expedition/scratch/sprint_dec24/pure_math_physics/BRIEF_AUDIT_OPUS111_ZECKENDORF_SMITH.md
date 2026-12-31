# Independent Blinded Mathematical & Verification Audit: Zeckendorf r-Family and DVR Smith Bounds

You are an independent mathematical referee conducting a read-only audit of a self-contained 9-file study located at:
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/zeckendorf_smith_audit_r1/`

## Audit Scope (Read-Only)
1. Inspect ALL 9 files in the read-only directory (README, MANUSCRIPT, both independent verification scripts, mutation/control harness, bundle verifier, certificates JSON, receipt JSON, and SHA-256 manifest).
2. Independently check every mathematical proof, scope boundary, and exact integer/rational claim in `MANUSCRIPT.md` (specifically: carry-free $r$-family Zeckendorf summand vs sum window bounds $2^{r-1} F_{n+4-2r}$ and prefix cutoffs; arbitrary-rank DVR Smith truncated-content determinant loss $\min(\delta, r h_r - \sum_{i=1}^r h_i)$ and the independent primitive frame hypothesis / rank-1 zero-cost condition).
3. Independently verify the two computation engines share zero logic/helpers, use exact `int`/`Fraction` arithmetic with zero float pathways (including `ast.Pow`, `pow`, `json.loads` float parsing, module re-exports, `os.stat` float attrs), and actually recompute their claims rather than trusting hardcoded constants.
4. Audit the paired source-logic mutations, certificate-tamper suite, stage-specific dynamic exception controls (confirming zero exceptions are misclassified as mathematical rejections and that the live self-check is genuine), path/symlink containment guards, manifest integrity controls, timeout handling, `-O` parity, and prose clarity/attribution.
5. Do NOT write or modify any files inside the read-only snapshot directory. Report your complete verdict cleanly in stdout with structured sections:
   - First line: `VERDICT: PASS` or `VERDICT: PASS_WITH_FIXES` or `VERDICT: FAIL` followed by `| P0:<n> | P1:<n> | P2:<n>`
   - Explicit severity-tagged list (`P0-*`, `P1-*`, `P2-*`) with exact file names, line numbers, mathematical or verification root causes, and concrete minimal fixes.
