# Independent Mathematical-Physics Referee Review: Sealed Study Bundle

You are an independent referee reviewing a 9-file sealed mathematical-physics study bundle in the current read-only directory:
`README.md`, `MANUSCRIPT.md`, `verify_pv_kk_audit.py`, `independent_oracle.py`, `mutate_pv_kk_audit.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`.

Read every file carefully and return a strict, evidence-backed referee report starting with a single-line header:
`VERDICT: PASS | PASS_WITH_FIXES | REJECT | P0: <n> | P1: <n> | P2: <n>`

Check all six technical axes:
1. **Mathematical & Physical Soundness (`MANUSCRIPT.md` + `README.md` + `CERTIFICATES.json`):**
   - Check the exact Polarizable-Vacuum vs. General Relativity equal-areal-radius redshift split through $O(U^6)$, shared isotropic radial light-speed split through $O(u^4)$, exact photon sphere / critical impact parameter, all-orders deflection series $\hat{\alpha}_{\mathrm{PV}}(b)$ (1PN/2PN/3PN), and stress-energy / phantom-source diagnostic.
   - Check the 6D Einstein-frame cubic moduli potential $V(x) = a x - b x^2 + c x^3$, the exact `iff` metastable positive de Sitter window, the exact barrier height $\frac{5\sqrt{5}-11}{32}\frac{b^2}{c}$ in $\mathbb{Q}(\sqrt{5})$ and its exact parameter location, and the Casimir-sign obstruction.
   - Check the $d=6$ Weyl-Heisenberg SIC-POVM / Welch bound exact algebraic verification, the finite-field splits mod 181, the icosahedral hub & mod-13 graph connectivity checks, and the thermodynamic Second-Law / Landauer / Carnot-EM ledger bounds.
   - Flag any unsupported claim, overstatement, misattribution, or inaccurate historical/literature citation.
2. **Exact Arithmetic & Zero-Shared-Code Independence (`verify_pv_kk_audit.py` vs. `independent_oracle.py`):**
   - Verify 100% exact `int` / `Fraction` arithmetic (no floating-point leakage, no `ast.Pow`/`pow`, no `import fractions`, strict `parse_float` rejection in JSON).
   - Verify genuine algorithmic independence between the primary verifier and the independent oracle (no tautological formula copying).
3. **Mutation, Crash-Accounting & Fail-Closed Harness (`mutate_pv_kk_audit.py` + `verify_bundle.py`):**
   - Verify paired semantic mutations are genuinely math-breaking and rejected without crash credit (`crash_as_kill == 0` across both math and cert stages, plus live fail-closed self-check).
   - Verify process-group timeout reaping (`start_new_session` / `os.killpg` + descendant sleeper control), unresolved-component `os.lstat` path walk across all 4 entrypoints, pure-path `TMPDIR`/`TEMP`/`TMP` guard, real `-O` parity, binary CRLF & digest-mismatch manifest controls, and real measured timings in `BUNDLE_RECEIPT.json`.
4. **Prose, Reproducibility & Hygiene:**
   - Check clarity, precision, internal consistency between `README.md`, `MANUSCRIPT.md`, `CERTIFICATES.json`, and `BUNDLE_RECEIPT.json`.
   - Classify every finding as `P0` (unsound theorem/formula or broken integrity), `P1` (material verification/harness gap or factual/citation error), or `P2` (minor tightening, edge-case hardening, or prose polish), giving exact `file:line` references and concrete fixes!
