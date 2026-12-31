# Independent Pure-Mathematics Referee Review: Sealed Study Bundle

You are an independent pure mathematician refereeing a 9-file sealed study bundle in the current read-only directory:
`README.md`, `MANUSCRIPT.md`, `verify_frobenius_kdv.py`, `independent_oracle.py`, `mutate_frobenius_kdv.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`.

Read every file carefully and return a strict, evidence-backed referee report starting with a single-line header:
`VERDICT: PASS | PASS_WITH_FIXES | REJECT | P0: <n> | P1: <n> | P2: <n>`

Check all four technical axes:
1. **Mathematical Soundness (`MANUSCRIPT.md` + `README.md` + `CERTIFICATES.json`):**
   - Audit **Theorem I (Frobenius Chain-Ring Defect):** optimal signed rank-test defect over a twisted finite-length Frobenius chain-ring quotient equals the sum of the largest $r$ cyclic lengths of the twisted quotient, including order-three Frobenius and length-three defect witnesses.
   - Audit **Theorem II (Sharp Moving-Legs Iterate Cutoff):** endpoint regularity and positive height have sharp iterate cutoff $L+1$ (including periodic wrap-around and rank-two DVR transport with multiplicity three).
   - Audit **Theorem III (Integral KdV Darboux Cusp Modular Kernel):** in order $m \ge 2$ on the cusp $P^2 = L^3$, the kernel modulo every integer $N \ge 1$ has exact coefficient generator $N / \gcd(N, m(m-2)!)$, including mixed composite moduli.
   - Audit all referenced structural obstructions, quantifier scopes, weight-gap / dimension-gloss claims, and literature citations; flag any unsupported claim, hidden assumption, or scope slip.
2. **Exact Arithmetic & Zero-Shared-Code Independence (`verify_frobenius_kdv.py` vs. `independent_oracle.py`):**
   - Verify 100% exact `int` / `Fraction` arithmetic (zero floats, zero `ast.Pow`/`pow`, zero `import fractions`, strict `parse_float` rejection).
   - Verify EVERY certificate field claimed as independently recomputed is genuinely derived from first principles in BOTH engines via distinct exact algorithms (zero typed lookup tables masquerading as derivations!).
3. **Mutation, Crash-Accounting & Fail-Closed Harness (`mutate_frobenius_kdv.py` + `verify_bundle.py`):**
   - Verify EVERY paired semantic mutant genuinely breaks a real mathematical derivation and is rejected without crash credit (`crash_as_kill == 0` across math & cert stages + live intentionally-wrong-scorer self-check).
   - Verify the live descendant-sleeper PID-death timeout-reaping control (`start_new_session`, `os.killpg`, grandchild death verified without leaving orphans), unresolved-component `os.lstat` path walk across all 4 entrypoints, pure-path `TMPDIR`/`TEMP`/`TMP` guard, real `-O` parity, binary CRLF & digest-mismatch manifest controls, and real measured timings in `BUNDLE_RECEIPT.json`.
4. **Prose, Reproducibility & Hygiene:**
   - Check clarity, local-link & standalone-command accuracy, internal consistency across all 9 files, and zero leak of internal identifiers or host paths.
   - Classify every finding as `P0` (unsound theorem/proof or broken integrity), `P1` (material verification/harness/derivation gap or factual error), or `P2` (minor tightening or prose polish), with exact `file:line` citations and concrete fixes!
