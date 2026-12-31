# Independent Pure-Mathematics Referee Review: Sealed Study Bundle (`binary_and_ternary_witt_carry_thresholds`)

You are an independent pure mathematician refereeing a 9-file sealed study bundle in the current read-only directory:
`README.md`, `MANUSCRIPT.md`, `verify_witt_carry.py`, `independent_oracle.py`, `mutate_witt_carry.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`.

CRITICAL READING RULE: Read EVERY file in slices of AT MOST 450 lines so ZERO lines are truncated! Check every proof step and every code path across all 9 files!

Return a strict, evidence-backed referee report starting with a single-line header:
`VERDICT: PASS | PASS_WITH_FIXES | REJECT | P0: <n> | P1: <n> | P2: <n>`

Check all four technical axes:
1. **Mathematical Soundness (`MANUSCRIPT.md` + `README.md` + `CERTIFICATES.json`):**
   - Audit the **Unrestricted Binary Witt Carry Lower Bound $16 \le L_2^* \le 28$**, including the complete $L \le 15$ shape-exhaustion table over every mode-dimension triple $(d_1, d_2, d_3)$ and pair-rank configuration, the exhaustive simultaneous mod-4 lift cover for `(4,5)` and `(5,5)` pair ranks $\ge 11$, the soundness of any `iso(5)` over-counting/under-reduction, and the explicit `28`-term binary witness.
   - Audit the **All-Length Zero-Carry Theorem for Two 4D Binary Modes (`4 × 4 × k`)**: check that zero Witt carry truly holds at EVERY length $L$ and arbitrary third dimension $k$ without hidden dimension caps.
   - Audit the **Simultaneous Order-5 Action on the Binary 5-Cube (Exact Minimum `36`)**: verify the averaging argument, complete invariant-form search, and explicit `36`-term witness.
   - Audit the **Unrestricted Ternary Witt Carry Bound $12 \le L_3^* \le 32$ & Exact Plane-Diagonal Minimum `32`**: verify the exact mod-9 vs mod-3 Witt carry criterion, shape exhaustion through $L \le 11$, and diagonal minimum `32`.
   - Flag any unsupported claim, quantifier slip, hidden external dependency, or inaccurate citation.
2. **Exact Arithmetic & Zero-Shared-Code Independence (`verify_witt_carry.py` vs. `independent_oracle.py`):**
   - Verify 100% exact `int` / `Fraction` arithmetic (zero floats, zero `ast.Pow`/`pow`, zero `import fractions`, strict `parse_float` rejection).
   - Verify EVERY certificate field claimed as independently recomputed is genuinely derived from first principles in BOTH engines via distinct exact algorithms (ZERO typed lookup constants masquerading as derivations, ZERO tautological checks, ZERO re-evaluating primary outputs!).
3. **Mutation, Crash-Accounting & Fail-Closed Harness (`mutate_witt_carry.py` + `verify_bundle.py`):**
   - Verify EVERY paired semantic mutant genuinely breaks an upstream mathematical derivation covering headline theorem fields (ZERO bookkeeping-only mutants!) and is rejected without crash credit (`crash_as_kill == 0` across math & cert stages + live intentionally-wrong-scorer self-check).
   - Verify real process-group timeout reaping (`pthread_sigmask`, `start_new_session`, `SIGTERM`-then-`SIGKILL` via `os.killpg`, live descendant-sleeper PID-death verification without orphans, inner deadline < outer deadline, wired into actual runners!), unresolved-component `os.lstat` path walk across all 4 entrypoints, pure-path `TMPDIR`/`TEMP`/`TMP` guard, real `-O` parity, binary CRLF & digest-mismatch manifest controls, and real measured timings in `BUNDLE_RECEIPT.json`.
4. **Prose, Reproducibility & Hygiene:**
   - Check clarity, local-link & standalone-command accuracy, internal consistency across all 9 files, and zero leak of internal identifiers or host paths.
   - Classify every finding as `P0` (unsound theorem/proof or broken integrity), `P1` (material verification/harness/derivation gap or factual error), or `P2` (minor tightening or prose polish), with exact `file:line` citations and concrete fixes!
