# Independent Pure-Mathematics Referee Review: Sealed Study Bundle

You are an independent pure mathematician refereeing a 9-file sealed study bundle in the current read-only directory:
`README.md`, `MANUSCRIPT.md`, `verify_f3_coxeter_mark.py`, `independent_oracle.py`, `mutate_f3_coxeter_mark.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`.

Read every file carefully and return a strict, evidence-backed referee report starting with a single-line header:
`VERDICT: PASS | PASS_WITH_FIXES | REJECT | P0: <n> | P1: <n> | P2: <n>`

Check all four technical axes:
1. **Mathematical Soundness (`MANUSCRIPT.md` + `README.md` + `CERTIFICATES.json`):**
   - Audit the Signed $\mathbb{F}_3$ Coxeter-Mark & Connecting-Rank Duality Theorem: $H^1(S_j, M_j) = \langle \mathrm{mark} \rangle$ for $3 \mid j$ ($j \in \{6, 9, 12\}$) vs $0$ for $3 \nmid j$; dual filtrations with $\mathrm{Sp}(U)$ minus-multiplier ($\dim U \ge 4$) and sign-reversal duality $E = D[::-1]$; cycle-eigendimension formula $(o+h-2, h)$ with the $(3,3)$ control $(2,0)$; $\mathrm{Sp}(U)$-perfectness via $t_{x+y} t_{x-y} = t_x^2 t_y^2$.
   - Audit the Nine-Node Equivariant Signed-Margin Grid Theorem, paying special attention to the coupled row/column subgroup orbit-size proof, the $x^3=t$ inertia counterexample, and the ground-field torus-duality scoping.
   - Flag any unsupported claim, quantifier slip, or inaccurate literature citation.
2. **Exact Arithmetic & Zero-Shared-Code Independence (`verify_f3_coxeter_mark.py` vs. `independent_oracle.py`):**
   - Verify 100% exact `int` / `Fraction` arithmetic (zero floats, zero `ast.Pow`/`pow`, zero `import fractions`, strict `parse_float` rejection).
   - Verify EVERY certificate field claimed as independently recomputed is genuinely derived from first principles in BOTH engines via distinct exact algorithms (no typed lookup constants masquerading as derivations!).
3. **Mutation, Crash-Accounting & Fail-Closed Harness (`mutate_f3_coxeter_mark.py` + `verify_bundle.py`):**
   - Verify EVERY paired semantic mutant genuinely breaks a real mathematical derivation and is rejected without crash credit (`crash_as_kill == 0` across math & cert stages + live intentionally-wrong-scorer self-check).
   - Verify the live descendant-sleeper PID-death timeout-reaping control (`start_new_session`, `os.killpg`, grandchild death verified without leaving orphans), unresolved-component `os.lstat` path walk across all 4 entrypoints, pure-path `TMPDIR`/`TEMP`/`TMP` guard, real `-O` parity, binary CRLF & digest-mismatch manifest controls, and real measured timings in `BUNDLE_RECEIPT.json`.
4. **Prose, Reproducibility & Hygiene:**
   - Check clarity, internal consistency between all 9 files, and zero leak of internal identifiers or host paths.
   - Classify every finding as `P0` (unsound theorem/proof or broken integrity), `P1` (material verification/harness/derivation gap or factual error), or `P2` (minor tightening or prose polish), with exact `file:line` citations and concrete fixes!
