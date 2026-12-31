# Blinded Independent Audit: 27 Lines of a Cubic Surface, Split Albert Cubic Norm, and 16-Equation D4 Lifting Obstruction

You are an independent referee auditing a self-contained 9-file public mathematical study bundle in the current read-only directory.

## Audit Scope (Read-Only — Output Full Structured Report Directly!)
Inspect ALL 9 files thoroughly (`README.md`, `MANUSCRIPT.md`, `verify_cubic_albert_d4.py`, `independent_oracle.py`, `mutate_cubic_albert_d4.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`) and audit across 5 axes:
1. **Mathematical Correctness & Scope Rigor:**
   - Verify the Picard lattice $\mathbb{Z}^{1,6}$ construction of the 27 $(-1)$-curves (`135` incidence edges, `216` skew edges, `45` tritangent planes, `72` sixes, `36` double sixes, `72` $E_6$ roots, $|W(E_6)| = 51,840$, $|W(E_6)^+| = 25,920$).
   - Verify the split octonion algebra $\mathbb{O}_s$, the 45-monomial split Albert cubic $N(J_3(\mathbb{O}_s))$, the exact bijection from 27 lines to 27 Albert coordinates sending the 45 tritangent triangles to the 45 monomials, and the exact $\mathbb{Q}$ Lie-algebra stabilizer dimensions (`78`, `52`, `61`, `52`, properly distinguishing vector/covector stabilizers from projective line stabilizers).
   - Verify the individual signed lifts of each simple reflection $s_i$, the full $\mathbb{F}_2$ linear system (`rank 156 vs 157`), consistency of all proper generator subsets of size $\le 3$, unique minimal inconsistency of the $D_4$ subsystem `(1, 2, 3, 5)` (`rank 102 vs 103`), the explicit 16-equation XOR certificate (8 cubic + 8 Coxeter, every variable appearing an even number of times, RHS sum `1 mod 2`), the index-2 even subgroup $W(E_6)^+$ obstruction (`rank 129 vs 130` + explicit XOR certificate), and the complex diagonal torus non-absorption proof!
2. **True Engine Independence:**
   - Verify `independent_oracle.py` shares zero code/helpers with `verify_cubic_albert_d4.py`, uses an independently constructed Schläfli double-six + independent split-octonion multiplication + independent exact $\mathbb{Q}$ rational rank computation + independent $\mathbb{F}_2$ solver without trusting precomputed certificates.
3. **Exact Arithmetic & Hardening:**
   - Check 100% exact `int`/`from fractions import Fraction` arithmetic (zero floats, zero `ast.Pow`/`pow`, zero `import fractions`, `parse_float` rejection on all `json.loads`, no AST bypasses).
   - Check paired semantic mutations, certificate tampers, dynamic crash accounting (`crash_as_kill == 0` across all exception classes at both math and cert stages + live self-check), unresolved-component `os.lstat` walk across all 4 entrypoints, pure-path `TMPDIR`/`TEMP`/`TMP` containment guard, timeout reaping, real `-O` parity, and manifest controls.
4. **Prose, Attribution, & Hygiene:**
   - Check honest classical attribution (Adams–He Thm. 4.16 / arXiv:1608.00510, Manin, Jacobson — no overclaiming), clarity, zero internal jargon/host paths/private deny-lists, and consistency across all 9 files.

## Required Output Format
Start your response with a crisp single-line header:
`VERDICT: PASS | PASS_WITH_FIXES | FAIL | P0: <n> | P1: <n> | P2: <n>`
Then give a concise mathematical verdict paragraph, followed by itemized findings grouped by `P0`, `P1`, and `P2` with exact `file:line` citations.
