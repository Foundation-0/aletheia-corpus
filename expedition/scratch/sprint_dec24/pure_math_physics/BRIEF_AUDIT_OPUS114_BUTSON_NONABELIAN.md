# Blinded Independent Audit: Exhaustive Non-Abelian Bordered Group Cores for BH(15, 12) and BH(17, 12)

You are an independent referee auditing a self-contained 9-file public mathematical study bundle in the current read-only directory.

## Audit Scope (Read-Only — Output Full Structured Report Directly!)
Inspect ALL 9 files thoroughly (`README.md`, `MANUSCRIPT.md`, `verify_butson_nonabelian.py`, `independent_oracle.py`, `mutate_butson_nonabelian.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`) and audit across 5 axes:
1. **Mathematical Correctness & Scope Rigor:**
   - Verify the bordered group-core equation over $\mathbb{Z}[\zeta_{12}][G]$ ($c c^* = N \cdot 1_G - \sum_{g \in G} g$, $\sum c_g = -1$), equivalence of left/right/inverse conventions, and that the claims do NOT overclaim general non-group-core Butson matrices.
   - Verify the index-2 abelian subgroup theorem for ALL groups of order 14 ($C_{14}, D_{14}$) and ALL 14 isomorphism classes of groups of order 16 (5 abelian + 9 non-abelian), including whether any non-abelian order-16 group could escape the $K \in \{C_8, C_4 \times C_2, C_2^3\}$ reduction or whether any involutory automorphism $\alpha \in \mathrm{Aut}(K)$ or fixed element $h = g^2 \in K^{\alpha}$ was omitted!
   - Verify the exact decoupled half-sum equations ($|2 s_e + 1|^2 = N$, $(e e^* + o o^*)_j = -1$ for $j \ne 0$, $R_j + \overline{R_{-\alpha(j)-h}} = -1$) and check for ANY subtle sign, conjugation, automorphism-inversion, or canonicalization bug that could falsely prune a valid core!
   - Verify the positive control at $N = 7$ ($K = C_3$) and the explicit $7 \times 7$ Gram check $H H^* = 7 I_7$.
2. **True Engine Independence:**
   - Verify `independent_oracle.py` shares zero code/helpers with `verify_butson_nonabelian.py` and uses a genuinely distinct algebraic/computational path (no circular verification or trusting precomputed certificates without recomputing!).
3. **Exact Arithmetic & Hardening:**
   - Check 100% exact `int`/`from fractions import Fraction` arithmetic (zero floats, zero `ast.Pow`/`pow`, zero `import fractions`, `parse_float` rejection on all `json.loads`, no AST bypasses).
   - Check paired semantic mutations, certificate tampers, dynamic crash accounting (`crash_as_kill == 0` across all exception classes at both math and cert stages + live self-check), unresolved-component `os.lstat` walk across all 4 entrypoints, pure-path `TMPDIR`/`TEMP`/`TMP` containment guard, timeout reaping, real `-O` parity, and manifest controls.
4. **Prose, Attribution, & Hygiene:**
   - Check honest mathematical attribution, clarity, absence of internal jargon/host paths/private deny-lists, and consistency between `README.md`, `MANUSCRIPT.md`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, and code.

## Required Output Format
Start your response with a crisp single-line header:
`VERDICT: PASS | PASS_WITH_FIXES | FAIL | P0: <n> | P1: <n> | P2: <n>`
Then give a concise mathematical verdict paragraph, followed by itemized findings grouped by `P0` (mathematical/soundness errors), `P1` (material proof/scope/independence/security gaps), and `P2` (polish/test/documentation refinements) with exact `file:line` citations.
