# Blinded Independent Mathematical & Verification Audit

Inspect ONLY the read-only snapshot directory:
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/orestrong_audit_r1`

Do NOT modify any files (the snapshot is read-only) and do NOT consult any files outside this snapshot directory. Read every file in the snapshot in full.

## Audit Scope
1. **Mathematical Proofs & Classification (`MANUSCRIPT.md`, `README.md`):**
   - Independently re-derive the strong-chromatic-index classification of double covers of $K_{p,q}$: $\chi'_s = pq \iff \operatorname{rank}_{\mathbb{F}_2}(S) \le 1$, and $\chi'_s \le pq - 1$ whenever $\operatorname{rank}_{\mathbb{F}_2}(S) \ge 2$ (using the explicit $2 \times 2$ odd-cycle / sign-product obstruction and line-graph distance $\ge 3$ color-sharing construction).
   - Independently verify the edge-disjoint diagonal-triple packing upper bound $\chi'_s \le pq - t$ (and check every edge case, boundary $p, q$, non-bipartite $C_5$ lift switching test, and scope claim).
   - Check every formula, sign, index, boundary condition, and claim for subtle gaps, vacuous quantifiers, or overclaims.
2. **Independent Exactness & Verification Rigor (`verify_ore_strong.py`, `independent_oracle.py`, `mutate_ore_strong.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`):**
   - Check whether primary and oracle verifiers genuinely share zero mathematical code and verify independent algebraic/combinatorial definitions without shortcuts or silent tautologies.
   - Check whether paired source-logic mutants genuinely die from live mathematical checks (not probe-table or stored-digest diffs), whether certificate tamper checks are separated, whether crash controls truly inject into active guarded code (`crash_as_kill == 0`), and whether exact arithmetic is strictly enforced (zero float / inexact division / negative integer powers).
   - Check symlinked `--root` handling (`lstat` before `.resolve()`), CRLF manifest checks, `TMPDIR`-inside-root guards, read-only `0444/0555` execution, and public prose cleanliness (no stray internal tags or formatting artifacts).

## Output Format
Begin line 1 with:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (or `PASS_WITH_FIXES` / `FAIL` with exact integer counts).
Then provide:
- **Method and execution limits** (exact files read, checks re-derived by hand).
- **Findings** grouped by `P0` (unsound math/code or vacuous verification), `P1` (material proof/code/verification gap), and `P2` (minor polish/tightening), citing exact filenames and line numbers.
- **Confirmed strengths** (specific verified theorems and controls).
