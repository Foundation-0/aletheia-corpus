# Budnitz study PR receipt

- PR: https://github.com/Foundation-0/math0/pull/298 (OPEN, DRAFT; incomplete formal scope)
- Commit: `6b096119f4fd919c5ae972261399bb4b5a03b952`
- Three Python modes: PASS, SHA-256 `5f65e3e4a9512c39e64ac1cb0e7896fd534192ede3cd4ba61f22f4b82d0d880d`.
- Lean: 5 public theorems; `lake build` PASS; `leanchecker --fresh` RC=0; only standard Lean axioms reported.
- Hygiene: PASS for AST bare-assert/float checks, `git diff --check`, and targeted path, internal-ID and token-prefix scans.
- Remaining: arbitrary-size point inverse, rational matching kernel dimension and rank-one split are not formalized; equality arithmetic is conditional. The LDL pivot selection is not the Bunch–Kaufman algorithm.
- Boundary: non-matching deletions and reducedness at k=5 remain open.
