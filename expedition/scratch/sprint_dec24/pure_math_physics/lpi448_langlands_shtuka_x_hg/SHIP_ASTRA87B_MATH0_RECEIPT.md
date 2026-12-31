# SHIP RECEIPT: langlands-shtuka-hodge-grothendieck -> Foundation-0/math0

- PR: https://github.com/Foundation-0/math0/pull/536 (state: open)
- Branch: feat/langlands-shtuka-hodge-grothendieck -> base main
- Commit: 86c9629dc7f5ece7f2a4e9d3178efbe310ec911b
- Layout: studies/langlands-shtuka-hodge-grothendieck/README.md + bundle/ (9 sealed files, byte-identical)

## CI checks (all GREEN, gh pr checks rc=0)
| Check | Status | Conclusion |
|---|---|---|
| Analyze (actions) | completed | success |
| Analyze (python) | completed | success |
| CodeQL | completed | success |

## apros gate (verify_apros_gate.py --dupes --strict)
- README.md (staged path): 0 failures, 0 warnings
- PR body (staged file): 0 failures, 0 warnings
- Commit message: 0 failures, 0 warnings
- PR title: 0 failures, 0 warnings
- PR body LIVE (gh api .body): 0 failures, 0 warnings; last line is the required closing line, present once

## Fresh shallow clone verification (since deleted)
- sha256sum -c SHA256SUMS.txt: 8/8 OK
- run_r4.py --check --jobs 2: exit 0
  PASS computed=55 specification=11 documents=2 modes=3 exception_only=0 fresh_write_refusal_probes=42 json_value_mutants=66 killed=108 math_code_mutants=16 misattributed=0 prose_mutants=26 survivors=0 total=108
  AST-folded=PASS PYCACHE=0 files=8 CHECK
- PYCACHE=0; all 9 files byte-identical to the original bundle (cmp)

## Integrity anchor
- SHA256SUMS.txt SHA-256: db185304f6ec3fb433f7b270c3d610d264e89aff3a04f94ff38e87fdb027edd5

STAGING_ASTRA87B_ABSENT_OK
