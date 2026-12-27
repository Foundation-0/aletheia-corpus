# Receipt: ship of loxo-rel vs RoPE study (LPI392)

- PR: https://github.com/Moissanite-Labs/weft-loom/pull/64
- PR number: 64
- Title: Add loxo-rel versus RoPE retrieval and obstruction study
- Repo: Moissanite-Labs/weft-loom, base main
- Branch: study/loxo-rel-vs-rope
- Commit SHA: 9b36ebdd5bee3a15d4199b905485919418d273d8
- Target path: studies/loxo-rel-vs-rope/ (14 files: 13 deliverable files + SHA256SUMS, lean/ subdir preserved)

## Checksums
- Source deliverable pre-flight: SHA256SUMS 13/13 OK
- Staged copy in repo: SHA256SUMS 13/13 OK
- Source deliverable post-ship: SHA256SUMS 13/13 OK (unmodified)
- No .lake/, __pycache__/, .pyc, or temp files staged

## Apros prose gate (verify_apros_gate.py --dupes --strict)
- Staged docs (README.md, FINDINGS.md, LOXO_REL_VS_ROPE_REPORT.md): PASS, 0 failures, 0 warnings
- Local PR body: PASS, 0 failures, 0 warnings
- Live PR body read-back (gh pr view 64): PASS, 0 failures, 0 warnings; byte-identical to local draft except trailing newline

## CI
- gh pr checks 64: all 8 checks pass (Analyze actions/c-cpp/javascript-typescript/python, CodeQL, audit-ledger-tooling, indexes, siliconcordat-cut-bundle)

## Cleanup
- [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi392_loxo_rel removed

## Note
- Brief said "65 named Lean 4 theorems"; source docs (README.md, lean_replay.txt) state 67 named + 55 generated (121 #print axioms lines, zero sorry). PR body uses 67 to stay grounded in the shipped source.
