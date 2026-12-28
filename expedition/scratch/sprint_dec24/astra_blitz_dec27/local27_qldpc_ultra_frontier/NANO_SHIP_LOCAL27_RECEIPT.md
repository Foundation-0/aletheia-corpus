# NANO_SHIP_LOCAL27_RECEIPT

Date: 2026-12-27
Task: Ship 15 cyclic CSS qLDPC codes (n=352..496) to Foundation-0/math0

## Result: SUCCESS

- PR: https://github.com/Foundation-0/math0/pull/415
- Branch: study/cyclic-css-codes-352-496 -> main
- Commit: 3e9cc41, author shahid arifuddin <shahid@askaconsult.com>, no Co-Authored-By
- Path: studies/cyclic-css-codes-352-496/ (61 files: 60 checksummed + SHA256SUMS)

## Verification chain

1. Source sha256sum -c SHA256SUMS: 60/60 OK, zero junk (.lake, __pycache__, .pyc, .o, .html)
2. Target dir absent on main before copy: confirmed
3. Copy + target sha256sum: 60/60 OK
4. git status --short: exactly 61 files, all under studies/cyclic-css-codes-352-496/
5. git archive HEAD:studies/cyclic-css-codes-352-496 extracted to /tmp/pr73_tree_check: 60/60 OK, then deleted
6. Pushed branch to origin: OK
7. PR body gate (verify_apros_gate.py --dupes --strict): 0 failures, 0 warnings (staged and live)
8. Live PR body read back: identical to staged (trailing newline only), gate 0/0
9. CI checks: CodeQL pass, Analyze (actions) pass, Analyze (python) pass

## Figures verified against deliverable

- 15 codes, n=352..496, w=5..8, kd^2/n up to 3776/57 (~66.25)
- [[432,48,16]] w=6: capacity 24 -> 48; [[456,118,16]] w=8: 90 -> 118
- [[448,56,15]] w=6: +32; [[464,58,15]] w=6: +34; [[352,32,11]] and [[396,36,11]] w=5
- 30 minimum-weight logical witnesses (15 codes x X/Z)
- Python oracle 3 modes, 136/136 tamper rejections (audit.txt, negative.csv 136 rows + header)
- C++17 exhaustive search: 179,404,673 nodes (audit.txt, cpp.csv)
- 254 Init-only Lean 4.37.1 theorems, fresh replay CyclicChecks (audit.txt, formal.txt)

## Cleanup

- [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr73_math0_qldpc15/ deleted
- /tmp/pr73_tree_check, /tmp/pr73_qldpc15_body.md, /tmp/pr73_qldpc15_live.md deleted
- Source re-verified after cleanup: 60/60 OK
- Source directory unmodified (read-only throughout)
