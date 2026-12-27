# Shipping Receipt: 34-Point Line-All-Even Record to Foundation-0/math0

## PR
- URL: https://github.com/Foundation-0/math0/pull/375
- Branch: study/line-all-even-r3-34
- Commit: 84f5e96a3f431ed23d0b98b1df26abdafe2ff1fd
- Target path: studies/line-all-even-r3-34/
- State: OPEN, MERGEABLE

## Pre-ship remediation
- Bare asserts eliminated: 56 replaced with a require() helper raising RuntimeError; 0 remaining (AST scan).
- verify_conjecture_result.py: removed the __debug__ guard; negative control now catches RuntimeError.
- apros fixes: PROOF_AND_THEOREM.md (A4 action frame), triage_log.md (A7 duplicate URL; the audit had missed this file).
- LineEven34.lean: byte-identical to source (untouched); kernel replay matches LEAN_AUDIT.txt.

## Verification
- 3-mode parity (stdout SHA-256, byte-identical under -I -B / -I -O -B / -I -B -W error):
  - check_minors.py: 3994bf1204eeab58358186e402feb21a714a783ef66d342e2b2b2f818f86b3ed
  - check_structure.py: def58521279cf05ac3c83125063cd2c894dba7fa6e94c0bb424fa13b123b6c9e
  - direction_table.py: 9d282f7cac349970a9c120d06bea6a3aa439c78d80a2166c7be34cb2ffa9e090
  - layers.py: 740ffbce3acee1a28c2220fbf3dd16942f81ed9e8857913d0b25b3565a11872d
  - verify_conjecture_result.py: cf442f0e5bdd298231a501d799c7b67d398ddaf671157de0b878bd2c65b2c7af
  - run_all.py: cbc1745735557eaf000d04c59aca29c7c5758c732ed46e1480fa1de5f62f6569
- Negative control: perturbing seeds.json is rejected under -I -O -B (exit 1); the built-in control prints "Correctly rejected the perturbation of one middle point".
- SHA256SUMS: 26 entries; sha256sum -c exits 0 (26/26 OK).

## apros gate (verify_apros_gate.py --dupes --strict)
- Local .md files (6): all PASS, 0 failures.
- PR body staged: PASS, 0 failures (2 A8 paragraph-length warnings).
- PR body live read-back: PASS, 0 failures (2 A8 warnings); identical to staged except a trailing newline; exactly 1 automated-posting line.

## CI status
- CodeQL: Analyze (actions) pass, Analyze (python) pass, CodeQL pass.
- Note: lean.yml (Lean verification) runs are cancelled repo-wide (pre-existing condition, unrelated to this change). The active PR CI for studies in this repo is CodeQL, which is green. lean.yml's fast non-build checks (freeze: 110 statements unchanged; closure: 266 modules reachable) were run locally and pass, and the change is isolated to studies/ so the lean/Math0 build is unaffected.
