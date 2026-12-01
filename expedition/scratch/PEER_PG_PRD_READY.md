# proving-grounds: first pinned pure-Init statements — READY (local only, not pushed)
Repo: ~/.cache/peer-pg-prd  branch feat/pin-first-pure-init-statements (from origin/platform/v2 @ 81fe7f9)
Commit: 07b87debbeffa5421cafda84d8f1e4ea20c44d7a
Pinned (kexpr-v3 type_sha256, identical under --axioms default and constructive, and for the standalone Stmt_<id> compile):
- uma_goldbach_conjecture    34320845e043f22a687406922caef57d7fef5c0f5bc0c10b995d7010c10f85b3
- uma_twin_prime_conjecture  dc18936266a20a6735b4d662b5f45623945a0973983088702385b29ced66a2d7
- uma_legendre_conjecture    9d7e16dc086a980bd9f10ff88f7060dbfff7ceb80f9d58395fc4c4bb1652b66b
Files: statements/PGStatements/<id>.lean, problems/<id>.json (mode pinned-statement), problems/index.json
Tests: tests/pinned_statements_selftest.sh (new), PinnedStatementTests in tests/test_platform.py
Passing: test_platform.py (-I -B, -I -O -B, -I -B -W error), check_registry.py, verify-ledger,
  kernel_hash / check_statement / check_ast / pinned_statements selftests
CAVEAT: verify-problem.yml rejects bulk PRs touching statements/ — open as 3 single-statement PRs
  (each: one statements file + its problems/<id>.json + index.json); tests/ changes go in a separate PR.
Skipped: Erdős 142 and lts_RamseyNumbers_* (registry text is only a title — statement not determinable); Brocard/odd-perfect phrased as questions.
