PR-ready: Foundation-0/continuum branch feat/taylor-tower-ad-schur-inertia (not pushed)
Commit: ac324d4ffc0dc4e4d0cbee451df226f3cafbc62e (signed-off, 18 files, +2909)
Base: origin/main 40c5a6e (includes merged PRs #27/#28); layout mirrors #27/#28 studies
Study: studies/taylor-tower-ad-schur-inertia/ + path-filtered CI workflow (no codeql.yml added)
Lean 4.36.0: 57 comparator theorems + 6 bridges = 63 axiom lines, axioms subset of {propext, Quot.sound}
Python: 16 unit tests + 49 R5 probes pass; verify --check byte-identical under -I -B / -I -O -B / -I -B -W error
Fail-closed: lake missing -> lean_toolchain_missing (rc=1); strict "version 4.36.0," regex boundary
Audit: aletheia audit-check --safety-scan PASS (0 leaks, 0 pycache, 0 CRLF, 17 files scanned)
Hygiene: namespace TaylorAD; 0 internal IDs, 0 /home/ paths, 0 .lake/, 0 .pyc in tree
git status: clean, branch ahead 1 of origin/main
