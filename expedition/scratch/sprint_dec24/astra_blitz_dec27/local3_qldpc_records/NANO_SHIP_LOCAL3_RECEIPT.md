# NANO SHIP RECEIPT: PR #46 (local3 qLDPC eight exact CSS improvements)

## Result
- PR: https://github.com/Foundation-0/math0/pull/383 (PR number 383)
- Repo: Foundation-0/math0, base: main
- Branch: study/qldpc-eight-exact-css-improvements
- Commit SHA: fb222786770f5a209c33f72b5ea2935f1f0cc41f
- Files committed: 54 (53 hashed + SHA256SUMS)
- Target path: studies/qldpc-eight-exact-css-improvements/

## Verification chain
- Source deliverable manifest: 53/53 OK (sha256sum -c SHA256SUMS, exit 0)
- Copy into fresh temp clone: 53/53 OK, exit 0; zero .lake/, __pycache__/, .pyc, .o, .html files
- Duplicate PR check: none open for this topic before creation
- Local apros gate on staged body: PASS, 0 failures, 0 warnings (--dupes --strict, exit 0)
- Live read-back: gh pr view 383 body fetched; gate PASS, 0 failures, 0 warnings; body identical to staged (only trailing newline added by GitHub)
- CI status: all pass
  - Analyze (actions): pass (41s)
  - Analyze (python): pass (1m29s)
  - CodeQL: pass (2s)

## Deliverable content
Eight exact-certified CSS qLDPC codes: [[158,44,9]] w=8 (kd^2/n = 1782/79), [[152,16,11]] w=7, [[120,12,11]] w=7, [[138,12,11]] w=6, [[96,16,9]] w=8, [[94,26,7]] w=8, [[118,10,10]] w=6, [[116,8,11]] w=6. 91 axiom-free Init-only Lean 4.37.1 theorems; C++ plus dual 3-mode Python exact distance proofs. Scope honesty stated in PR body: Lean proves CSS commutation, exact ranks, row weights, logical witnesses; distance minimality by C++ and two independent Python exhaustive searches.

## Cleanup
- Temp clone [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr46_math0_qldpc8/: deleted
- pr46_body.md and pr46_live_body.md: deleted
- Source deliverable: untouched (read-only)
