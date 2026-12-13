# M1 receipt — bayt-al-hikma sin(3°) correction + 11-repo open-PR sweep (2026-12-13)
## Foundation-0/bayt-al-hikma#28
- State OPEN `feat/alkashi-iterative-cert` @ ca11db07e3de, mergeable clean, CI PASS (9 checks). Error: `studies/alkashi-iterative-cert/README.md:21` "transcendental sin(3°)".
- Action: NO comment posted — BLOCKED in sandbox: keyring socket denied (`secret-tool: Operation not permitted`), `gh` returns HTTP 401, escalated run denied (approvals disabled). Peer branch untouched.
- Ready to post: `scratch/bayt_pr28_sin3_review_comment.md` via `gh pr comment 28 --repo Foundation-0/bayt-al-hikma --body-file <draft>`; verifier staged at `scratch/verify_sin3_algebraic.py` (intended `studies/alkashi-iterative-cert/verify_sin3_algebraic.py`).
- Correction to brief: degree is 16, not 8 (8 = degree of sin²(3°), i.e. of Q in P=Q(x²)); sin(1°) degree 48, not 24 (φ(360)/2). Cross-check φ(120)/2=16.
- P16(x) = 65536x^16 − 262144x^14 + 430080x^12 − 372736x^10 + 182784x^8 − 50176x^6 + 7040x^4 − 384x^2 + 1
- Verified exact-ℚ tower + Chebyshev sin(30·3°)=1, cos(15·3°)=√2/2 + 11 nonsquare lemmas (tower degree 16) + rank independence + bracket sign change with P′<0 (grid 1): 27/27 PASS in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), 0 bare asserts, 3/3 planted controls detected.
## Open-PR sweep — 109 PRs (mergeability: local `git merge-tree` vs base, all 109; CI: REST check-runs, 87/109)
| Repo | Open/Clean | Conflicts | CI PASS/FAIL/RUN/NONE/UNCOV |
|---|---|---|---|
| Foundation-0/quantum | 3/3 | — | 0/0/0/NNN(3)/0 |
| Foundation-0/hawking | 3/3 | — | 0/0/0/NNN(3)/0 |
| Foundation-0/continuum | 21/21 | — | 20/0/0/NNN(1)/0 |
| Foundation-0/math0 | 22/22 | — | 18/FAIL#49,63,67/RUN#98/0/0 |
| Foundation-0/point-charges | 15/15 | — | 13/FAIL#22,39/0/0/0 |
| Foundation-0/spectral-inertia | 4/4 | — | 4/0/0/0/0 |
| Foundation-0/gfq-codes | 9/9 | — | 3/0/0/0/6 |
| Foundation-0/verge | 4/4 | — | 3/0/0/0/1 |
| Moissanite-Labs/siliquant | 9/7 | #142 docs/hub.html, #150 docs/data.json | 4/FAIL#156-CodeQL/0/0/4 |
| Moissanite-Labs/silikernels | 7/7 | — | 3/0/0/0/4 |
| Moissanite-Labs/hone | 12/10 | #1 pages.yml, #11 README.md | 5/0/0/0/7 |
- Flags: FAIL math0#49,63 (verify-*) point-charges#22(`verify`)#39(`check`) siliquant#156(CodeQL); RUNNING math0#98 at sample time.
- UNCOV=22 (unauthenticated rate limit: gfq-codes6 siliquant4 silikernels4 hone7 verge1). NONE = zero check-runs, statuses not queried (quantum#1–3, hawking#1–3, continuum#35).
