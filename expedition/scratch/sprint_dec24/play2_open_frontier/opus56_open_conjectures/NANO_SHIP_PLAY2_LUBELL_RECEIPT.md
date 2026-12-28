# Nano Ship Receipt: Sharp Lubell Forbidden-Triple Rigidity (Wave 2, 2026-12-28)

Blinded-audit-PASSED (`R1=0`, `R2=0`, 7/7 gates PASS). Git author `shahid arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By` trailers.

## Foundation-0/math0 PR (Step 1)
- PR URL: https://github.com/Foundation-0/math0/pull/439
- Title: Study: Init-only Lean 4.37.1 proof of Sharp Lubell forbidden-triple rigidity
- Branch: `study/lubell-forbidden-triple-rigidity`
- Commit SHA: `f8dc5e401f850b96ea20ad095d327e1253dafb0a`
- Path: `studies/lubell-forbidden-triple-rigidity/`
- `PR_BODY.md` omitted from git tree (matches `studies/fmm-integrality-rigidity/` precedent in math0#438); `SHA256SUMS` regenerated over remaining 28 files, `sha256sum -c` 100% OK.
- Pre-push gates: zero `.lake`/`__pycache__`/`.pyc`, zero `/home/`, zero `shahid`, zero em dashes, zero internal IDs; apros gate `0/0` on `README.md` and `PR_BODY.md`.
- CI/CodeQL checks: ALL PASS
  - Analyze (actions): pass
  - Analyze (python): pass
  - CodeQL: pass

## formal-conjectures#12705 comment (Step 2)
- Comment URL: https://github.com/google-deepmind/formal-conjectures/pull/12705#issuecomment-8159994806
- Comment ID: `8159994806`
- 0 prior comments on `#12705` and `#12704` confirmed (no duplicates).
- Content: credits three existing public proofs (`Matthew-Eucaristo/math-problems`, `Infinilux/xiaoti-kuangzuo`, `LyLyTM/lubellposet-lab`); shares live `Foundation-0/math0#439` link (186-theorem Init-only Lean 4.37.1 proof, `lake build --wfail` + `leanchecker --fresh` clean, only `propext`/`Quot.sound`, no `sorry`/`Classical.choice`); states full above-one classification (`weight > 1 <-> F_M`, `2 <= |M| <= n-2`) and exact second value `1 + 1/C(n,3)` for `n >= 6`; notes CONTRIBUTING.md 25-50 line / external-repo policy; offers Mathlib bridge snippet via `formal_proof`.
- Apros gate `0/0`; zero em dashes, zero internal IDs, zero host paths.
- Per blinded audit (`NEEDS_FIX`), `Bridge.lean` NOT submitted as a repo PR to formal-conjectures.

## Cleanup (Step 3)
- `ship_work/` deleted completely.
- `cartography/UPSTREAM_PR_QUEUE.md` updated: added section F (Wave 2) with both live URLs.

## Notes
- No open PR on math0 touched `studies/lubell-forbidden-triple-rigidity/` before push (zero collision confirmed).
- `deliverable/` was not modified in place.
