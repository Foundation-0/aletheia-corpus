# LIVE TRIAGE RECEIPT — bsd-further PRs #22/#23/#24 (checked live via gh)

## Live origin/main
- HEAD: `70a78b2925d32469550818a2f29574467ac3d6a2` (2026-12-20T06:11:52Z, merge PR #26)
- **75 commits since `7dea51c0`** — upstream is extremely active (PRs #5–#26 merged).

## Issues #1 & #2 — closed as COMPLETED by upstream contributor aggie7375, NOT wontfix
- **Issue #1** (SmallPolynomial.mass) closedAt `05:07:50Z`, 1s after **PR #5 `simplify-mass` merged `05:07:49Z`** (commit `03eeb5a1` "Simplify SmallPolynomial.mass by choosing a minimal prime set"). Live `mass` now uses `exists_minimal_of_wellFoundedLT` minimal-prime-set proof. Also credited in commit `0d62cfeb`.
- **Issue #2** (Triangle.lean limit) closedAt `05:09:23Z`, 1s after **PR #6 `triangle-limit` merged `05:09:22Z`** (commit `fe4f1127` "Normalize the Behrend error once in Triple.tri"). Live `tri` normalizes Behrend loss `4√(log n)/log n → 0` once. Credited in commit `532bb475`.
- Both issues were done by someone else; our PRs #22/#23 duplicate that work.

## PR verdicts (all three: `mergeable: CONFLICTING`, `mergeStateStatus: DIRTY` on live main)
- **PR #22 → REDUNDANT_CLOSE.** Superseded by upstream PR #5; live SmallPolynomial.lean already has the simplified `mass`. Conflicts with main.
- **PR #23 → REDUNDANT_CLOSE.** Superseded by upstream PR #6; live Triangle.lean already normalizes the Behrend error once. Conflicts with main.
- **PR #24 → REDUNDANT_CLOSE.** Superseded by upstream **PR #10** (merged `05:26:47Z`, commit `ef97ff25` "Drop OAI.NumberTheory.Transcendence.Shared.Compound by inlining Cauchy-Binet into Fermion"): `Shared/Compound.lean` is already DELETED on main (git tree has no Compound), and Fermion.lean (`OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean`) already contains `private theorem principal` (L267, Cauchy–Binet) used by `pascal_gram_minor` (L320). Our Sylvester-identity variant adds nothing mergeable; conflicts with main.

## Currently OPEN on bsd-further
- Open issues: **none** (issue list empty).
- Open PRs: ours **#22, #23, #24** (all CONFLICTING, all REDUNDANT_CLOSE) and not-ours **#4** `shared-costs` "Use one cost system for both rank bounds".

## Recommended coordinator action
Close #22, #23, #24 as superseded (issues #1/#2 completed upstream by aggie7375 via PRs #5/#6; PR #24's goal completed via PR #10). No rebases will help — the work is already on main.
