# CrocSwap upstream plan | 2026-12-21

- License: Apache-2.0. `CONTRIBUTING.md` welcomes isolated, scoped research packages, exact source pins, reproduction, credit, AI disclosure and open next questions.
- Main: `80ed882d2a2352529f5be06672459cedf856c1eb`. Relevant layout: `research/`, `formal/`, `docs/`, `certificates/`. Draft follows `.github/pull_request_template.md`.
- [#8141](https://github.com/CrocSwap/integer-mult-bounds/pull/8141) OPEN, Jacob Sussman (`jacobalansussman`), branch `research/masked-rectangles` -> `main`, head `0b581c4f538423fbe2a9d59beb8d2a21f494905c`, zero comments; adds ten isolated files.
- Collision check: newest 15 open PRs (#8141 through #8124) and open searches for "joint cover", "masked rectangles", "19 tests" and "linear tests" show no competing 23 -> 19 result. #8120 is the related incidence-floor predecessor.
- Fork: `ahrazzle/integer-mult-bounds` exists and its parent is CrocSwap.
- Target: `research/masked-rectangles-optimal-covers/` on a branch from canonical main. Directory is absent from main. Use an isolated sibling of #8141, with its pinned Git objects fetched for replay. Follow #8141's standalone research-package pattern (optional registry metadata omitted).
- Bundle: `upstream_ready/`; proof, README, witnesses, lower-bound checkers, Lean lemmas, regenerated table, replay, transcript and manifest. No changes to selected bound or shared code.
- Result: p=3 23 -> 19 (-17.39%), p=2 10 -> 8, both optimal in the specified linear model; Walsh 108 -> 92, oriented triple groups 184 -> 152, free groups 142,848 -> 140,800 at t=4, L=4, q=16.
- Toolchain: package uses Lean 4.34.1, also pinned by upstream `multitape-origin-return/lean/lean-toolchain` and other research packages. Main's legacy `formal/lean/lean-toolchain` is 4.21.0.
- Verification PASS: R4 Python 3.14.8 modes `-I -B`, `-I -O -B`, `-I -B -W error` match both pinned upstream outputs and local replay; transitions.bin regenerated in each mode and matches its pinned SHA-256.
- Lean 4.34.1 `-DwarningAsError=true`: both files pass, strengthened budget ≤10; nine axiom reports contain only `propext`, `Quot.sound`, `Classical.choice`. Zero `sorryAx`, `native_decide`, `ofReduceBool`.
- Manifest PASS: all 11 payload files verified, manifest itself excluded by convention. Zero host paths, banned dashes, internal IDs or AI tool/model/vendor names.
- `apros --dupes`: 0F/0W for PROOF.md, PR body, comment and README.md.
- Scope: kernel proofs cover the upper bound, first ownership, separation, Walsh identity and arithmetic lemmas; lower-bound optimality combines written deductions and exhaustive checks. No new κ claim.
- LPI-275B: worthwhile as a bounded strike on #8141's carried-label bulk movement and restricted stacked-rank premise, informed by #8128's overhead floor. The finite cover now has exact local optima.
- First step: two-gate mixed-address factorisation on the pinned carried fixture; count every address contact, basis change, feedback and restoration. Continue only on a strict verified bulk/paid-volume reduction or a stronger rank obstruction; otherwise stop.
- Coordinator: use `UPSTREAM_PR_BODY.md`, then replace `NEW_PR_NUMBER` in `UPSTREAM_PR8141_COMMENT.md` with the actual new PR number and rerun the prose gate before posting. No GitHub write actions taken.
