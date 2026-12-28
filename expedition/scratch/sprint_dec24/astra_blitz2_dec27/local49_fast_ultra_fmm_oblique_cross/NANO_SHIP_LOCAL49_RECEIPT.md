# NANO SHIP LOCAL49 RECEIPT — FMM Oblique & Lifting Obstructions → Foundation-0/math0

- **PR**: https://github.com/Foundation-0/math0/pull/422 (base `main`, head `feat/fmm-oblique-and-lifting-obstructions`)
- **Commit**: `39086b1e085aa724c775faf7a8d36060e346767f`, author `shahid arifuddin <shahid@askaconsult.com>`, no Co-Authored-By trailer
- **Path in repo**: `studies/fmm-oblique-and-lifting-obstructions/` (167 files = 166 hashed + `SHA256SUMS`)

## Verification summary

- Source deliverable untouched: `sha256sum -c SHA256SUMS` = **166/166 OK** before copy and after teardown.
- **19 bare asserts replaced** in PR copy only: `src/strip.py` (12), `src/identities.py` (5), `src/reduced.py` (2), each as explicit `if not (...): raise ValueError("...")` preserving exact logic. AST scan (`python3 -I -B`): **zero `ast.Assert` nodes** across `src/*.py` and `tests/*.py`.
- `./reproduce.sh` inside PR copy: **exit 0**, all 4 Lean modules rechecked fresh (90 theorems: Identities 9, Rectangles 12, Oblique 35, Lifting 34), `results/` byte-identical (40 files).
- Verifiers under `-I -B` (via reproduce.sh), `-I -O -B`, `-I -B -W error`: **all exit 0**, outputs byte-identical to committed artifacts; `reduced.py` decode identical under `-O` vs `-I -B`.
- `git archive HEAD:studies/fmm-oblique-and-lifting-obstructions` → `sha256sum -c` = **166/166 OK**.
- Hygiene grep (case-insensitive, excluded `seeds/LICENSE.flips:674` GNU boilerplate URL): **0 matches**.
- `verify_apros_gate.py --dupes --strict`: README.md, MATHEMATICS.md, PORTAL_EXCAVATION.md = **0/0 each**; PR body draft and live re-fetch (`/tmp/pr90_live.md`) = **0/0**.
- **CI & CodeQL 100% GREEN**: Analyze (actions) pass, Analyze (python) pass, CodeQL pass.

## SOP-23 staged entries (zero 3rd-party PRs opened)

Appended section D to `cartography/UPSTREAM_PR_QUEUE.md`:
1. `peer_contributions/sparse_reader.patch` & `peer_contributions/rational_parity.patch` (8 sparse + 5 parity reader fixes) — `STAGED (awaiting PI approval)`.
2. `jschmied/slrn#135` draft technical comment on `O(d)` gauge obstruction for cross-executor cartridge exchange (H4/D3, Procrustes / canonical `W_0` arm) — `STAGED (awaiting PI approval)`, no GitHub post made.

## Teardown

- Removed `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr90_math0_fmm_oblique` and all `/tmp/pr90_*` artifacts.
- PR body content: 8 exact scheme improvements, 58 oblique identities, 7 mod-4 lifting obstructions, 90 zero-axiom Lean 4.37.1 theorems; scope limits stated (no global minima, no lower small-shape ranks, Issue #37 cited, reader patches staged for review).
