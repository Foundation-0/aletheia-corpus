# AUDIT-S20E-S20B-EXT — Independent Cross-Family Verification of Staged `Track S20e` (`math0`) & `Track S20b-gate8-live-eval` (`siliquant`)

- **Report ID:** `AUDIT-S20E-S20B-EXT`
- **Date:** 2026-11-25
- **Targets:**
  - **Bundle A (`Track S20e` -> `Foundation-0/math0`):** `publish/math0-s20e-sokoban-farkas/` (`studies/track-s20e-sokoban-farkas @ cac2af77682397022e1f2b0dfa09d5c4a2fb62ef` atop `origin/main @ f9970082fb1208bbbc0639f83dbd8e867ea9a1ac`, vs source `track-s20e-sokoban-coupled-farkas-obstructions/`)
  - **Bundle B (`Track S20b-gate8-live-eval` -> `Moissanite-Labs/siliquant`):** `publish/siliquant-s20b-gate8-live-eval/` (`studies/track-s20b-gate8-live-eval @ 35b54a8fe575aeaafbc32b12402995a8eccdf3cf` atop `origin/main @ caf9e66a373c94be9ad49ba07562a40f7547bad3`, vs source `track-s20b-gate8-live-eval/`)
- **External Collaborator Provenance:** Zhipu GLM 5.3 Flash (`zai-glm-5-3-flash`, Mistral Vibe CLI `vibe 3.1.4`, session `2e92d628-2748-a9df-b470-d62668c5d86d`, strict read-only `--enabled-tools bash --enabled-tools read_file`, CPU-only, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** (`Bundle A: VERIFIED_WITH_NITS`, `0` blockers; `Bundle B: VERIFIED_WITH_NITS`, `0` blockers) — Zero git dirtiness pre/post, `DCO=1`, `REV_LIST=0 1`, `5/5` source files `cmp -s` bit-identical in both bundles, `12/12 ×3 -I` (`S20e`) & `4/4 ×3 -I` (`S20b`), `aletheia audit-check PASS`, `0` bare asserts/`/home/` leaks/CRLF/`__pycache__`, `git merge-tree RC=0` vs `origin/main` in both, plus independent pure-`Fraction` Bellman-Ford (`III-14=24, III-20=9, III-21=30, FRAC_SHARED=4`) and raw `kl_u6` integer recomputation (`45809/215147 = 21.292%`, `36621/215147 = 17.021%`, `9/9 G8-P1` clauses true). Three non-blocking documentation/CLI nits recorded below.

---

## 1. Bundle A — `math0` / `studies/track-s20e-sokoban-farkas`

| Check | Result | Evidence |
|---|---|---|
| `git status --porcelain` pre/post | PASS | empty both (`rc=0`, `0` lines) |
| `HEAD` / parent / base SHAs | PASS | `cac2af7768...` atop `f9970082fb...` (exact `origin/main` tip) |
| DCO / `REV_LIST` / Additive | PASS | `Signed-off-by` present (`1`), `0 1`, `6` `A` files under `studies/track-s20e-sokoban-farkas/` |
| Bit-identity (`5` frozen files) | PASS | `cmp -s` IDENTICAL for all `5` vs `track-s20e-sokoban-coupled-farkas-obstructions/` |
| `README.md` hygiene | PASS | `0` `AUDIT-*` tags, `0` `/home/` leaks, `0` CRLF, `0` mode tokens |
| R5 tests (`3` `-I` modes) | PASS | `12/12 OK` under `-I -B`, `-I -O -B`, `-I -B -W error` (`rc=0 ×3`) |
| Audit `--check` | PASS | `OK track_s20e.sokoban_coupled_farkas.v1 payload_sha256=e0d449be...` |
| Standalone replay `cmp -s` | PASS *(Nit 1)* | `sokoban_farkas_audit.py --standalone --json \| cmp -s` -> BYTE-IDENTICAL *(note `sokoban_farkas_oracle.py` exposes no CLI parser)* |
| `aletheia audit-check --strict-ancestors --safety-scan` | PASS | `rc=0`, `0` path/symlink/safety/assert findings |
| Bare `assert` / `__pycache__` | PASS | `0` bare asserts across all `3` `.py` files; `0` `__pycache__` |
| `git merge-tree --write-tree` vs `origin/main` | PASS | `rc=0` (`0` conflicts); local `origin/pr52` dangling *(Nit 2)* |

**Independent Pure-`Fraction` Bellman-Ford Recomputation:**
- `III-14`: start-sum `24 == primal == dual == ceil 24`; $\lambda = \{D_{W2C}: 9, A_{SW}: 1, MOVE_{BD}: 14\}$ (`21 -> 24`; `48+248=296` edges, `0` admissibility/Bellman violations).
- `III-20`: recomputed `9 == primal == dual == ceil 9` (`3 -> 9`; `84+200=284` edges, `0` violations).
- `III-21`: recomputed `30 == primal == dual == ceil 30` (`21 -> 30`; `316+255=571` edges, `0` violations).
- `FRAC_SHARED`: independent start distances `5/3` and `7/3`, sum `= 4` exact (`nonintegral_h=True`).
- Negative `must_fail`: `correctly_falsified: true`, `22` Bellman violations, `max_1step_drop = 9`, exact `h_before - h_after == drop`, naive `48 > 30`.

## 2. Bundle B — `siliquant` / `studies/track-s20b-gate8-live-eval`

| Check | Result | Evidence |
|---|---|---|
| `git status --porcelain` pre/post | PASS | empty both |
| `HEAD` / parent / base SHAs | PASS | `35b54a8fe5...` atop `caf9e66a37...` (`origin/main` tip) |
| DCO / `REV_LIST` / Additive | PASS | `Signed-off-by` present (`1`), `0 1`, `6` `A` files |
| Bit-identity (`5` frozen files) | PASS | all `5` IDENTICAL vs `track-s20b-gate8-live-eval/` |
| `README.md` hygiene | PASS *(Nit 3)* | `0` `AUDIT-*` tags, `0` `/home/` leaks, `0` CRLF, `0` mode tokens; frozen oracle SHA genuine *(PR attribution wording nit)* |
| R5 tests (`3` `-I` modes) | PASS | `4/4 OK` ×3 modes (`rc=0`) |
| Audit `--check` & Standalone replay | PASS | `OK TRACK-S20B-GATE8-LIVE-AUDIT payload_sha256=7f61fd04...`; `gate8_live_eval_oracle.py --standalone --json \| cmp -s` BYTE-IDENTICAL |
| `aletheia audit-check` / AST / `__pycache__` | PASS | `rc=0`, `0` findings; `0` bare asserts across `3` `.py` files; `0` `__pycache__` |
| `git merge-tree --write-tree` | PASS | `rc=0` vs `origin/main` (no local `pr-*` refs present) |

**Independent Pure-`Fraction` Verification from Raw Pinned `kl_u6` Integers:**
- Pinned values: `ZBG = 215147`, `EBG = 169338`, `HBG = 178526`. Exact reductions: `(215147 - 169338) / 215147 = 45809 / 215147 = 21.292%` (`-21.292%` exact) and `(215147 - 178526) / 215147 = 36621 / 215147 = 17.021%` (`-17.021%` exact).
- All `9/9 G8-P1` clauses independently verified true (`c1/c4`, `c2 17.02%>=10%`, `c5 21.29%>=8%`, `c3/c6` exact `z^2 = 63.846` and `100.168`, margins exact rationals, `c7 4594/84669 ~= 5.43% < 15%`, `c8 9393 bp >= 8800`, `c9 9093 mdB >= 6000`).
- `G8-P2`, `G8-P3`, `G8-P4` all verified `"PENDING"`.

## 3. Non-Blocking Nits (`0` Affect Correctness / Mergeability)

1. **`S20e` Oracle CLI Surface:** `sokoban_farkas_audit.py --standalone --json` produces the bit-identical JSON replay (as documented in `S20e` README), whereas `sokoban_farkas_oracle.py` defines no `__main__` CLI argparse handler (`--standalone --json` exits `0` with empty output).
2. **`math0` Local `origin/pr52` Ref:** Local `refs/remotes/origin/pr52` (`793ce1f7`) has a missing commit object offline (dangling ref), so `pr52` conflict-freedom could not be locally computed via `merge-tree` without `git fetch` (bundle touches strictly additive new subdir `studies/track-s20e-sokoban-farkas/`).
3. **`S20b` `README.md` PR Attribution (`#42` vs `#55`):** The pinned `oracle_r2_sha256` (`dc13922753737ec127cd59817479680d7615b2a326d2664b56d0016fb146dc72`) is genuine and exact (`4f7e4ad`), whereas the edits updating `e8had_anisotropy_oracle.py` to `1ab4cc2c...` landed via `siliquant` **PR #42** (`d22ee9e1`), not PR `#55` (`5b8f57c` left that file identical). Only the PR number referenced in prose differs.
