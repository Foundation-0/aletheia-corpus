# Clean-Room Collaborator Reviews: `project-asma#77`, `f0#60`, `statos#1`

- **Audit date:** 2026-11-22 (read-only snapshots; zero GitHub writes or pushes performed)
- **Local audit runtime:** Python `3.14.8`, NumPy `2.5.4`, `aletheia v2.0.0` (`audit-check --strict-ancestors --safety-scan`). Optional packages `mpmath` and `scipy` are **not** installed locally; all mathematical claims in `f0#60` were independently verified from scratch with pure-stdlib 60-digit `decimal` and NumPy (zero shared code).

| # | PR | Author | Head SHA | Diff (`changedFiles`, `GHA_DIFF`) | Mergeability (`main` / base) | Recommended Verdict |
|---|---|---|---|---|---|---|
| 1 | `Foundation-0/project-asma#77` | `@ahrazzle` | `2b2c2e1fa22420da6ca44eafab7dd2d392e8f9e1` | `7` files, `+384/-3`, `GHA=0` | `CONFLICTING` (`DIRTY` vs `main@4817821`) | **`REQUEST_CHANGES`** |
| 2 | `Foundation-0/f0#60` | `@orda-aska` | `a1ff71cfd9e68863a75b4595c9a0776f992c8568` | `7` files, `+742/-0`, `GHA=0` | `MERGEABLE` (`CLEAN`, but base `review/F7-threads` moved `a61e2899` -> `037ab74a`) | **`REQUEST_CHANGES`** |
| 3 | `Moissanite-Labs/statos#1` | `@ahrazzle` | `5a147c12547bb4ef306b44fbb330d687522b0393` | `9` files, `+396/-2`, `GHA=0` | `MERGEABLE` (`BLOCKED` only by org ruleset requiring 1 review) | **`APPROVE`** |

---

## 1. `Foundation-0/project-asma#77` — `REQUEST_CHANGES`

### Verification Receipt
- **PR metadata:** `OPEN`, `isDraft=false`, `reviews=0`, `comments=2`, `base=0d8a9418596ab64d337c15e0e3f1fb6e870eb9e3`, `head=2b2c2e1fa22420da6ca44eafab7dd2d392e8f9e1`, CI rollup (`2026-11-13`): `amd64-synthetic`, `verify`, `arm64-synthetic-native`, `cross-arch-equivalence` all `SUCCESS` against the older base.
- **Exact file inventory (`7` files, `+384/-3`, `git diff --numstat` matches GitHub API `7/7`, `GHA_DIFF=0`):**
  - `M CLAIMS.md` (`+9/-2`, sha256 `bb1c2ffadbecb1a9`)
  - `M CONTRIBUTORS.md` (`+7/-0`, sha256 `f0e6a3b8e8dd33c5`)
  - `M README.md` (`+1/-0`, sha256 `97b2b87d7590832d`)
  - `A docs/ecosystem-research-fit-2026-11-12.md` (`+268/-0`, sha256 `2e6292e93a2adb1a`)
  - `M docs/research-continuation.md` (`+2/-0`, sha256 `3a67062defd7b072`)
  - `M index.html` (`+1/-1`, sha256 `74b93d6ee37924d9`)
  - `M registries/sources.json` (`+96/-0`, sha256 `1bd170ba946b8cc6`)
- **Automated checks at `2b2c2e1f`:**
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` on all `7/7` PR files: `PASS` (`0` bare asserts, `0` leaks, `0` CRLF, `0` JSON errors, `0` safety findings).
  - `python3 {-I -B, -I -O -B, -I -B -W error} tools/validate.py`: `PASS` across all 3 isolated modes.
  - `python3 {-B, -O -B} tools/check_implementation_hashes.py`, `tests.test_validate` (`12/12 OK`), `tests.test_implementation_hashes` (`7/7 OK`): all `PASS` once PR git history is unshallowed. Full `python3 -B -m unittest discover -s tests` discovered `417` cases matching `CLAIMS.md:37` (the 3 failures observed on a `--depth 1` shallow clone were strictly `test_implementation_hashes` needing deeper git history for `STATUS_STALE`, verified passing `7/7 OK` after unshallowing).
  - Internal ledger consistency at `2b2c2e1f`: `CLAIMS.md` has `103` rows (`0` P, `36` V, `42` K, `25` C; `0` dupes) matching `index.html:244`; `registries/sources.json` has `130` entries (`0` dupes); all `6/6` relative markdown links in `docs/ecosystem-research-fit-2026-11-12.md` resolve.
- **Merge & ID collision check against current `main` (`4817821`):**
  - `git merge-tree --write-tree --messages origin/main HEAD` exited `1` with content conflicts in **6 of 7** PR files (`CLAIMS.md`, `CONTRIBUTORS.md`, `README.md`, `docs/research-continuation.md`, `index.html`, `registries/sources.json`).
  - **Every new ID collides on `main`:** `K38` and `C24` (`CLAIMS.md:235-236`) are already occupied on `main` by PR `#79` (CDR2/CDR2L atlas; `main` currently sits at `118` claims: `0 P / 42 V / 49 K / 27 C`, max sequential `K45` and `C26`). All eight new source IDs `S136`–`S143` (`registries/sources.json:1468-1563`) are also already occupied on `main` by PR `#79` (`main` currently has `163` sources running through `S176`).
  - `main` has also merged PR `#80` (`tools/export_claims_ledger.py` -> `registries/claims-ledger.json`, `tools/audit_checkers.py`), PR `#87` (Lean 4.35.0 formal module), and PR `#93`.

### Ready-to-Post Review (`REQUEST_CHANGES`)

> **Verdict: Request changes (rebase, ID renumbering, and post-`#80` ledger refresh required; assessment content is strong).**
>
> The substance of `docs/ecosystem-research-fit-2026-11-12.md` is thorough and epistemically disciplined: external commits are pinned to exact SHAs, `KNOWN` vs `CONJECTURE` boundaries and pattern-only vs code-adoption decisions are explicit, missing standalone licenses on `soko` / `finite-state-proofs` are flagged honestly, and all `7/7` changed files pass `tools/validate.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) and local integrity checks at `2b2c2e1f`.
>
> However, this branch cannot merge cleanly against current `main` (`4817821`) and now has full ID collisions with PRs `#79`–`#93`:
>
> 1. **Merge conflicts in 6/7 files:** `CLAIMS.md`, `CONTRIBUTORS.md`, `README.md`, `docs/research-continuation.md`, `index.html`, and `registries/sources.json` all conflict with current `main` (only `docs/ecosystem-research-fit-2026-11-12.md` is conflict-free).
> 2. **Claim ID collisions (`K38`, `C24`):** `CLAIMS.md:235-236` adds `K38` and `C24`, both of which are already assigned on `main` to PR `#79`'s CDR2/CDR2L evidence atlas (`main` now has `118` claims through `K45` and `C26`). Please renumber both claims to unused IDs after rebasing and update the cross-references in `docs/ecosystem-research-fit-2026-11-12.md:7-8,257`.
> 3. **Source ID collisions (`S136`–`S143`):** `registries/sources.json:1468-1563` adds `S136`–`S143`, all eight of which are already occupied on `main` (`main` now runs through `S176`). Please renumber to unused `S` IDs and update the references in `CLAIMS.md:235` and `docs/ecosystem-research-fit-2026-11-12.md:231,257`.
> 4. **Refresh post-`#80` integrity artifacts and ledger counts on rebase:** Rebase onto current `main`, regenerate `registries/claims-ledger.json` via `tools/export_claims_ledger.py`, update `CLAIMS.md` header counts and `index.html:244` from `main`'s current `118` baseline (rather than `101 -> 103`), and drop the stale `V02` `417`-test edit in favor of `main`'s current test count.
>
> *(Non-blocking note: `docs/ecosystem-research-fit-2026-11-12.md:251-268` preserves its `2026-11-13` snapshot against `0d8a9418` and links open `#78`, which is also `CONFLICTING`; keeping the historical inspection dated is fine once the ledger/source IDs are rebased.)*

---

## 2. `Foundation-0/f0#60` — `REQUEST_CHANGES`

### Verification Receipt
- **PR metadata:** `OPEN`, `isDraft=false` (despite PR body stating *"Draft. A person merges."*), `reviews=0`, `comments=0`, `baseRefName=review/F7-threads`, `baseRefOid=a61e2899fdb5634e0e60ac96cdc03ad38d8e50a8`, `head=a1ff71cfd9e68863a75b4595c9a0776f992c8568`, CI `check=SUCCESS`.
- **Base drift on `f0#58` (`review/F7-threads`):** `f0#58` has moved **12 commits** past `a61e2899` (`da98fbea`..`037ab74a`), explicitly remediating all 5 blocking items (`unit-point.md`, unified verdict labels, generated `checkers.md`, `checks/three/DERIVATIONS.md`, rerunnable gravity/neutrino checks) and adding commit `05603240` (`review-meta.md` + `checks/review-meta/pr60-rerun/` re-running `#60`'s own exploration checks). `@razi-exo` already reviewed `f0#58` at `037ab74a` and noted that `#60` covers only `a61e289`.
- **Exact file inventory (`7` files, `+742/-0`, `git diff --numstat` matches GitHub API `7/7`, `GHA_DIFF=0`):**
  - `A org/review/2026-11/science/pr58-addendum/EXPLORATION.md` (`+63/-0`, sha256 `cc629cfb46acffeb`)
  - `A org/review/2026-11/science/pr58-addendum/REVIEW.md` (`+73/-0`, sha256 `59ec466b12d37fd5`)
  - `A org/review/2026-11/science/pr58-addendum/checks/newton_short.out` (`+13/-0`, sha256 `790df5d7cbae72c7`)
  - `A org/review/2026-11/science/pr58-addendum/checks/newton_short.py` (`+62/-0`, sha256 `cf7ab5eb92ee1a6f`)
  - `A org/review/2026-11/science/pr58-addendum/checks/walls_and_flat.out` (`+11/-0`, sha256 `032cb6fa21a6e731`)
  - `A org/review/2026-11/science/pr58-addendum/checks/walls_and_flat.py` (`+77/-0`, sha256 `263247f37b57b653`)
  - `A org/review/2026-11/science/pr58-addendum/findings.json` (`+443/-0`, sha256 `a00810d7cfa625e5`)
- **Automated & independent verification:**
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` on all `7` PR files: `6/7 PASS`, **`1` FAIL** — `org/review/2026-11/science/pr58-addendum/checks/walls_and_flat.py:70` bare `assert neg==idx,(seed,neg,idx)` (`0` leaks, `0` CRLF, `0` JSON errors, `0` safety findings).
  - Repository `site.yml` `check` suite (`scripts/check_site.py`, `scripts/gate.py`, `tests/run_golden.py`, `tests/run_regressions.py`, `tests/run_gate_corruptions.py`, `tests/run_discussions.py`): **ALL PASS** across `-I -B`, `-I -O -B`, and `-I -B -W error`.
  - **Independent math verification (pure-stdlib 60-digit `decimal` + NumPy, zero `mpmath`/`scipy`):**
    - *All 11 equilibria (`newton_short.py:4-17` 5-decimal inputs and `n4_eleven_short.json`):* Converged to max residual `<= 1.59e-51`; matched all 11 rows of `newton_short.out` (`eig`, `neg == claimed_idx`, `shift`, `7` index-2, `4` index-1, `m2 - m1 = 3`, `min_dist = 0.002897` vs `0.0029`, all charges positive).
    - *Wall multigraph (`walls_and_flat.py` / `walls_and_flat.out`):* Independent pure-NumPy normalized RK4 gradient ascent from all 7 index-2 saddles along `+/- v_+` reproduced the exact multigraph `{(1, 2): 2, (0, 1): 1, (0, 2): 1, (0, 3): 1, (1, 3): 1, (2, 3): 1}` (`total walls: 7`), matching `walls_and_flat.out:3-11`.
    - *3-charge no-flat-point proof (`EXPLORATION.md:9-15`):* Verified exact — vanishing gradient $\sum (a_i r_i) u_i = 0$ with $a_i r_i > 0$ makes $u_1, u_2, u_3$ coplanar ($\dim \text{span} \le 2$), so $\sum a_i u_i u_i^T$ has rank $\le 2 < 3 = \text{rank}(\frac{A}{3} I_3)$.
    - *Code saturation counts (`EXPLORATION.md:49-51`):* Recomputed from `checks/codes/improved_cells.csv` (`2,879` rows) and `checks/codes/summary.json`: improvement steps `{1: 2440, 2: 430, 3: 8, 4: 1}`, stale-vs-own-closure `{7: 0, 8: 0, 9: 531}` — exact match.
    - **`EXPLORATION.md:17` vs `walls_and_flat.out:2` mismatch:** `EXPLORATION.md:17` states `[F] ... 8e-14 for four`, whereas committed `checks/walls_and_flat.out:2` (and `f0#58`'s own rerun `walls_rerun.out:2`) records `1.209e-12` (15× larger).
    - **`findings.json` vs `REVIEW.md:5` count discrepancy:** `findings.json` parses cleanly and holds all 12 passes (`9` in `prior_results`, `2` in `inline_results`, `1` `synthesis`) with `6` `[BLOCK]` and `22` `[MAJOR]` findings (priors 2 and 9 each filed a `[BLOCK]` for recurrence labels, which `REVIEW.md` collapsed into Item 2 = `5` blocking items, and `REVIEW.md:23` updated Item 3 for `a61e289` while `findings.json` retains the `cbfa5a6` synthesis). `findings.json` contains `38` scratch `/tmp/f0-pr58/...` and `/tmp/pr58-review/...` path strings (no personal paths or secrets).

### Ready-to-Post Review (`REQUEST_CHANGES`)

> **Verdict: Request changes — the underlying review record and exploration math are strong, with three concrete items to fix before landing on `review/F7-threads`.**
>
> All six repo `site.yml` checks pass locally under `-I -B`, `-I -O -B`, and `-I -B -W error`. Because `mpmath` and `scipy` are not installed in this review environment, `checks/newton_short.py` and `checks/walls_and_flat.py` were not executed verbatim; instead, the math was independently re-derived from scratch in pure-stdlib 60-digit `decimal` and NumPy:
> - All 11 equilibria from the 5-decimal `cfg`/`printed` table converge (max residual `<= 1.59e-51`), match every eigenvalue/index/shift line in `checks/newton_short.out`, give `7` index-2 and `4` index-1 (`m2 - m1 = 3`), and have min pairwise separation `0.002897` (`0.0029`).
> - Independent normalized RK4 gradient ascent from all 7 index-2 saddles reproduces the exact wall multigraph in `checks/walls_and_flat.out` (`(1, 2): 2`, all other 5 pairs `1`, `total walls: 7`).
> - The 3-charge no-flat-point tight-frame rank proof (`EXPLORATION.md:9-15`) is algebraically airtight, and the code-table saturation counts (`EXPLORATION.md:49-51`: `2440 / 430 / 8 / 1` across `2,879` rows, `531` GF(9) vs `0`/`0` GF(7)/GF(8)) match `improved_cells.csv` and `summary.json` exactly.
>
> **Items to fix before merge:**
> 1. **`EXPLORATION.md:17` `[F]` number contradicts `checks/walls_and_flat.out:2`:** Line 17 states `8e-14 for four`, whereas committed `checks/walls_and_flat.out:2` (and PR `#58`'s rerun `checks/review-meta/pr60-rerun/walls_rerun.out:2`) records `1.209e-12` (15× larger). Please update line 17 to `1.21e-12` so the `[F]` sentence matches the saved output.
> 2. **Bare `assert` on index verification (`checks/walls_and_flat.py:70`):** `assert neg==idx,(seed,neg,idx)` is silently stripped under `python3 -O` — the same checker defect this review itself catches on `#58`. Please replace with an explicit `if neg != idx: raise RuntimeError(...)`.
> 3. **Clarify snapshot status against live `review/F7-threads` (`037ab74a`):** This PR targets `review/F7-threads` and carries an unqualified `"Verdict: request changes"` at `REVIEW.md:5`, but `f0#58` has since advanced 12 commits past `a61e289` (`da98fbea`..`037ab74a`) addressing all five blocking items (and even citing `findings.json` from `review-meta.md`). Please add a brief header note in `REVIEW.md` clarifying whether this file is preserved as the frozen `a61e289` audit snapshot or refreshed for `037ab74a`.
>
> **Minor notes (non-blocking):**
> - `REVIEW.md:5` lists **five** blocking items while `findings.json:19` lists **6** `[BLOCK]` entries (priors 2 and 9 both filed a recurrence-label `[BLOCK]`, merged into Item 2 in `REVIEW.md`, and Item 3 reflects `a61e289` while `findings.json` holds `cbfa5a6`). A one-line note in `REVIEW.md:5-7` explaining the `6 -> 5` deduplication avoids confusion with `f0#58`'s `review-meta.md` (`6 blocking`).
> - PR body says *"Draft. A person merges."* while GitHub `isDraft` is `false`.

---

## 3. `Moissanite-Labs/statos#1` — `APPROVE`

### Verification Receipt
- **PR metadata:** `OPEN`, `isDraft=false`, `reviews=0`, `comments=0`, `base=b928091c70bc1ed6a27814c98e85cc77a2bd31a3` (`main`), `head=5a147c12547bb4ef306b44fbb330d687522b0393` (`research/weights-as-applications-foundation`), `mergeable=MERGEABLE`, `mergeStateStatus=BLOCKED` (strictly because org ruleset `27494833` requires `1` approving review and last-push approval; zero CI failures or conflicts).
- **Exact file inventory (`9` files, `+396/-2`, `git diff --numstat` matches GitHub API `9/9`, `GHA_DIFF=0`):**
  - `A CONTRIBUTING.md` (`+13/-0`, sha256 `485d185e460f26ac`)
  - `M README.md` (`+44/-2`, sha256 `4a7a641eee15fec1`)
  - `A docs/architecture.md` (`+64/-0`, sha256 `9a7d9de0af2f52e6`)
  - `A docs/roadmap.md` (`+34/-0`, sha256 `c2a20fd51ccab36d`)
  - `A docs/verification.md` (`+41/-0`, sha256 `b53dec139f4753be`)
  - `A docs/vision.md` (`+49/-0`, sha256 `fea79be5b1d5bc8c`)
  - `A examples/boolean-outcome.json` (`+32/-0`, sha256 `1bf41ae591c289eb`)
  - `A experiments/README.md` (`+55/-0`, sha256 `e22fff2106536f08`)
  - `A research/inkling-2-small.md` (`+64/-0`, sha256 `1173dac25ad7c780`)
- **Automated & independent checks:**
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` on all `9/9` PR files and full repo: `PASS` (`0` CRLF, `0` leaks, `0` JSON errors, `0` bare asserts, `0` safety findings).
  - Internal relative links and heading anchors across all `8` markdown files: `18/18` resolved (`0` broken files, `0` broken anchors).
  - `examples/boolean-outcome.json`: parses cleanly under strict JSON and aligns with `experiments/README.md` (`E001`: 4 minterm units, `>= 1` threshold, XOR weights `[0, 1, 1, 0]`, 5 seeds `[0, 1, 2, 3, 4]`, `1000` max optimizer steps, capabilities all `false`).
  - Independent exhaustive verification of `experiments/README.md:19`'s minterm formula `(2a-1)x + (2b-1)y + (1-a-b) >= 1`: verified algebraically as $1 - (a-x)^2 - (b-y)^2 \ge 1 \iff (x,y) = (a,b)$ and exhaustively checked in pure stdlib Python across all `16/16` `(pattern, input)` pairs and all `16` two-input Boolean functions (`64/64` exact checks; XOR example `True`).
  - Stack & cross-repo check: `Moissanite-Labs/statos#2` (`@orda-aska`, `MERGEABLE`/`CLEAN`) is stacked directly on `#1`'s head `5a147c12` (replacing `docs/roadmap.md` with root `ROADMAP.md`). Referenced PRs `Moissanite-Labs/synbios#54` (merged `2026-11-06T08:53Z`) and `aska-digital/ingestion#464` (merged `2026-11-12T08:57Z`) have merged since the `2026-11-06` draft timestamp (`ingestion#452` remains `OPEN`).

### Ready-to-Post Review (`APPROVE`)

> **Verdict: Approve.**
>
> Clean, disciplined M0 research foundation across all 9 files (`+396/-2`). Checked locally:
> - **Scope & epistemic honesty:** Clear separation between founding intent, design proposals, vendor-reported results (`research/inkling-2-small.md`), and unimplemented targets (`README.md:11`, `examples/boolean-outcome.json:2`). External cookbook references are pinned to commit `4a3a2829`, licensing gaps are explicit (`CONTRIBUTING.md:11`, `research/inkling-2-small.md:54-56`), and unverified leads like Bend are explicitly flagged (`docs/verification.md:41`).
> - **Links, schema & hygiene:** All `18/18` relative markdown links and heading anchors resolve cleanly, `examples/boolean-outcome.json` parses strictly and matches the `E001` protocol in `experiments/README.md`, and static hygiene checks pass with zero findings.
> - **E001 minterm construction (`experiments/README.md:19`):** Independently checked `(2a-1)x + (2b-1)y + (1 - a - b) >= 1` (`= 1 - (a-x)^2 - (b-y)^2`) across all `16/16` `(pattern, input)` pairs and all `16` two-input Boolean functions (`64/64` exact matches, including the XOR example in `examples/boolean-outcome.json`).
>
> **Non-blocking merge/follow-up notes:**
> 1. **Stacked PR `#2`:** `Moissanite-Labs/statos#2` is stacked directly on `5a147c12` (folding `docs/roadmap.md` into root `ROADMAP.md`); merge `#1` first (or rebase `#2` if squashing `#1`) so `#2`'s diff stays clean.
> 2. **Dated cross-repo links (`2026-11-06`):** `Moissanite-Labs/synbios#54` (`docs/architecture.md:60`) and `aska-digital/ingestion#464` (`research/inkling-2-small.md:5`) have since merged (`ingestion#452` remains open); accurate as dated `2026-11-06` records and easy to refresh later.
> 3. **License selection:** As noted in `CONTRIBUTING.md:11`, the repository currently has no distribution license; worth choosing one before landing `E001` implementation code (`M1`).
