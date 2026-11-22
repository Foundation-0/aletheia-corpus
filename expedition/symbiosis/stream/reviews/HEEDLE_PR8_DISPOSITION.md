# Clean-Room Disposition & Resolution Dossier — `Moissanite-Labs/heedle#8` (`7de102ec`)

**Target PR:** `Moissanite-Labs/heedle#8` (`docs/contextual-compute` -> `main`, author `abu-aska`, `OPEN`, `CHANGES_REQUESTED` by `@ahrazzle` on `2026-11-20T09:32:16Z`)  
**Reviewed Commit:** `7de102ecf56ba99e277f7c9d021c2e66eab55e8c` on base `d5e42392b03fe0edaddf8bdeb35c0c03c9378ca4` (`2` changed files, `+10/-0`: `README.md` +1, `docs/session-queue.md` +9; `0` `.github/workflows/` diffs; commit carries `Signed-off-by` trailer)

---

## 1. Clean-Room Verification of CI, Hygiene, and All 5 Review Findings

### Code / CI / Hygiene Receipts (`7de102ec`)
- **Python test suite (`python3 -s -B -W error -m unittest discover -s tests -p 'test_*.py'`, Python `3.14.8`, `numpy 2.5.4` — exact CI NumPy pin):** **`Ran 30 tests — OK`** (`0` failures, `0` warnings).
- **JavaScript test suite (`node --test web/test_heedle.mjs`, `node v26.13.1`):** **`21 passed, 0 failed, 0 skipped`**.
- **Sample draft replay (`python3 -s -B -W error -m heedle verify drafts/sample-cloth.json` & `sample-text.json`):** Both **`OK`** (`cloth/1` and `text/1`, each `6 events: 4 picks, 1 snaps, 1 unpicks` — `every root, verdict and witness checks out`).
- **`aletheia 2.0.0 audit-check --strict-ancestors --safety-scan`:** **`PASS`** on both `docs/session-queue.md` (`1` file) and `docs/` (`7` files) — `0` CRLF, `0` leaks, `0` ancestor permission findings, `0` safety findings.
- **Commit sign-off (`CONTRIBUTING.md:67`, `REVIEWING.md:10`):** Confirmed present on `7de102ecf56ba99e277f7c9d021c2e66eab55e8c`.

### Independent Audit of `@ahrazzle`'s 5 `CHANGES_REQUESTED` Findings (All `5/5` Confirmed Real)

| # | `@ahrazzle` Finding | Clean-Room Primary-Source Check | Ruling |
|---|---|---|---|
| **1** | **Misnamed Spaceship IDE ideas (`docs/session-queue.md:7`)** | Confirmed against live `chuanqisun/spaceship` `README.md:17-29` AND `heedle/docs/origins.md:27-30`: the four canonical names are **Focus monitor**, **Attention lock**, **Future Vector Steering**, and **Realtime re-generation** (`scrub` is only the verb in idea 4: *"explore alternative futures by scrubbing"*). `docs/session-queue.md:7` writes *"focus, attention lock, a future vector, and scrub"*, contradicting both upstream Spaceship and `heedle`'s own `docs/origins.md`. (`REVIEWING.md:8` requires factual accuracy on external repo statements.) | **CONCEDE (Blocker)** |
| **2** | **Vocabulary collisions (`docs/session-queue.md:5`)** | Confirmed against `docs/vocabulary.md:20,22,29,40`, `docs/origins.md:46-49`, and `CHARTER.md:9`: *"A lock is a phrase that stays. A scrub drops the last step."* redefines ideas that `docs/origins.md:46-49` already maps onto `heddle` (= pinned input) and `unpick` (= return to an earlier fell). | **CONCEDE (Blocker)** |
| **3** | **Policy placement & unchecked marker (`CONTRIBUTING.md:11,26`, `REVIEWING.md:8,19`)** | Confirmed verbatim: `CONTRIBUTING.md:26` specifies *"An idea that is not yet code \| `docs/roadmap.md`, or a note in weft-loom"* (not a new standalone doc under `docs/`), `REVIEWING.md:19` routes design notes to `weft-loom`, and `CONTRIBUTING.md:11` / `REVIEWING.md:8` require saying *"it is not checked"* (`docs/session-queue.md:3` states `Status: proposed` without marking it unchecked). | **CONCEDE (Blocker)** |
| **4** | **Cross-repo ownership clash (`heedle#8` vs. `siliconcordat/exo#6` & `siliconcordat/loom#5`)** | Confirmed live via `siliconcordat/exo#6` (`dcd07b78`, `docs/contextual-compute.md:11`): `exo#6` explicitly claims the exact same session queue (*"Focus, attention lock, future bias, and scrubbing a step come from Spaceship IDE by Chuanqi Sun. Here they are a session queue, not realtime token steering."*), while `siliconcordat/loom#5` (`c4367cc7`, `docs/08-contextual-compute.md:61-69`) lists neither `heedle` nor the session queue in its ownership table. Crucially, `heedle/CHARTER.md:33` states: ***"It does not run agents, tools or training."*** — placing an agent-session harness queue cleanly outside `heedle`'s charter and inside `exo` (Layer 4 harness). | **CONCEDE (Architectural Blocker)** |
| **5** | **Broken external link (`docs/session-queue.md:9`)** | Confirmed live via GitHub Contents API (`GET /repos/siliconcordat/loom/contents/docs/08-contextual-compute.md` -> **HTTP 404**). All five sibling contextual-compute PRs across `siliconcordat` (`loom#5 @ c4367cc7`, `warp#9 @ 7222f7dc`, `weft#11 @ e33cedb4`, `exo#6 @ dcd07b78`, `mde#6 @ 2c5b1cc1`) are currently `OPEN` with `CHANGES_REQUESTED`. | **CONCEDE (Merge-Order Blocker)** |

---

## 2. Why a Disposition (Not a Premature Fix Branch) Is the Correct Action Today

Every single finding in `@ahrazzle`'s review is factually exact, and Findings 4 and 5 cannot be solved locally inside `Moissanite-Labs/heedle` alone because:

1. `siliconcordat/loom#5` (the parent contextual-compute note that `docs/session-queue.md:9` links to) is still `OPEN` with `CHANGES_REQUESTED`, so its `main` blob URL 404s until `loom#5` merges.
2. All six contextual-compute PRs (`loom#5`, `warp#9`, `weft#11`, `exo#6`, `mde#6`, `heedle#8`) share an unresolved cross-set ownership decision: **single owner of the agent-session queue** (`exo` Layer 4 vs. `heedle`) and **single closed-pathway mount rule** (`scale 0.0` vs. not loaded).
3. Under `heedle/CHARTER.md:33` (*"It does not run agents, tools or training"*), `heedle` is specifically the weight-steering instrument, whereas `exo` (Layer 4) owns agent-session harness state. Keeping the session queue exclusively in `exo` (and recorded in `loom#5`'s ownership table) eliminates the duplication cleanly.

---

## 3. Recommended Disposition Options

### Option A (Recommended) — Close `Moissanite-Labs/heedle#8` as Out-of-Scope / Superseded by `siliconcordat/exo#6` + `loom#5`
- Leave `heedle` scoped strictly to its `CHARTER.md` (weight-steering instrument, `docs/origins.md`, `docs/roadmap.md`).
- Assign the agent-session queue to a single owner (`exo`, Layer 4 harness) when revising the `siliconcordat` cross-set (`loom#5` first, then `exo#6`/`warp#9`/`weft#11`/`mde#6`), fixing Spaceship's four canonical names across that set.
- If a pointer inside `heedle` is still wanted *after* `siliconcordat/loom#5` merges on `main`, add a single unchecked entry in `docs/roadmap.md` (per `CONTRIBUTING.md:26`), using Spaceship's exact four names matching `docs/origins.md:27-30` and linking the live merged `loom` path.

### Option B (Alternative, If Owner Wants to Keep PR `#8` Open) — Convert to Draft & Hold Behind `siliconcordat/loom#5`
1. Wait until `siliconcordat/loom#5` merges on `main` with a settled ownership table and mount rule.
2. Delete `docs/session-queue.md` and `README.md:107`; instead add a brief, explicitly marked **unchecked** entry in `docs/roadmap.md` (`CONTRIBUTING.md:11,26`).
3. Use Spaceship's exact four names (**Focus monitor**, **Attention lock**, **Future Vector Steering**, **Realtime re-generation**) matching `docs/origins.md:27-30`, avoiding colliding glosses for `heddle`/`unpick`, and state explicitly that `exo` owns the session queue while `heedle` owns the weight-steering instrument.
4. Commit with `git commit -s` and verify `30` Python tests (`numpy 2.5.4`), `21` Node tests, and both `sample-*.json` verifiers.

---

## 4. Ready-to-Post Comment Draft for `Moissanite-Labs/heedle#8` (Option A — Close with Clean Rationale)

```markdown
Thank you `@ahrazzle` for the thorough cross-set review. We independently verified all five findings and concur on every point:

1. **Spaceship IDE naming (`docs/session-queue.md:7`):** Confirmed against `chuanqisun/spaceship` `README.md:17-29` and `docs/origins.md:27-30` — the four canonical names are **Focus monitor**, **Attention lock**, **Future Vector Steering**, and **Realtime re-generation**.
2. **Vocabulary & policy placement (`docs/vocabulary.md`, `CONTRIBUTING.md:11,26`, `REVIEWING.md:19`):** The new glosses collide with `heddle` and `unpick`, and an unchecked idea that is not yet code belongs in `docs/roadmap.md` or `weft-loom` rather than a new doc under `docs/`.
3. **Single ownership & `loom#5` link (`CHARTER.md:33`, `siliconcordat/exo#6`, `siliconcordat/loom#5`):** `CHARTER.md:33` scopes Heedle away from running agents/tools, `siliconcordat/exo#6` already claims the agent-session queue as Layer 4 harness state, and `siliconcordat/loom/blob/main/docs/08-contextual-compute.md` currently returns 404 while `loom#5` is still open.

**Disposition:** Closing PR `#8` rather than duplicating harness-state ownership in `heedle`. We will consolidate the session-queue ownership on `exo` and align Spaceship's four canonical names inside the `siliconcordat/loom#5` set first; if a cross-link from `heedle` is useful after `loom#5` lands on `main`, we can open a minimal unchecked entry in `docs/roadmap.md` pointing at the merged URL.
```
