# Collaborator PR Review Dossier — Wave 2

- **Prepared:** 2026-11-23 UTC
- **Scope:** Clean-room, read-only executable and claim-to-witness audit across 6 collaborator PRs (`Moissanite-Labs/siliquant#47`, `Moissanite-Labs/siliquant#45`, `Foundation-0/aletheia#16`, `Foundation-0/aletheia#22`, `Foundation-0/cave-expedition#14`, `Foundation-0/cave-expedition#15`).
- **Repo Visibility Check:** `isPrivate=false` confirmed live via GitHub API on all three repositories (`Moissanite-Labs/siliquant`, `Foundation-0/aletheia`, `Foundation-0/cave-expedition`).
- **GitHub Write Guarantee:** Zero GitHub writes performed during audit; all ready-to-post review bodies are staged below for coordinator/maintainer posting.

---

## Executive Disposition Matrix (Live GitHub State as of 2026-11-23T06:11Z)

| # | Repository & PR | Author | Live State | Head SHA | Recommended Action | Top Verified Findings |
|---|---|---|---|---|---|---|
| 1 | `Moissanite-Labs/siliquant#47` | `@ahrazzle` | `OPEN` (Ready) | `ea3c81e5` | **`REQUEST_CHANGES`** *(pre-data!)* | `SQ47-01` [HIGH] `gemma-3-4b-it` vs `gemma-4-E4B-it` / `8 GB` vs `~15 GB` conflation; `SQ47-02` [HIGH] `P7` bridge reference (`0.0747` on `build_eval_text.py`) vs `wikitext-2`/`Python source`; `SQ47-03` [MED] quantitative tolerances for `P6`/`P7`/`P11`, `PR #46` `centred` + `PR #41` `SQ41-01` float16-before-turn ghost warning, `4.005`/`5.005` scale rule. |
| 2 | `Moissanite-Labs/siliquant#45` | `@orda-aska` | `OPEN` (Ready) | `007b1cbf` | **`REQUEST_CHANGES`** | `SQ45-01` [HIGH] swapped `VE832:16` and `VE8R:32` definitions in Gemma table; `SQ45-02` [MED] inaccurate "blocked by GitHub's mergeable state" for `#35`/`#36` (both `MERGEABLE`, `merge-tree RC=0`, blocked on `CHANGES_REQUESTED`) + partial open PR table; `SQ45-03` [LOW-MED] `4.0B` active-weight roofline assumption vs `7.5B` heading, packed-codec phrasing vs `#35`/`#36`, `gcc_native` baseline note. |
| 3 | `Foundation-0/aletheia#16` | `@ahrazzle` | **`MERGED`** (`05:02:56Z`) | `6b162535` (merge `ca3db27c`) | **Skip (`MERGED`)** | Confirmed merged into `main @ 3e1c6a53`; no review required. |
| 4 | `Foundation-0/aletheia#22` | `@ahrazzle` | `OPEN` (**Draft**) | `ae49f511` | **`COMMENT`** *(Draft PR)* | `45/45 OK` ×3 `-I` parity, `run_demo.py` ×2 parity, `5/5` `merge-tree RC=0`, `twin-check DRIFT=0`, `10/10` touched files `audit-check --safety-scan PASS`. **2 catches:** `AL22-01` [MED] `AUDIT-006R` labeled `N1` citing `rulings.json` whereas `twoloop-stack` `F4` (`SEAM-06`/`warp#15`) and `F5` (`1/360` trace-slack) are both **`N0`** (and `biology:49` still calls `1/360` an "exact critical noise-slack ceiling"); `AL22-02` [LOW-MED] `mathematics:53` omits matching `AUDIT-020R` `N0`-mechanism / `N1`-at-most qualifier from `THEORY.md:74`. |
| 5 | `Foundation-0/cave-expedition#14` | `@ahrazzle` | **`CLOSED`** (unmerged, Draft, `05:38:55Z`) | `2baf5b85` | **Skip (`CLOSED`)** *(optional reopen note)* | Auto-closed `2s` after base PR `#12` (`feat/ci-check003-20261122`) merged (`05:38:53Z`). Live `main` `verify.yml` ALREADY upgraded to `permissions: contents: read`, `timeout-minutes: 10`, `workflow_dispatch:`, and `cmp` byte-parity, **but still restricts `push: branches: [main]`**. Do not rebase `#14`'s old file; open a fresh 1-line edit on `main`. |
| 6 | `Foundation-0/cave-expedition#15` | `@ahrazzle` | **`CLOSED`** (unmerged, Draft, `05:39:13Z`) | `378304b5` | **Skip (`CLOSED`)** *(optional reopen note)* | Auto-closed `2s` after base PR `#13` (`fix/doc-drift-20261122`) merged (`05:39:11Z`). `.github/workflows/twin-coherence.yml` is NOT on `main` yet. Verified both skip path (`aletheia main` -> `RC=2`) and active path (`aletheia#19 @ a4b6f884` + `cave main` -> `RC=0`, `OK=5, DRIFT=0, PENDING=4`). Reopen against `main` with `permissions: contents: read`, `timeout-minutes: 10`, and explicit note on PEP 517 `setuptools` build-isolation / floating `aletheia` ref. |

---

## 1. `Moissanite-Labs/siliquant#47` — *Preregistration: integer ball on Gemma* (`@ahrazzle`, Ready PR)

### Clean-Room Verification Summary
- **Provenance:** `HEAD=ea3c81e5a2eb38c621fa0becb9851e8cd383c7f4`, `TREE=c0b92a0ca6fedf2f97595a859f7696778c579d0f`, `BASE=main (fa5f397f)`, `GHA_DIFF=0`, `isDraft=false`.
- **Touched Files (`1`):** `experiments/model-output-gemma-ball-2026-11-23/PREREG.md` (`116` L, `6,246` B, `sha256: 551af68f4bbda8ab30238b118b8cbc179e6d87f5428a6406361c98c7768762c0`).
- **Executable Checks:**
  - `aletheia v2.0.0 audit-check experiments/model-output-gemma-ball-2026-11-23/PREREG.md --strict-ancestors --safety-scan`: **`PASS`** (`0` findings).
  - `git merge-tree --write-tree`: **`15/15 RC=0`** against `origin/main` and all open PRs (`#24`–`#46`).
  - Repo check scripts (`checks/check_claims.py`, `checks/number_trace.py`, `checks/plan_before_data.py`): **`3/3 RC=0`** across `-B`, `-O -B`, and `-B -W error`.
- **Recommendation:** **`REQUEST_CHANGES`** before data collection begins — catching these three protocol issues while `PREREG.md` is still pre-data prevents an invalid bridge comparison and ambiguous verdict scoring.

### Ready-to-Post GitHub Review Body (`siliquant#47` — `REQUEST_CHANGES`)

```markdown
Clean-room pre-data review of `experiments/model-output-gemma-ball-2026-11-23/PREREG.md` at `ea3c81e5` (`checks/*.py` 3/3 pass across `-B`, `-O -B`, `-B -W error`; `15/15` merge-tree clean against `main` and open PRs; `aletheia audit-check --strict-ancestors --safety-scan` PASS).

Strong preregistration discipline ("plan before data", one-layer pilot gate, zero-codeword verification step, explicit negative-result reporting). Before data is collected, please fix two high-impact protocol ambiguities and tighten three falsifiability / harness details:

### 1. [HIGH] Conflated 4B model identity and 16-bit RAM footprint (`PREREG.md:18, 25, 31`)
- Row 4 of **Models to test** (`L18`) lists:
  `Gemma 3 4B, gemma-3-4b-it, the original run model, gemma-4-E4B-it | About 8 GB for the text weights`
  and `L25` / `L31` identify the primary model as `gemma-4-E4B-it, 7.5B weights, 294 block matrices`.
- `gemma-3-4b-it` and `gemma-4-E4B-it` are distinct models, and `gemma-4-E4B-it` is **not** ~8 GB at 16-bit overall: committed `experiments/model-output-gemma-e4b-2026-11-15/README.md:3,23` records `7.5B` total weights (`3.95B` in 294 block matrices ≈ `7.9 GB` + `3.49B` in token/embedding tables ≈ `7.0 GB` = **~15 GB at 16-bit**).
- **Fix:** Separate `gemma-3-4b-it` and `gemma-4-E4B-it` into distinct rows (or state explicitly which one is tested in this run) and list `gemma-4-E4B-it`'s full 16-bit memory footprint (`~15 GB` total: `~7.9 GB` block matrices + `~7.0 GB` token tables) so the RAM budget matches the "reference plus rounded model plus OS/activations" note at `L23`.

### 2. [HIGH] Bridge reference / evaluation-text mismatch breaks `P7` (`PREREG.md:33, 38, 77`)
- `L33` designates the 8-bit file from the original Gemma run as the *"bridge to the E8 figure of 0.075"* (`VE832:16 = 0.0747` in `experiments/model-output-gemma-e4b-2026-11-15/results.out`), and `P7` (`L77`) predicts *"E8 through the same program lands close to the bridge figure after reference alignment."*
- However, `L38` sets the texts to `wikitext-2 test` and `Python source`, whereas the committed `0.0747` figure was scored on **`harness/build_eval_text.py`** (`llama.cpp @ 427291b` docs+code text, `40` passages = `10,200` positions, per `experiments/model-output-gemma-e4b-2026-11-15/README.md:25`).
- Scoring on `wikitext-2` against an 8-bit reference cannot align apples-to-apples with a `build_eval_text.py` `0.0747` number.
- **Fix:** Specify that the bridge arm (`P7`) runs on the exact same `eval.txt` (`harness/build_eval_text.py`, `10,200` positions) used in `2026-11-15`, or decouple `P7` from the `0.075` figure and define a separate bridge-text check.

### 3. [MED] Pre-data pass/fail thresholds & known harness traps (`PREREG.md:44, 54, 74-81, 89`)
- **Quantitative verdict bounds (`P6`, `P7`, `P11`):** Before data arrives, pin numerical pass/fail tolerances for *"lowers error concentrated in the ten loud columns"* (`P6`), *"lands close to the bridge figure"* (`P7`), and *"within the band recorded for the ball runs"* (`P11`, e.g., citing `experiments/mmlu-subset-2026-11-18/README.md:19`'s `-0.70` to `+0.15` pts / `< 1.5` SE band). Also note for `P4`/`P6` that committed `experiments/loud-columns-2026-11-18/README.md:7` already tested Gemma loud columns (finding the top-10 units carried only `0.05%` of damage, and loud columns + imatrix added zero gain on SmolLM2/Qwen2.5: `0.0279 vs 0.0282` and `0.0222 vs 0.0227`) — anchoring the expected effect size pre-data makes `P4`/`P6` much cleaner tests.
- **Zero-codeword & Hadamard-E8 harness traps (`L54`, `L89`):** In `Step 3`, cross-reference PR `#46` (`centred: bool = True`/`False`, Refs `#16`) for the ball zero codeword, AND if the **Hadamard-turned E8** arm (`L54`) runs on Gemma, note the `PR #41` `SQ41-01` trap in `harness/tq.py:315` (casting `R*t` to `float16` before `turn()` causes `42%–48%` non-zero ghosts on zero-centred Voronoi E8) so that bug isn't imported into the Gemma run.
- **Continuity cell scaling & unread matrices (`L44`, `L31`):** In the original Gemma run, `4.005` (`VE8R:16`) and `5.005` (`VE8R:32`) used **per-row (`R`)** scales rather than per-block scales (`32`/`128` at `4.5` bits); please pin the exact group-size/scale rule for the `4.005`/`5.005` ball continuity cells. Also worth noting that `18/42` `attn_k`/`attn_v` matrices in `gemma-4-E4B-it` are never read by `llama.cpp` (`README.md:45`), so counted-vs-active weight accounting stays explicit.
```

---

## 2. `Moissanite-Labs/siliquant#45` — *docs: status dashboard for latest results, open PRs, and TPU v5e roofline* (`@orda-aska`, Ready PR)

### Clean-Room Verification Summary
- **Provenance:** `HEAD=007b1cbf197e0e2d03741f5a7d12ac826c71042d`, `TREE=926b099366cbea10825b0b5b2d90bff2d1f98f8c`, `BASE=main (fa5f397f)`, `GHA_DIFF=0`, `isDraft=false`.
- **Touched Files (`1`):** `docs/status/index.html` (`148` L, `12,907` B, `sha256: 404b46579d28215aefd55741e6dcc7b201bb40adf98c22ce55dcb1b88353e336`).
- **Executable Checks:**
  - `aletheia v2.0.0 audit-check docs/status/index.html --strict-ancestors --safety-scan`: **`PASS`** (`0` findings).
  - `git merge-tree --write-tree`: **`15/15 RC=0`** against `origin/main` and all open PRs (`#24`–`#47`).
  - Repo check scripts (`checks/*.py`): **`3/3 RC=0`** across `-B`, `-O -B`, and `-B -W error`.
- **Claim-to-Witness Audit:**
  - **Verified Exact:** PR `#41` KL numbers (`0.018875/0.033348`, `0.051522/0.083761`, `0.036038/0.043179`, `-20.2` errors), Gemma `results.out` numbers (`0.1173/89.40`, `0.0689/91.79`, `0.0747/91.57`, `0.0593/92.32`, `10 of 18`, `~0.75` pooled rank correlation), TPU v5e roofline (`102.4 / 341.3 / 364.0 / 366.4`, `2.235 GB` vs `2.400 GB`, `1.07x`, `measured_kernel_tok_s_present: false`), PR `#36` (`6,178`, `34.8`, `177.6x`, `63.0`, `98.1x`, `68–75%`, `2–3%`, `41 of 41`), PR `#35` (`620.9 -> 70.8 KB`, `46–65 M w/s/c`, `689–1,233x`), PR `#44` (`74 of 74`).
  - **Factual Defects Found:** `SQ45-01` [HIGH] (`L78–79`), `SQ45-02` [MED] (`L114–115, 123`), `SQ45-03` [LOW-MED] (`L67, 71, 93, 98, 140`).
- **Recommendation:** **`REQUEST_CHANGES`** for three crisp factual corrections.

### Ready-to-Post GitHub Review Body (`siliquant#45` — `REQUEST_CHANGES`)

```markdown
Clean-room claim-to-witness audit of `docs/status/index.html` at `007b1cbf` (`checks/*.py` 3/3 pass across `-B`, `-O -B`, `-B -W error`; `15/15` merge-tree clean; `aletheia audit-check --strict-ancestors --safety-scan` PASS).

Almost all quantitative figures match their committed source witnesses cleanly (PR `#41` KL tables and 3.0-bit `-20.2` errors note, Gemma `results.out` numbers, `AUDIT-103R2` TPU v5e ceilings `102.4 / 341.3 / 364.0 / 366.4` and `measured_kernel_tok_s_present: false`, PR `#35` / `#36` / `#44` metrics). Three factual items need fixing before merge:

### 1. [HIGH] Incorrect `VE832:16` and `VE8R:32` arm descriptions in Gemma table (`docs/status/index.html:78-79`)
- **Line 78** describes `VE832:16` as *"E8, one scale per 16 weights, with balancing"*.
  - Per `experiments/model-output-gemma-e4b-2026-11-15/README.md` and `results.out`, **`32`** is the group size (**one scale per 32 weights**) and **`16`** is `q = 16` levels per coordinate (no `D+` balancing).
- **Line 79** describes `VE8R:32` as *"E8 balanced, one scale per 32 weights"*.
  - **`R`** is **one scale per row** (per-row scaling) and **`32`** is `q = 32` levels per coordinate (no `D+` balancing).
- **Fix:** Correct `L78` to *"Voronoi E8, one scale per 32 weights, 16 levels/coord (`VE832:16`)"* and `L79` to *"Voronoi E8, one scale per row, 32 levels/coord (`VE8R:32`)"*.

### 2. [MED] Misleading "blocked by GitHub's mergeable state" note for `#35`/`#36` & partial PR table (`docs/status/index.html:114-115, 123`)
- **Line 123** states: *"PR #35 and #36 are reported as blocked by GitHub's mergeable state."*
- Live GitHub state shows both `#35` and `#36` have `mergeable: MERGEABLE` (zero git merge conflicts; `git merge-tree RC=0` against `main`). Their `mergeStateStatus: BLOCKED` is solely due to `reviewDecision: CHANGES_REQUESTED` — the exact same review-gate status currently held by `#41` (which also has `CHANGES_REQUESTED`), while `#42`–`#47` are `BLOCKED` on `REVIEW_REQUIRED`.
- Also note the table omits several open PRs (`#24`, `#26`, `#28`, `#31`, `#38`, `#46`, `#47`).
- **Fix:** Replace *"blocked by GitHub's mergeable state"* with *"open with changes requested (git-mergeable, no merge conflicts)"*, align `#41`'s badge with its live review state, and label the table explicitly as *"Selected pull requests"* (or add the remaining open PRs).

### 3. [LOW-MED] Clarify `4.0B` active-weight roofline denominator and packed-codec scope (`docs/status/index.html:67, 71, 93, 98, 140`)
- **Active-weight denominator (`L71` vs `L93`):** `L71` introduces Gemma-4-E4B as `7.5B weights`, while `L93` reports `2.235 GB` (`4.47` bpw) vs `2.400 GB` (`4.80` bpw) per token. Those byte counts come from `AUDIT-103R2`'s **`4.0B` active parameters** (`4.0e9 * 4.47 / 8 = 2.235 GB`). Stating *"4.0B active weights"* explicitly on `L93` prevents a reader from checking `7.5B * 4.47 / 8 = 4.19 GB` and thinking the arithmetic is off.
- **Packed-codec phrasing (`L67`, `L140`):** *"No packed format or decoder yet exists for the turned E8 lattice"* should qualify *"on `main` / wired into `shape/ballpack.py`"*, since open PRs `#35` (`E8^4`) and `#36` (`E8_Had` 136-bit / 88-bit) already ship standalone C11 packed codecs and decoders (listed directly above on `L99–104`).
- **CPU baseline (`L98`):** Optional precision note that the `6,178 M w/s` reference in PR `#36` is `gcc_native` at `4.500` bpw.
```

---

## 3. `Foundation-0/aletheia#16` — *fix(parsing): whole-token audit log checks, finite strict JSON, typed Ring-0 lock* (`@ahrazzle`)

- **Verified Live Status:** **`MERGED`** at `2026-11-23T05:02:56Z` (`headRefOid=6b162535890427f5a1f84303be610b35e9aabd4e`, `mergeCommit=ca3db27c88db543c4e122ad9390bd33de2a08620`, `reviewDecision=APPROVED`).
- **Action:** No review needed.

---

## 4. `Foundation-0/aletheia#22` — *fix(labels): match every novelty label to the outside check's ruling* (`@ahrazzle`, **Draft PR**)

### Clean-Room Verification Summary
- **Provenance:** `HEAD=ae49f511814bdb5b49d3ceb908d495f4cd245b77`, `TREE=6794341c9a6644e7245484c92ec52e4496c06825`, `MERGE_BASE=c806a9604ad9ce1be19767d70296dd6055bfdbab`, `1` commit, `10` files (`+37/-34`), `GHA_DIFF=0`, `isDraft=true`, `mergeable=MERGEABLE`.
- **Touched File Manifest (`wc -lc` & SHA-256):**
  - `THEORY.md` (`159` L, `26,563` B): `0e7f8f3f92d3379d883dca245b0d1e12ea5d9d450c33a8f9f4cc7bc243da3414`
  - `domains/biology-and-life-sciences.md` (`122` L, `14,013` B): `f7e06dfdc664029f0063cc1f77f5df13ac3090fa2bc6a0250f8e39c8d4ecb97b`
  - `domains/computer-science-and-systems.md` (`129` L, `15,584` B): `839fbe484bb8d0d1b630fc00bc66db3d7a3a726a932e1596ed4eff4a9099ff48`
  - `domains/empirical-data-and-complex-systems.md` (`85` L, `15,303` B): `94d7dbb589b97e4b906a5dd1e31c8ceabe54a02798e4e71aa0aabbc8da8f487d`
  - `domains/materials-geometry-and-engineering.md` (`125` L, `18,703` B): `fc01f742ce97c9536043b7a53050bc602cd686abfdc41d35d4e1561fdb8c5f99`
  - `domains/mathematics-and-formal-proof.md` (`156` L, `23,019` B): `f6757ad1d4f995e41d866dd7b8e0e14dd6a05158713b774299bcf230507eb2c4`
  - `domains/theoretical-and-computational-physics.md` (`97` L, `19,178` B): `7d980117ac3cb251b718d3749f0a20f0a2043537393f18f702ab568c247920ca`
  - `evidence/cave-expedition-case-study.md` (`90` L, `16,945` B): `4e596a14b9e54ac792d575e0ca93ec3f4aab0c37e60419fe39e0164f474e24e4`
  - `examples/worked_resonance_cycle/README.md` (`55` L, `7,214` B): `4e3e275f4ed53fd803f1d6585e0da4ee1b93a77c963abaa72d84d0b45f935d90`
  - `examples/worked_resonance_cycle/run_demo.py` (`1,182` L, `48,130` B): `e3c60035b35b229d4f05afe93d280f1a7e18e189e9c76ee46417012bef036461`
- **Executable Verification:**
  - `tests/run_all.py`: **`45/45 OK`** across `-I -B`, `-I -O -B`, and `-I -B -W error`, bit-identical stdout (`sha256: 381ef7cce847d77ebe84c6b5716507556af2f88a201e21a1fa1b9c3b1cc9bab2`).
  - `examples/worked_resonance_cycle/run_demo.py`: **`RC=0`** across `-I -O -B -W error` and `-I -B -W error`, bit-identical stdout (`sha256: 0d34af2f39fb19fea39fc3c2b01b980141428bec404118cb75febe944bc1c3be`).
  - `aletheia audit-check . --strict-ancestors`: **`PASS`** (`88` files, `0` errors); `audit-check <file> --strict-ancestors --safety-scan`: **`10/10 PASS`** on all touched files.
  - `git merge-tree --write-tree`: **`5/5 RC=0`** against `origin/main` and `#14`, `#19`, `#20`, `#21`.
  - Cross-repo `aletheia#19` (`a4b6f884`) `twin-check` against `aletheia#22` + `cave-expedition`: **`RC=0`** (`OK=4, DRIFT=0, PENDING=5`), confirming `#22` introduces zero `twin-check` drift.
- **Recommendation:** **`COMMENT`** (Draft PR — never `APPROVE` or `REQUEST_CHANGES` on Draft PRs).

### Ready-to-Post GitHub Review Body (`aletheia#22` — `COMMENT`)

```markdown
Clean-room check of Draft PR `#22` at `ae49f511` against `Foundation-0/cave-expedition#4` (`verification/outside/rulings.json` at `1b147b84`):

- **Parity & hygiene verified:** `tests/run_all.py` passes **`45/45 OK`** across `-I -B`, `-I -O -B`, and `-I -B -W error` with bit-identical output (`381ef7cc...`); `examples/worked_resonance_cycle/run_demo.py` passes bit-identically across `-I -O -B -W error` and `-I -B -W error` (`0d34af2f...`); `audit-check . --strict-ancestors` passes (`88` files) and `--safety-scan` passes on all `10/10` touched files; `5/5` `git merge-tree` clean against `main` and `#14`/`#19`/`#20`/`#21`; live `aletheia#19` `twin-check` against this branch reports `DRIFT=0`.
- **Ruling alignment verified** for `AUDIT-002`, `AUDIT-004` Part A, `AUDIT-009`, `AUDIT-010` Thms A/B, `AUDIT-011R`, `AUDIT-014`, `AUDIT-017`, `AUDIT-018`, `AUDIT-019`, and `THEORY.md:74`.

Two concrete discrepancies against `verification/outside/rulings.json` worth fixing before moving out of Draft:

### 1. [MED] `AUDIT-006R` is ruled `N0` (not `N1`) in `rulings.json` (`twoloop-stack` `F4` & `F5`)
- Both `domains/biology-and-life-sciences.md:120` (*`project-asma` 3-component trace-slack sensitivity law ($\Delta t^* = 1/360$) + Portal 11 ...*) and `domains/computer-science-and-systems.md:127` (*Hardened canonical R3/direct-API TCB + `SEAM-06` `warp#15` stacked-adapter Gram...*) relabel `AUDIT-006R` as **`N1`** citing `(outside check: Foundation-0/cave-expedition#4, verification/outside/rulings.json)`.
- In `rulings.json` under `twoloop-stack`:
  - **`F4`** (`SEAM-06` / `warp#15` stacked-adapter Gram): *"Label **`N0`** (credit docs/10 5.1 and warp#15)."*
  - **`F5`** (`project-asma` Check 4 trace-slack threshold `5 tau < w^2/q = 1/360`): *"Label **`N0`** (first-order perturbation estimate), with oracle class corrected from 'exact law' to 'certified sufficient condition'."* (The `N1` rulings `F1`–`F3` belong to `AUDIT-005`, and Portal 11 `PGL(2)` Möbius invariants were not covered by `twoloop-stack`.)
- Related wording on `domains/biology-and-life-sciences.md:49` still calls $\Delta t^* = \|P\|_F^2/(2t) = 1/360$ an **"exact critical noise-slack ceiling"** (`AUDIT-006R`), whereas `twoloop-stack F5` explicitly corrects it to a conservative first-order sufficient threshold (exact worst-case crossing $T\tau^* = (43 - \sqrt{1838})/44 \approx 0.0029113$, `4.8%` above `1/360`).
- **Suggestion:** Relabel the two `AUDIT-006R` bullet points to `N0` for the `twoloop-stack`-covered claims (`SEAM-06` and Check 4 trace-slack, noting Portal 11 was outside the `twoloop-stack` check) and soften `biology:49` from "exact critical noise-slack ceiling" to "certified first-order sufficient noise-slack threshold".

### 2. [LOW-MED] Matching `AUDIT-020R` obstruction qualifier in `domains/mathematics-and-formal-proof.md:53`
- `THEORY.md:74` cleanly adds *"The outside check rates the two fold obstructions (`AUDIT-017`, `AUDIT-020R`) `N0` in mechanism, with `N1` at most for the $F_{16}$ case"*, and `domains/mathematics-and-formal-proof.md:52` adds the matching `N0` note for `AUDIT-017` — but the immediately following bullet `domains/mathematics-and-formal-proof.md:53` (`AUDIT-020R` Irreducible Root-Graph Obstruction) does not yet carry the matching `F6` qualifier (`N0` in mechanism, `N1` at most as a recorded obstruction).
- (Minor: `domains/mathematics-and-formal-proof.md:29` drops `landmark` on `AUDIT-017` cleanly, and adding the outside-check pointer there too keeps it consistent with `L52` and `L114`. Note also for scope clarity that `README.md:159` and `evidence/symbiosis-*.md` retain `N2 CONFIRMED` only on `AUDIT-023..047R`, which lie outside `cave-expedition#4`'s `AUDIT-001..020R` scope.)
```

---

## 5. `Foundation-0/cave-expedition#14` — *fix(ci): run the check on every push and pull request* (`@ahrazzle`, **`CLOSED` Unmerged**)

### Clean-Room Verification Summary
- **Live GitHub Status:** **`CLOSED` (unmerged)** at `2026-11-23T05:38:55Z` (`isDraft=true`, `mergeable=CONFLICTING`, `mergeStateStatus=DIRTY`).
- **Root Cause of Auto-Close:** `#14` (`HEAD=2baf5b85a2c2d7b5a17dd4a35ab659a05e2b4cf5`, `TREE=73700f6ee29c1ef5d97c27887b3fa1e2d320da58`) was stacked on `baseRefName: feat/ci-check003-20261122` (PR `#12`). When `#12` (`65c35a1e`) merged into `main` at `2026-11-23T05:38:53Z` and its branch was deleted, GitHub auto-closed `#14` `2` seconds later!
- **Executable Verification on `#14`:**
  - `.github/workflows/verify.yml` (`17` L, `448` B, `sha256: 833afeb1907a8c4addd61d8315efabc0144a47e103074c17e268c29d893ed873`): `aletheia audit-check --strict-ancestors --safety-scan PASS`.
  - `verification/checks/check_003_seam01_ropt.py`: **`3/3 RC=0`** across `-I -B`, `-I -O -B`, and `-I -B -W error`, bit-identical stdout (`sha256: c00ad70189f376b34ba5fae253df0fd1c3b211ecd5bffb51b81fced27fcdc855`).
  - `git merge-tree --write-tree` vs live `origin/main`: **`CONFLICT (add/add)`** on `.github/workflows/verify.yml` (because merged `#12 @ 65c35a1e` evolved beyond `#14`'s parent `95d97b66` to add `workflow_dispatch:`, `permissions: contents: read`, `timeout-minutes: 10`, and `cmp` byte-parity!).
- **Key Operational Catch:** Live `main`'s `.github/workflows/verify.yml` **still restricts `push:` to `branches: [main]`**, so the every-branch push trigger gap `#14` aimed to close is **still open on `main`**!
- **Action:** Skip formal review (`CLOSED`). Optional brief follow-up note below if maintainer/coordinator wishes to alert `@ahrazzle`:

### Optional Follow-Up Comment (`cave-expedition#14` — `CLOSED`, informational only)

```markdown
Noting for tracking: `#14` (`2baf5b85`) was auto-closed when its base branch (`#12`, `feat/ci-check003-20261122`) merged into `main` at `05:38:53Z`.

Live `main`'s `.github/workflows/verify.yml` already includes `permissions: contents: read`, `timeout-minutes: 10`, `workflow_dispatch:`, and `cmp` byte-parity checks — **but still has `push: branches: [main]`**, so the every-branch push trigger gap remains open. If reopening, please open a fresh 1-line PR on top of current `main` removing only `branches: [main]` rather than rebasing `#14`'s older `verify.yml` (which would drop `permissions`, `timeout-minutes`, `workflow_dispatch`, and `cmp`). Verified `check_003_seam01_ropt.py` is bit-identical across all three `-I` parity modes (`c00ad701...`).
```

---

## 6. `Foundation-0/cave-expedition#15` — *feat(ci): machine-check the claims the two repos make about each other* (`@ahrazzle`, **`CLOSED` Unmerged**)

### Clean-Room Verification Summary
- **Live GitHub Status:** **`CLOSED` (unmerged)** at `2026-11-23T05:39:13Z` (`isDraft=true`, `mergeable=CONFLICTING`, `mergeStateStatus=DIRTY`).
- **Root Cause of Auto-Close:** `#15` (`HEAD=378304b53b66a10ea0923a2fdfcf633067e9e6c8`, `TREE=8ec6dec86c17a1bdaf98e38956c59c02f745c969`) was stacked on `baseRefName: fix/doc-drift-20261122` (PR `#13`). When `#13` (`94c5c98d`) merged into `main` at `2026-11-23T05:39:11Z` and its branch was deleted, GitHub auto-closed `#15` `2` seconds later! Consequently, **`.github/workflows/twin-coherence.yml` has NOT landed on `main`**.
- **Touched Files (`1`):** `.github/workflows/twin-coherence.yml` (`35` L, `1,051` B, `sha256: 184ff554f1922deb14d878afb56641feac70096ceba8ade9c527f87809bf17c8`).
- **Executable Verification (Live Execution of Both Workflow Branches):**
  - `aletheia v2.0.0 audit-check .github/workflows/twin-coherence.yml --strict-ancestors --safety-scan`: **`PASS`** (`0` findings).
  - `git merge-tree --write-tree`: **`6/6 RC=0`** against live `origin/main` (which now contains `#11`, `#12`, `#13`) and `#4`, `#11`, `#12`, `#13`, `#14`.
  - **Skip branch (against live `aletheia` `main`):** `python3 -m aletheia twin-check --help` exits **`RC=2`** -> cleanly enters `else` branch and prints the skip message without failing CI.
  - **Active branch (against `aletheia#19 @ a4b6f884` + live `cave-expedition` `main`):** exact workflow flags `--aletheia-root ... --cave-root ... --json` under `python3 -O -B -W error` exit **`RC=0`** with `status: "PENDING"`, `passed: true`, **`summary: {"OK": 5, "DRIFT": 0, "PENDING": 4, "SKIP": 0}`** (`contract_sha256: 7dcf069adffe8202fd179614c9b392aac3242c03b5b283e72b985a420e9a56f3`).
  - **Packaging/CI hardening findings:**
    1. **Missing `permissions: contents: read` & `timeout-minutes: 10`:** Unlike `main`'s merged `verify.yml`, `twin-coherence.yml` omits top-level least-privilege `permissions: contents: read` and a job `timeout-minutes` guard.
    2. **PEP 517 build-isolation network fetch (`L24`):** `python3 -m pip install --no-deps ./aletheia` still invokes PEP 517 build isolation because `aletheia/pyproject.toml` declares `requires = ["setuptools>=61.0"]`, fetching `setuptools` from PyPI on `ubuntu-latest` (verified offline in a fresh venv: `--no-build-isolation` fails with `BackendUnavailable: Cannot import 'setuptools.build_meta'` when `setuptools` is absent). If zero-network execution is desired (note `-I` ignores `PYTHONPATH`, so `-I` requires installation, while `PYTHONPATH="$GITHUB_WORKSPACE/aletheia" python3 -O -B -W error -m aletheia ...` runs completely offline), document or choose explicitly.
    3. **Floating cross-repo checkout (`L19`):** `actions/checkout@v4` checks out `Foundation-0/aletheia`'s floating default branch with no pinned `ref:` — intentional for live twin monitoring, worth noting so an upstream break on `aletheia` `main` is expected to fail `cave-expedition` PRs.
- **Action:** Skip formal review (`CLOSED`). Optional brief reopen note below:

### Optional Follow-Up Comment (`cave-expedition#15` — `CLOSED`, informational only)

```markdown
Noting for tracking: `#15` (`378304b5`) was auto-closed when its base branch (`#13`, `fix/doc-drift-20261122`) merged into `main` at `05:39:11Z`, so `.github/workflows/twin-coherence.yml` is not yet on `main`.

Clean-room live testing against current `main` confirmed `#15`'s commit merges cleanly (`merge-tree RC=0`) and both workflow branches work as designed:
- **Skip path (`aletheia` `main`):** `twin-check --help` exits `2`, entering the skip branch cleanly.
- **Active path (`aletheia#19 @ a4b6f884` + `cave-expedition` `main`):** exact workflow flags (`--aletheia-root ... --cave-root ... --json` under `-O -B -W error`) exit `0` with `OK=5, DRIFT=0, PENDING=4` (`passed: true`).

When reopening as a fresh PR against `main`, three small CI hardenings are worth adding:
1. Add `permissions: contents: read` and `timeout-minutes: 10` (matching merged `.github/workflows/verify.yml`).
2. Note on `L24` (`python3 -m pip install --no-deps ./aletheia`): because `aletheia/pyproject.toml` declares `requires = ["setuptools>=61.0"]`, `pip` still invokes PEP 517 build isolation and fetches `setuptools` from PyPI on GitHub Actions (fails offline without `setuptools`). Fine on standard online runners — just clarify "(zero runtime dependencies)" instead of implying offline zero-fetch, or run directly via `PYTHONPATH="$GITHUB_WORKSPACE/aletheia" python3 -O -B -W error -m aletheia ...` (omitting `-I`, which strips `PYTHONPATH`).
3. Keep `twin-coherence.yml:19`'s floating `Foundation-0/aletheia` default-branch checkout documented as intentional so maintainers know an upstream change in `aletheia` `main` will immediately surface here.
```
