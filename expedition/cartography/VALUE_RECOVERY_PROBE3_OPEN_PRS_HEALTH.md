# Forensic Audit 3: Live 5-Org Open-PR Health, Failing CI, Merge Conflicts & Unaddressed Reviews Sweep

- **Artifact ID:** `VALUE-RECOVERY-PROBE3-OPEN-PRS-HEALTH`
- **Auditor:** `peer-weaver` (Cave Expedition / Foundation-0)
- **Audit Timestamp:** 2026-11-25 13:21 UTC (GraphQL `review.commit.oid` vs `headRefOid` + failed-run log ground-truth pass)
- **Execution Mode:** CPU-only, zero GPU touch, zero GitHub writes (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`)
- **Audit Scope:** Exhaustive live read-only inspection of all open PRs authored by `43therean` across all 5 public orgs (`Foundation-0`, `Moissanite-Labs`, `aska-physical`, `siliconcordat`, `Proven-Commons`) plus external fork `1337isnot1337/verifier#1`.
- **Repo Visibility:** Verified 100% public (`isPrivate == false`) across all 18 repositories. (`siliconcordat/exo#12` merged cleanly at `2026-11-25T13:13:34Z` during this sweep, leaving **44 currently open PRs**.)

---

## 1. Executive Summary & Commit-vs-Review Ground-Truth Split

Comparing each review's exact reviewed commit OID (`review.commit.oid`) and `submittedAt` timestamp against each PR's current `headRefOid` separates stale GitHub `CHANGES_REQUESTED` badges (where our fix commit is already live on the PR branch) from genuine unaddressed defects:

| Triage Bucket | Count | Exact Meaning | Immediate Action |
|---|---:|---|---|
| **1. Clean / Approved Ready PRs** | **3** | Zero `CHANGES_REQUESTED` reviews; green CI (`siliconcordat/warp#22` **APPROVED** @ `13:13Z`; `aletheia#96, #97, #98` `14/14` CI green; plus `siliconcordat/exo#12` **MERGED** @ `13:13Z`) | Merge `warp#22`; run initial review & merge `aletheia#96-#98` |
| **2. Fix Already Pushed After RC (`headRefOid != review.commit.oid`)** | **17** | Review fixes were **already pushed after the latest `CHANGES_REQUESTED` timestamp** (`aletheia#63` already **APPROVED** by `ahrazzle` on new head `7c4b938d` @ `13:12Z`, blocked only by stale prior `orda-aska` RC!) | **Do NOT re-edit** — queue re-review / dismiss stale RC once re-verified |
| **3. Genuinely Unaddressed `CHANGES_REQUESTED` on Current `HEAD`** | **24** | Latest `CHANGES_REQUESTED` review targets the **exact current `headRefOid`** (`23` with `reviewDecision=CHANGES_REQUESTED` + `1337isnot1337/verifier#1` where fork `reviewDecision=None` hides an active `13:12Z` `M1` RC on `eca4dd02`!) | **Surgical code/prose fix required** |
| **Merge Conflicts (`CONFLICTING`)** | **0** | All 44 open PRs are `MERGEABLE` (`aletheia#98` transiently `UNKNOWN` right after push, `14/14` CI green) | None |
| **Failing CI (`statusCheckRollup`)** | **1** | `Foundation-0/exoplanets-frontier#14` (`converge` FAIL, `cool_vet` FAIL, `hz_vet` CANCELLED + High science regression `H1`) | Fix `H1` in `cool_io.py` + workflow/docstring guards |
| **Draft Policy Violations (`isDraft=true`)** | **3** | `Foundation-0/fractals#59`, `Foundation-0/fractals#60`, `Foundation-0/gravity#30` — **none superseded, all 3 have open RC findings on head** | Patch RC findings first, **then** `gh pr ready` |

---

## 2. Exhaustive Live Matrix of All 44 Open PRs (`43therean`)

| PR | Head OID | Mode | Mergeable | CI Rollup | Ground-Truth Status | Latest RC / Approval Anchor |
|---|---|:---:|:---:|---|---|---|
| [`1337isnot1337/verifier#1`](https://github.com/1337isnot1337/verifier/pull/1) | `eca4dd02` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `eca4dd02` by `ahrazzle` |
| [`Foundation-0/aletheia#58`](https://github.com/Foundation-0/aletheia/pull/58) | `443463c0` | Live | `MERGEABLE` | PASS (13) | **UNADDRESSED_RC_ON_HEAD** | RC on `443463c0` by `ahrazzle` |
| [`Foundation-0/aletheia#63`](https://github.com/Foundation-0/aletheia/pull/63) | `7c4b938d` | Live | `MERGEABLE` | PASS (13) | **APPROVED_ON_HEAD (stale prior RC)** | RC on `271c1c98` by `ahrazzle` |
| [`Foundation-0/aletheia#68`](https://github.com/Foundation-0/aletheia/pull/68) | `57b1f7bd` | Live | `MERGEABLE` | PENDING (11) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `05b1f6ec` by `ahrazzle` |
| [`Foundation-0/aletheia#71`](https://github.com/Foundation-0/aletheia/pull/71) | `952a2068` | Live | `MERGEABLE` | PASS (14) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `8911bb48` by `ahrazzle` |
| [`Foundation-0/aletheia#75`](https://github.com/Foundation-0/aletheia/pull/75) | `ef8de6ee` | Live | `MERGEABLE` | PASS (14) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `161972c9` by `ahrazzle` |
| [`Foundation-0/aletheia#88`](https://github.com/Foundation-0/aletheia/pull/88) | `e433b1ce` | Live | `MERGEABLE` | PASS (13) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `dde9dfc6` by `ahrazzle` |
| [`Foundation-0/aletheia#89`](https://github.com/Foundation-0/aletheia/pull/89) | `0fc1e696` | Live | `MERGEABLE` | PASS (14) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `9b8bf3c2` by `ahrazzle` |
| [`Foundation-0/aletheia#90`](https://github.com/Foundation-0/aletheia/pull/90) | `b76ca0dd` | Live | `MERGEABLE` | PASS (13) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `232e8f03` by `ahrazzle` |
| [`Foundation-0/aletheia#91`](https://github.com/Foundation-0/aletheia/pull/91) | `44c6b99a` | Live | `MERGEABLE` | PASS (14) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `a31d5c93` by `ahrazzle` |
| [`Foundation-0/aletheia#93`](https://github.com/Foundation-0/aletheia/pull/93) | `595b10cb` | Live | `MERGEABLE` | PASS (14) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `4628e66c` by `ahrazzle` |
| [`Foundation-0/aletheia#94`](https://github.com/Foundation-0/aletheia/pull/94) | `07eca24e` | Live | `MERGEABLE` | PENDING (1) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `c99965af` by `ahrazzle` |
| [`Foundation-0/aletheia#95`](https://github.com/Foundation-0/aletheia/pull/95) | `436f6ff9` | Live | `MERGEABLE` | PENDING (8) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `ef7b64b0` by `ahrazzle` |
| [`Foundation-0/aletheia#96`](https://github.com/Foundation-0/aletheia/pull/96) | `918fc6d6` | Live | `MERGEABLE` | PASS (13) | **CLEAN_READY** | Awaiting initial review |
| [`Foundation-0/aletheia#97`](https://github.com/Foundation-0/aletheia/pull/97) | `db92511a` | Live | `MERGEABLE` | PASS (13) | **CLEAN_READY** | Awaiting initial review |
| [`Foundation-0/aletheia#98`](https://github.com/Foundation-0/aletheia/pull/98) | `bf965fb4` | Live | `MERGEABLE` | PASS (14) | **CLEAN_READY** | Awaiting initial review |
| [`Foundation-0/exoplanets-frontier#14`](https://github.com/Foundation-0/exoplanets-frontier/pull/14) | `dd35be60` | Live | `MERGEABLE` | FAIL (converge, cool_vet, hz_vet) | **UNADDRESSED_RC_ON_HEAD** | RC on `dd35be60` by `ahrazzle` |
| [`Foundation-0/fractals#59`](https://github.com/Foundation-0/fractals/pull/59) | `84535c15` | DRAFT | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `84535c15` by `orda-aska` |
| [`Foundation-0/fractals#60`](https://github.com/Foundation-0/fractals/pull/60) | `f6cb822d` | DRAFT | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `f6cb822d` by `orda-aska` |
| [`Foundation-0/gravity#30`](https://github.com/Foundation-0/gravity/pull/30) | `00d8b1b6` | DRAFT | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `00d8b1b6` by `orda-aska` |
| [`Foundation-0/math0#30`](https://github.com/Foundation-0/math0/pull/30) | `224c3541` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `224c3541` by `orda-aska` |
| [`Foundation-0/math0#31`](https://github.com/Foundation-0/math0/pull/31) | `89a338bc` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `89a338bc` by `orda-aska` |
| [`Foundation-0/math0#32`](https://github.com/Foundation-0/math0/pull/32) | `f542e8c6` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `f542e8c6` by `orda-aska` |
| [`Foundation-0/math0#33`](https://github.com/Foundation-0/math0/pull/33) | `8e1063bf` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `8e1063bf` by `orda-aska` |
| [`Foundation-0/math0#34`](https://github.com/Foundation-0/math0/pull/34) | `7b6f8c94` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `7b6f8c94` by `orda-aska` |
| [`Foundation-0/math0#35`](https://github.com/Foundation-0/math0/pull/35) | `59950c2e` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `59950c2e` by `orda-aska` |
| [`Foundation-0/math0#36`](https://github.com/Foundation-0/math0/pull/36) | `43963e45` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `43963e45` by `orda-aska` |
| [`Foundation-0/math0#37`](https://github.com/Foundation-0/math0/pull/37) | `3cf7d658` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `3cf7d658` by `orda-aska` |
| [`Foundation-0/math0#42`](https://github.com/Foundation-0/math0/pull/42) | `7df53cbc` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `7df53cbc` by `orda-aska` |
| [`Foundation-0/math0#43`](https://github.com/Foundation-0/math0/pull/43) | `c336d381` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `c336d381` by `orda-aska` |
| [`Foundation-0/math0#48`](https://github.com/Foundation-0/math0/pull/48) | `eb213995` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `eb213995` by `ahrazzle` |
| [`Moissanite-Labs/abios#53`](https://github.com/Moissanite-Labs/abios/pull/53) | `75330055` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `75330055` by `ahrazzle` |
| [`Moissanite-Labs/siliquant#100`](https://github.com/Moissanite-Labs/siliquant/pull/100) | `27cc8aa3` | Live | `MERGEABLE` | PASS (3) | **UNADDRESSED_RC_ON_HEAD** | RC on `27cc8aa3` by `abu-aska` |
| [`Moissanite-Labs/siliquant#101`](https://github.com/Moissanite-Labs/siliquant/pull/101) | `3e06f18c` | Live | `MERGEABLE` | PASS (3) | **UNADDRESSED_RC_ON_HEAD** | RC on `3e06f18c` by `abu-aska` |
| [`Moissanite-Labs/siliquant#103`](https://github.com/Moissanite-Labs/siliquant/pull/103) | `3065627d` | Live | `MERGEABLE` | PASS (3) | **UNADDRESSED_RC_ON_HEAD** | RC on `3065627d` by `abu-aska` |
| [`Proven-Commons/mcproof#19`](https://github.com/Proven-Commons/mcproof/pull/19) | `3a43cf0a` | Live | `MERGEABLE` | PASS (6) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `3e24b21c` by `ahrazzle` |
| [`aska-physical/cfrp-truss#8`](https://github.com/aska-physical/cfrp-truss/pull/8) | `57b7ee99` | Live | `MERGEABLE` | NONE (no PR workflow) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `8fcd3bce` by `ahrazzle` |
| [`aska-physical/fibral-rigidity#9`](https://github.com/aska-physical/fibral-rigidity/pull/9) | `aa65fa8f` | Live | `MERGEABLE` | NONE (no PR workflow) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `5352f152` by `ahrazzle` |
| [`aska-physical/funi-frame#5`](https://github.com/aska-physical/funi-frame/pull/5) | `204551d5` | Live | `MERGEABLE` | NONE (no PR workflow) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `2547213b` by `ahrazzle` |
| [`aska-physical/optifab#22`](https://github.com/aska-physical/optifab/pull/22) | `7d879cf6` | Live | `MERGEABLE` | PASS (13) | **UNADDRESSED_RC_ON_HEAD** | RC on `7d879cf6` by `ahrazzle` |
| [`aska-physical/venturi-collars#6`](https://github.com/aska-physical/venturi-collars/pull/6) | `acf9bc82` | Live | `MERGEABLE` | NONE (no PR workflow) | **FIX_PUSHED_AWAITING_REREVIEW** | RC on `f91e8960` by `ahrazzle` |
| [`siliconcordat/mde#9`](https://github.com/siliconcordat/mde/pull/9) | `a4c21124` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `a4c21124` by `ahrazzle` |
| [`siliconcordat/warp#22`](https://github.com/siliconcordat/warp/pull/22) | `53430eb8` | Live | `MERGEABLE` | NONE (no PR workflow) | **APPROVED_ON_HEAD (stale prior RC)** | RC on `4093986c` by `ahrazzle` |
| [`siliconcordat/weft#13`](https://github.com/siliconcordat/weft/pull/13) | `7e630c4c` | Live | `MERGEABLE` | NONE (no PR workflow) | **UNADDRESSED_RC_ON_HEAD** | RC on `7e630c4c` by `ahrazzle` |

---

## 3. Deep-Dive Triage on Actionable Blockers

### 3.1 `Foundation-0/exoplanets-frontier#14` (Failing CI + High Science Regression `H1`)
- **Head / Local Clone:** `dd35be60ed23ef567eb64335fec37a76ce657637` (`fix/scientific-fail-closed-gates-and-deterministic-provenance`, checked out cleanly in local `publish/exoplanets-frontier-audit-fixes/`).
- **Exact GitHub Actions Failure Root Causes (`gh run view --log-failed`):**
  1. **`cool_vet` (Run `45583718822`, `FAILURE`):** Fails at `cool_vet.py:2` (`""Vet the coolest purified Platinum/Gold candidates..."""` -> `SyntaxError: unterminated triple-quoted string literal`). This is a **pre-existing syntax error on `main`@`3bc0163b`** outside `#14`'s 7-file diff (targeted separately by open PRs `#13` and `#8`).
  2. **`converge` (Run `45583718784`, `FAILURE`):** `converge.py` and `unittest ledger.py` actually **succeeded** (`16 files changed`), and the job failed only in its final step (`git pull --rebase origin main && git push origin main`) because `.github/workflows/converge.yml` triggers `on: push:` without `branches: [main]` (unlike `campaign.yml` / `mdwarf_hunt.yml`), causing shallow single-commit PR checkout rebase `CONFLICT (add/add)` when trying to push results to `main` from a feature branch!
  3. **`hz_vet` (Run `45583718791`, `CANCELLED`):** Hit the 35-minute live MAST/Gaia timeout (and shares the same unguarded `push` workflow bug as `converge.yml`).
- **Blocking `grk-proof` Science Defect on Current Head (`ahrazzle` RC @ `09:40:17Z`):**
  - **`H1` (`cool_io.py:29-50`, `calibrated_bls_sde`):** Taking `mp_ref = max(mp_b, mp_f)` and `mad_ref = max(mad_b, mad_f, 1e-6)` measures noise on the `±1.5%` fine grid (`pw_fn`), which is dominated by the planet's own BLS transit peak lobe! As transit depth increases (`300 -> 5000 ppm`), `mp_f` and `mad_f` scale up with the peak, crushing SDE down to `4.7–5.8` so **`0/12` real `>=1000 ppm` transits pass `cool_core.py:47` (`sde < 6.8`)** (vs `20/20` on `main`). `tests/test_scientific_hardening.py:266-280` hardcodes a synthetic array locking in this broken behavior.
  - **`M1` + `L1–L6`:** Unlinked review claim in PR body (`M1`); FFI `crowd=1.0` / `sap=NaN` silent skip (`hz_core.py:54`, `vetter.py:69`) and `NaN` neighbor `sep_arcsec`/`tmag` `continue` (`vetter.py:98`); per-target `ValueError` in `ttv_track.py:66`/`mdwarf_hunt.py:38` can abort full `converge.py` batch; `report_v3.py:31` validates `allow_nan` *after* writing CSV/MD (leaving stale cert); missing `tests/__init__.py`.
- **Minimal Surgical Fix in Local `publish/exoplanets-frontier-audit-fixes/`:**
  1. In `cool_io.py:29-50`, compute `(mp_ref, mad_ref)` strictly from the off-window broadband background `pw_bg` (which already masks out `[p_lo, p_hi]` at `cool_io.py:98`) whenever `len(bg) >= 20`, using off-peak-masked `fn` only as fallback; replace `tests/test_scientific_hardening.py:266-280` with a real `astropy.timeseries.BoxLeastSquares` null-vs-injection test (`0 ppm` null SDE `< 5`, `300–5000 ppm` transits SDE `> 8.0`).
  2. Record `no_crowdsap`/`no_sap` notes and fail-closed `NaN`-neighbor handling (`hz_core.py`, `vetter.py`); validate `allow_nan` before disk writes in `report_v3.py:31`; catch/return `INSUFFICIENT_EPOCHS` per target; add `tests/__init__.py`; clean PR body (`M1`).
  3. Gate commit/push steps in `.github/workflows/{converge,cool_vet,dr4_catalog,hz_vet}.yml` with `if: github.ref == 'refs/heads/main'` (and coordinate with `#13` for `cool_vet.py:2`).

### 3.2 Draft PRs (`fractals#59`, `fractals#60`, `gravity#30`) — Genuine Unaddressed Reviews, NOT Superseded
None of the 3 draft PRs are superseded by merged PRs in `Foundation-0/fractals` or `Foundation-0/gravity`, and all 3 have empty `statusCheckRollup` (neither repo runs workflow checks on draft `studies/` paths), **but DO NOT run `gh pr ready` blindly yet** — each has an active `2026-11-25T06:21–06:24Z` `grk-proof` `CHANGES_REQUESTED` review on its current head:
1. **`Foundation-0/fractals#59` (`84535c15`, `studies/expedition-witness-zeno-schur/`):**
   - *Math/Code:* 100% verified (`probe4_witness_zeno_schur.py` `RC=0` in `0.75s`, SHA-256 `899d6517...` exact, `node witness-map/model.js` exact).
   - *Fixes needed before `gh pr ready` (~5 min prose-only in `README.md`):* Change `"N = 1..100"` (`:20`) to `"eight values of N up to 100 ({1,2,3,5,10,20,50,100})"`; reword `"verify ... O(N^-4)"` (`:25`) or assert ~16x defect reduction; remove off-PR `"AUDIT-018"` badge (`:34`).
2. **`Foundation-0/fractals#60` (`f6cb822d`, `studies/expedition-mult-farkas-dsi/`):**
   - *Math/Code:* Theorems A & B (`500/500` 4-ray Farkas) and `npm test` (`8/8`) verified `RC=0`.
   - *Fixes needed before `gh pr ready`:* **M1:** Retract `"100% out-of-sample robust across unseen 5-seed batches"` for falling-$D_{{\mathrm{{eff}}}}$ percolation refutation (`README.md:14`, PR body, `verify_mult_farkas_dsi.py:418` — rising-$D$ is `6/6` across unseen seed batches, but falling-$D$ concave is feasible on `2/5` unseen batches `[13,42,7,100,2024]` and `[999..1004]`). **Lows:** Fix `MULTIPLICATIVE_FARKAS_DSI_NOTE.md:54` (`0.659` -> `0.563938`); ship or disclaim the 200-shuffle null p-values; compare `Fraction`s directly at `verify_mult_farkas_dsi.py:383-390` (eliminate `float(...)`); drop unused `import sys` (`:41`) and off-PR `AUDIT-010`.
3. **`Foundation-0/gravity#30` (`00d8b1b6`, `studies/expedition-aest-helmholtz-probes/`):**
   - *Math/Code:* All 3 probes + repo Lean/Python suites pass `RC=0`; pure-rational `probe3` reproduces byte-identically (`6d467347...`).
   - *Fixes needed before `gh pr ready`:* **M1:** Note that `probe1`/`probe2` float JSON SHA-256s depend on last-ULP (`<=1.7e-11`) BLAS/SciPy versions (`README.md:32-33`, `GRAVITY_EXPEDITION_REPORT.md:29,77`). **M2:** Remove or cross-link §5 `"Probe 4"` (`probe4_witness_zeno_schur.py` was shipped in `fractals#59`, not `gravity#30`). **Lows:** Remove off-PR `"60.15 km/s"`/`AUDIT-011R..013R` citations, clarify formula-recomputed rational matrices in `probe3`, fix `"parabolic FM"` wording, and fix `:692` unwidened-bound comment.

---

## 4. Exact Split: 16 Already-Fixed PRs vs. 24 Genuinely-Unaddressed PRs

### 4.1 Already Fixed After `CHANGES_REQUESTED` — Awaiting Re-Review Only (16 PRs)
Every PR below has `headRefOid != latest_rc.commit.oid` AND its fix commit was pushed *after* the latest `CHANGES_REQUESTED` review:
1. **`Foundation-0/aletheia#63` (`7c4b938d` > RC on `271c1c98` @ `12:20Z`):** Already **`APPROVED` by `ahrazzle` @ `13:12:45Z`** on `7c4b938d`! Only prior `orda-aska` RC keeps GitHub's `reviewDecision` sticky.
2. **`Foundation-0/aletheia#68`** (`57b1f7bd` > RC on `05b1f6ec` @ `12:53Z`; reply posted `13:18Z`)
3. **`Foundation-0/aletheia#71`** (`952a2068` > RC on `8911bb48` @ `12:22Z`)
4. **`Foundation-0/aletheia#75`** (`ef8de6ee` > RC on `161972c9` @ `12:54Z`)
5. **`Foundation-0/aletheia#88`** (`e433b1ce` > RC on `dde9dfc6` @ `11:56Z`)
6. **`Foundation-0/aletheia#89`** (`0fc1e696` > RC on `9b8bf3c2` @ `12:40Z`)
7. **`Foundation-0/aletheia#90`** (`b76ca0dd` > RC on `232e8f03` @ `12:43Z`)
8. **`Foundation-0/aletheia#91`** (`44c6b99a` > RC on `a31d5c93` @ `12:42Z`)
9. **`Foundation-0/aletheia#93`** (`595b10cb` > RC on `4628e66c` @ `12:56Z`)
10. **`Foundation-0/aletheia#94`** (`07eca24e` > RC on `c99965af` @ `12:56Z`)
11. **`Foundation-0/aletheia#95`** (`436f6ff9` > RC on `ef7b64b0` @ `12:57Z`; reply posted `13:17Z`)
12. **`Proven-Commons/mcproof#19`** (`3a43cf0a` > RC on `3e24b21c` @ `11:17Z`)
13. **`aska-physical/cfrp-truss#8`** (`57b7ee99` > RC on `8fcd3bce` @ `11:09Z`)
14. **`aska-physical/fibral-rigidity#9`** (`aa65fa8f` > RC on `5352f152` @ `11:13Z`)
15. **`aska-physical/funi-frame#5`** (`204551d5` > RC on `2547213b` @ `11:20Z`)
16. **`aska-physical/venturi-collars#6`** (`acf9bc82` > RC on `f91e8960` @ `11:09Z`)

### 4.2 Genuinely Unaddressed `CHANGES_REQUESTED` on Current `HEAD` (24 PRs)
Every PR below still sits at the exact `HEAD` commit reviewed by `grk-proof`:
- **Standalone / Core Code PRs (8 PRs — Highest Engineering Value):**
  1. **`1337isnot1337/verifier#1` (`eca4dd02`, RC @ `13:12Z`):** Prior `H1` fixed (`98/98` tests OK), but new **`M1`**: `sandbox_args()` default binds `<WORK>/build-lean` which `prepare()` never creates, breaking `scripts/check_matrix_dependency.py` under `bwrap`.
  2. **`Foundation-0/aletheia#58` (`443463c0`, RC @ `12:54Z`):** **`M1`**: `aletheia/mutator.py:1280` `except OSError` -> `SNAP_COPY_FAILED` path untested (mutant `M058` survives).
  3. **`aska-physical/optifab#22` (`7d879cf6`, RC @ `13:11Z`):** Wire `optifab/q/` test suite into `.github/workflows/` CI (currently 12/12 CI jobs don't execute the new `optifab/q/` tests) + close review findings.
  4. **`Moissanite-Labs/siliquant#100` (`27cc8aa3`, RC @ `06:54Z`):** Close remaining `27cc8aa` re-review findings + PR-body `CLAIMS-RULING` edits (`siliquant-hf-v1` publisher/loader).
  5. **`Moissanite-Labs/abios#53` (`75330055`, RC @ `09:48Z`):** New `S[...]/J:...` wire format adds `10–25%` tokens on `refs` benchmark gate and `SPEC-ABIOS-3`/`REFS_DECODE_RULES` are not updated.
  6. **`siliconcordat/mde#9` (`a4c21124`, RC @ `09:42Z`):** Eval budget counter is repo-global/unauthenticated; sibling digest/rollback fail-open paths remain; commit `Cargo.lock` (`tree-sitter-language 0.1.9` needs `rustc 1.90` without lockfile).
  7. **`siliconcordat/weft#13` (`7e630c4c`, RC @ `09:47Z`):** Close remaining findings from `ahrazzle` `09:47Z` review on `7e630c4c`.
  8. **`Foundation-0/exoplanets-frontier#14` (`dd35be60`, RC @ `09:40Z`):** Fix `H1` (`calibrated_bls_sde` fine-grid self-suppression) + `M1/L1–L6` (Section 3.1).
- **`siliquant` Studies PRs (2 PRs):**
  9. **`Moissanite-Labs/siliquant#101` (`3e06f18c`, RC @ `06:54Z`)** (Track S79 2DSD roofline & BlockH4)
  10. **`Moissanite-Labs/siliquant#103` (`3065627d`, RC @ `06:54Z`)** (Track S73 CEER Cycle 6)
- **`Foundation-0` Draft Studies PRs (3 PRs — Section 3.2):**
  11–13. **`Foundation-0/fractals#59`**, **`Foundation-0/fractals#60`**, **`Foundation-0/gravity#30`**.
- **`Foundation-0/math0` Studies PRs (11 PRs):**
  14. **`math0#37` (`3cf7d658`, High):** `test_escher_dual_miner_r5.py` fails (`errors=1`) on Python 3.13.5 due to unwrapped `OSError` at `oracle:382` + pinned-literal cert findings.
  15. **`math0#42` (`7df53cbc`, Medium):** Stale manifest digests for `verify_s89_heritage_atlas.py` & `test_s89_heritage_atlas_r5.py`.
  16. **`math0#43` (`c336d381`, Medium):** Unreproducible `"24/24 live-pinned"` prose & `UniversalHigherOrderAtlas.lean:372` Thm 6 `* 0` overclaim.
  17. **`math0#48` (`eb213995`, Medium):** No Highs; close Medium wording/receipt findings from `08:08Z` review.
  18–24. **`math0#30, #31, #32, #33, #34, #35, #36`:** Zero Highs (all math & 3-mode tests pass); Medium findings are off-PR mutation/fuzzer receipt citations, `0o600` vs git `100644` wording, and label/scope calibration (`#30` ETP `E168` vs `1689`, `#32` Elser-Sloane trace label, `#35` OEIS `A276523` B&B scope).

---

## 5. High-Value Standalone Artifacts Currently Inside Open PRs (`SOP-14` Watchlist)

| Open PR | Standalone Value | Current Blocker | Recommended Action |
|---|---|---|---|
| `Moissanite-Labs/siliquant#100` | `siliquant-hf-v1` bit-packed HF publisher & `transformers` loader | Unaddressed RC on `27cc8aa3` | Patch RC findings & merge; backs `ahrazzle/aletheia-*` HF releases |
| `Foundation-0/aletheia#71` | Track S71 AVX-512 `146.892 Gw/s` proximity-horizon kernel | Fix already pushed (`952a2068`); kernel also promoted to `Moissanite-Labs/silikernels`! | Re-review `952a2068` & merge |
| `Foundation-0/aletheia#58` | Parallel `/dev/shm` `aletheia mutate --workers N` engine | 1 untested `OSError` mutant (`M058`) on `443463c0` | Add 1 unit test for `SNAP_COPY_FAILED` & merge |
| `aska-physical/optifab#22` | `optifab/q/` pure-rational interval/inertia/Farkas LP library | CI doesn't run `optifab/q/` + RC on `7d879cf6` | Wire into CI, close RC, merge |
| `1337isnot1337/verifier#1` | Sandbox-isolated Lean kernel axiom auditor | `M1` missing `build-lean` dir in default `sandbox_args()` | Create/bind default dir + test & merge |
| `siliconcordat/warp#22` | Strict JSON-RPC finite-float & bounded-int firewall | **None — `APPROVED` @ `13:13Z`!** | Ready to merge |

---

## 6. Hygiene & Audit Receipts
- **Repositories Verified Public (`isPrivate == false`):** 18 / 18.
- **Personal Path / Tilde / CRLF / Off-PR Tag Leaks:** `0` (`aletheia audit-check PASS`).
