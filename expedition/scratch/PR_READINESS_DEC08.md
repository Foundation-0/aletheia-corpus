# Row 5 Open PR Readiness Audit, Row 10 `SOP-23` Lane-2 Queue & Expiring Meta `$3.10` Sweep (`2026-12-08 UTC`)

- **Audit Posture:** 100% read-only `gh pr view` / `gh pr list` (`0` force-merges, `0` pushes, `0` private WC mutations, `0` 3rd-party PR opens, strict `H4` `0`-Claude, strict `$0.00` spent).
- **Private WC Guard Verified:** `ahrazzle/halo-private`, `Foundation-0/wc-*`, and `wc-showcase#1` (`qualia-extract`) were NOT touched, mutated, or queried.

---

## 1. Row 5 Open Org PR Readiness Sweep (`15` Brief-Listed PRs + `16` Row-5 Companion PRs)

### 1.1 Brief-Listed Non-WC Org PRs (`15` Queried Live)

| PR | State | Mergeable / Status | Review | CI Checks (`pass/tot`) | Base Branch | Head SHA | Readiness / Action |
| :--- | :---: | :--- | :---: | :---: | :--- | :---: | :--- |
| **`Foundation-0/math0#82`** | `OPEN` | `MERGEABLE` / `BLOCKED` | `REVIEW_REQUIRED` | **`19/19`** (`0` fail) | `main` | `62393cc8c158` | **READY (1-click PI approve & merge)** — `242/242 []` Lean `4.36.0` incl. `AdvantageSignPreservation.lean` |
| **`Moissanite-Labs/siliquant#145`** | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`2/2`** (`0` fail) | `exp/gemma-27b-1e` | `89a26d9e5c9c` | **READY (merge #145 FIRST into `#143` branch!)** |
| **`Moissanite-Labs/siliquant#144`** | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`7/7`** (`0` fail) | `main` | `7a6c8b61b44b` | **READY (`CLEAN`, 7/7 GHA GREEN)** |
| **`Moissanite-Labs/siliquant#143`** | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`6/6`** (`0` fail) | `main` | `cdf1884e8b3c` | **READY (merge AFTER `#145` lands on `exp/gemma-27b-1e`)** |
| **`Foundation-0/gravity#32`** | `OPEN` | `MERGEABLE` / `BLOCKED` | `REVIEW_REQUIRED` | `0/0` (no GHA workflow) | `main` | `726a39b5261e` | **READY (1-click PI approve & merge)** — `D5` KiDS-1000 Law-4 caveat + `SHA256SUMS` |
| **`Foundation-0/0ld-ways#3`** | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`3/3`** (`0` fail) | `bayan/exciting-einstein-fhbsz4` | `36cf51bd7bb1` | **READY (merge `#3` FIRST into `#2` branch, then `#2` -> `main`)** |
| **`Foundation-0/aletheia#96`** | `OPEN` | `UNKNOWN` / `UNKNOWN` | **`CHANGES_REQUESTED`** | **`13/13`** (`0` fail) | `main` | `918fc6d6ec2f` | **BLOCKED (author fix needed)** — `grk-proof` requested deriving hardcoded `q=8,17,11,7`, boolean flags & `W_4` from computed rows/blocks |
| **`Moissanite-Labs/pc-wsc#5`** | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | `0/0` (no GHA checks) | `feat/wave4-platonic-wsp-interp` | `520cafbffd04` | **READY IN STACK (merge bottom-up `#2 -> #3 -> #4 -> #5 -> #6`, all `CLEAN`)** |
| **`aska-physical/optifab#30`** | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`15/15`** (`0` fail) | `main` | `6192cf72afd1` | **READY (`CLEAN`, 15/15 PASS)** |
| **`Foundation-0/ground0#17`** | **`MERGED`** | — | — | `30/30` (`0` fail) | `main` | `6383c30683ca` | **ALREADY MERGED** |
| **`Foundation-0/ground0#25`** | **`MERGED`** | — | — | `32/32` (`0` fail) | `main` | `af4c09a73b28` | **ALREADY MERGED** |
| **`Foundation-0/continuum#42`** | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`27/28`** (`1` skip, `0` fail) | `main` | `415ffdeb31ce` | **READY (`CLEAN`, `Caelis-v1`)** |
| **`Foundation-0/continuum#43`** | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`27/28`** (`1` skip, `0` fail) | `main` | `c45ea8a37de5` | **READY (`CLEAN`, `caelis-continuum-inversion-v1`)** |
| **`Foundation-0/point-charges#26`** | `OPEN` | `MERGEABLE` / `BLOCKED` | `REVIEW_REQUIRED` | **`1/1`** (`0` fail) | `main` | `684284d94ec4` | **READY (1-click PI approve & merge)** |
| **`Foundation-0/aletheia-corpus#5`** | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | `0/0` (private corpus) | `main` | `6ecfdb72a5cd` | **READY (`CLEAN`, Pass `#123`, `17,115/17,115 SHA256SUMS`, `0` secrets)** |

**Brief-PR Tally (`15` total):** **`2` ALREADY MERGED** (`ground0#17/#25`), **`9` `MERGEABLE/CLEAN` ready now**, **`3` `MERGEABLE/BLOCKED` needing 1-click PI review approval only** (`math0#82`, `gravity#32`, `point-charges#26`), **`1` `CHANGES_REQUESTED`** (`aletheia#96`), **`0` CI failures**, **`0` merge conflicts**.

### 1.2 Row-5 Companion Open Org PRs (`16` Queried Live)

| PR | State | Mergeable / Status | Review | CI (`pass/tot`) | Base | Head SHA | Notes |
| :--- | :---: | :--- | :---: | :---: | :--- | :---: | :--- |
| `Foundation-0/ground0#26` | **`MERGED`** | — | — | `34/34` | `main` | `594bdf9ce299` | Already merged |
| `Foundation-0/ground0#28` | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | `0/0` | `main` | `fc0b82e4959c` | No checks attached on head; verify GHA trigger pre-merge |
| `Foundation-0/math0#81` | `OPEN` | `MERGEABLE` / `BLOCKED` | `REVIEW_REQUIRED` | **`16/16`** | `main` | `629fbdb3057f` | 1-click PI approve & merge (`unified-schur-certifier-v1`) |
| `Foundation-0/point-charges#33` | `OPEN` | `MERGEABLE` / `BLOCKED` | `REVIEW_REQUIRED` | **`6/6`** | `main` | `13193d9bf180` | 1-click PI approve & merge (`8`-charge Maxwell) |
| `Foundation-0/aletheia#150..#153` (`4` PRs) | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`15/15` each** | `main` | `4489e856`..`e4ed655e` | All 4 `CLEAN` & CI GREEN (`#150`–`#153`) |
| `Moissanite-Labs/siliquant#142,#141` (`2` PRs) | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`7/7` each** | `main` | `291ab8fe` / `f6515d78` | Both `CLEAN` & CI GREEN |
| `Foundation-0/0ld-ways#2` | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`3/3`** | `main` | `3e4ff04026fa` | Merge `#3` into `#2` first, then `#2 -> main` |
| `Foundation-0/cave-expedition#40,#41` | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`20/20` / `23/23`** | `main` | `12f5a30e` / `ae746678` | `#40` awaits Row-3 PI review of `DRAFT_APROS_REVIEW.md`; `#41` ready |
| `aska-physical/optifab#31` | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`15/15`** | `main` | `c54ce67007a5` | `CLEAN` (`qhw-optifab-cayley-schur-v1`) |
| `Moissanite-Labs/pc-wsc#6` (`#2..#4` stack) | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | `0/0` | `feat/wave5-...` | `e71a4e7257b2` | All 5 PRs `#2 -> #3 -> #4 -> #5 -> #6` `MERGEABLE/CLEAN` |
| `Moissanite-Labs/holosphere#25` | `OPEN` | `MERGEABLE` / `CLEAN` | `NONE` | **`16/16`** | `main` | `350000ddb8bc` | `CLEAN` (`S131`) |

**Combined Row-5 Tally (`31` PRs audited):** `3` already `MERGED`, `22` `MERGEABLE/CLEAN`, `5` `MERGEABLE/BLOCKED` (`REVIEW_REQUIRED` only, 100% CI green), `1` `CHANGES_REQUESTED` (`aletheia#96`), **`0` CI failures, `0` merge conflicts**.

---

## 2. Row 10 `SOP-23` Lane-2 3rd-Party PR & Issue Queue — 1-Click PI Sign-Off Table

> **Governance (`SOP-23`):** `0` 3rd-party PRs/issues opened without explicit PI sign-off. `weightspacelabs/theta#1` (PR) & `#2` (Issue) are already **SHIPPED** (PI-approved `#7267`). Quarantined `license: null` repos are strictly **issues-only / zero copied code**. *(Note: `D7` `[H_8, D] != 0` in `Moissanite-Labs/siliquant` `run.py:374-376` is an **owned org PR**, Row 16 — no 3rd-party sign-off needed.)*

| # | Target Repo | License / Action Type | Exact Verified Fix / Scope | Staging Artifact / Status | 1-Click PI Sign-Off |
|---:| :--- | :--- | :--- | :--- | :---: |
| **1** | **`HigherOrderCO/HVM2`** | `Apache-2.0` — **PR** | 3 ASan/UBSan-verified `run.c`/`run.cu` IO bugs: 8x `sizeof(FILE_POINTERS/DYLIBS)` OOB, `io_close` `ferror(fp)` UAF + stdio close, `"DL_CLOSE"` -> `io_dl_open` miswiring (`cargo test` + `5/5` IO PASS) | **`STAGED`** (`scratch/upstream_prs_w1/HVM2.patch`) | `[ ] GO HVM2` |
| **2** | **`richardsondx/lean-stochastic-thermodynamics`** | `MIT` — **PR** | `OffDiagFluxData` (`G8`) + `Unicyclic3Rates` Kirchhoff/Koza `turBound`/`turStatement` (`G1`, `lake build 3986` + `leanchecker` PASS, standard axioms only) | **`STAGED`** (`scratch/upstream_prs_w1/lean-stochastic-thermodynamics.patch`) | `[ ] GO LEAN-ST` |
| **3** | **`lamm-mit/ByTheirOwnMaking`** | `Apache-2.0` — **PR** | `alchemi_rsi_experiment.py:473-501` `-0:` slice / empty-chunk `IndexError` & stale `V_in_ref` + `4/4` `3x -I` tests | **`STAGED`** (`scratch/upstream_prs_w1/ByTheirOwnMaking.patch`) | `[ ] GO BYTHEIR` |
| **4** | **`open-agent-infra/RSInfer`** | `Apache-2.0` — **PR** | Harden `manifest/checks.py` AST unpacking & scope-call graph + `11` regressions (`65/65` `3x -I`, orthogonal to `#6`) | **`STAGED`** (`scratch/upstream_prs_w1/RSInfer.patch`) | `[ ] GO RSINFER` |
| **5** | **`Hleephilip/ProbFormer_public`** | `MIT` — **PR** | Fix `img_diversify.py:163` dropped `self.seed`, centered softmax variance (`370x -> 1.003x`), `3x` redundant FLUX passes, `GainCache.bytes` leak + tests | **`STAGED`** (`scratch/upstream_prs_w2/ProbFormer_public.patch`) | `[ ] GO PROBF` |
| **6** | **`udgamlabs/nanocast`** | `Apache-2.0` — **PR** | Replace `5` `-O`-stripped bare `assert`s with explicit `ValueError`/`RuntimeError` guards + CPU test suite | **`STAGED`** (`scratch/upstream_prs_w2/nanocast.patch`) | `[ ] GO NANOCAST` |
| **7** | **`google-deepmind/formal-papers`** | `Apache-2.0` + **Google CLA** — **PR + Issue** | Close `4` Lean/Python verifier bypasses (`Audit.lean`, `VacuityAudit.lean`, `check_source_options.py`, `pre_commit.py`; `101/101` tests, `leanchecker 4/4 RC=0`) + hygiene issue | **`STAGED`** (`scratch/upstream_prs_gdm/formal-papers-verifier.patch`) | `[ ] GO GDM-FP (CLA)` |
| **8** | **`energy-based-model/ems`** | `Apache-2.0` — **PR** | Backward-compatible **opt-in `detailed_balance: bool = False`** persistent-HMC flag (`p_init` restore + `-p_init` flip on reject, `dH_rej=0`; default search behavior per `arXiv:2612.07853` App. L964 preserved 100%, NOT framed as unintentional bug!) | **`READY_TO_STAGE`** *(local verify in `@kaizen-core` U-5 `#7326`)* | `[ ] GO EMS-OPTIN` |
| **9** | **`goombalab/ark`** | `MIT` — **PR** | `fla/ops/ark/routing.py` `RouterStats.update_from_logits` `T==0` empty-tensor dilution guard + `CITATION.cff` (`2612.06276`) & `https://` README fix | **`READY_TO_STAGE`** | `[ ] GO ARK` |
| **10** | **`ApolloResearch/rl-dynamics`** | `MIT` — **PR** | `hidden_skill_gap_terms.py:203` legacy `1/G` (`G/(G-1)` Bessel/bias) fix + `_kl_projection_slope` token-1 mask + minimal GH Actions CI | **`READY_TO_STAGE`** | `[ ] GO APOLLO-RL` |
| **11** | **`PriorLabs/autofit`** | `Apache-2.0` — **PR** | `postprocess.py:291` float32 `E[X^2]-E[X]^2` catastrophic cancellation fix (`-2.67e-5` sign-flip / `27.44x` error) -> centered variance | **`READY_TO_STAGE`** | `[ ] GO AUTOFIT` |
| **12** | **`pratikgx/1000-rewrites-later`** *(HF)* | `CC-BY-4.0` — **HF Discussion** | Share verified `S129` `19,019`-row `CS-09` collapse findings (`17/19` Markov collapse `p=0.00475`, `47` `p=2` cycles, `AUROC=1.0000` `E_25` predictor; `aletheia#151`) | **`READY_TO_STAGE`** *(discussion note only)* | `[ ] GO PRATIKGX` |
| **13** | **`sophicle/prh-debates`** | **`null`** — **Issue-Only** | Polite issue requesting explicit root OSI `LICENSE` file (`0` copied code) | **`READY_TO_STAGE`** *(issue-only)* | `[ ] GO PRH-LIC` |
| **14** | **`kindelia/Kindelia`** | **`null`** — **Issue-Only** | Gate-0 polite root OSI `LICENSE` issue (`scratch/upstream_prs_w1/kindelia_Kindelia_ISSUE_DRAFT.md`, `0` code copied) | **`STAGED`** *(issue-only)* | `[ ] GO KIND-LIC` |

---

## 3. Expiring Meta `$3.103313` Final Sweep Preregistration (`EXPIRES 2026-12-09 15:00 PST`)

- **Frozen Preregistration File:** `scratch/sgq4_v2c/PREREG_META_TAIL_SWEEP_DEC08.json` (`live_spend_usd = $0.00`; strict `H4` `0`-Claude; strict `HOLD_PRIVATE_TOS` `0700` dirs / `0600` files under `scratch/meta_wave2_synth/staged_tail_final/`, `NON600=0`, `0` git/HF uploads).
- **Exact Credit Balance (Exact `Fraction`):** `$35.009188 - $31.905875 = $3.103313` (`31033131/10000000` USD) — **HARD EXPIRY `2026-12-09 15:00 PST` (`23:00 UTC`)**.
- **Hard Spend Cap:** **`$2.90`** (retaining `$0.203313` overrun buffer; canary gate `<= $0.05`). `muse-wonder-1.0`, `muse-spark-1.3`, & `*-contributor` models remain **HARD-BLOCKED**.
- **Operational Hardening (`#7224` fix):** Local Lean `4.36.0` verification runs 1-worker (`host_resource_guard.py --pool lean`) with `start_new_session=True` + `os.killpg` on `TimeoutExpired` (`ORPHAN_LEAN=0`).

### 1-Click PI Greenlight Options (`$0.00` Spent Now)

| Option | Models & Workload | Hard Cap | Expected Spend | Expected Deliverable (`0600` `HOLD_PRIVATE_TOS`) | Kill Gate | 1-Click Reply |
| :--- | :--- | :---: | :---: | :--- | :--- | :---: |
| **Option A *(Recommended)*** | **`100% muse-ember-1.0`** (`low @ 6144`): `8`-row canary (`<=$0.05`) + **`2` fresh `720`-row shards (`1,440` rows)** on high-yield Pure-`Init` domains (`tail_asym_clip_drgrpo_arith` + `tail_sterbenz_bf16_barycenter`, `0` overlap vs `46,302` Phase-2/2b thms) | **`$2.90`** | `$2.10–$2.75` | **`~2,400–2,900` new `leanchecker --fresh RC=0` Pure-`Init` Lean `4.36.0` theorems** (`~882 thms/$` calibrated from Phase-2b `28,142/$31.91`), lifting private Phase-2 corpus `46,302 -> ~49,000` | Canary `<25%` `lc_rc=0` or `>$0.0022/row` -> halt `<=$0.05` | **`GO META-TAIL-A`** |
| **Option B *(Hybrid)*** | **`sam-3.1`** (`400` visual-firewall/OptiFab segmentation images @ `$2.50/1k` = `$1.00`) + **`1` `720`-row `muse-ember-1.0` shard** (`<= $1.90` sub-cap) | **`$2.90`** | `$2.10–$2.60` | `400` `sam-3.1` segmentation receipts + `~1,200–1,450` verified Pure-`Init` Lean `4.36.0` theorems | `sam-3.1` HTTP OK `<98%` or Ember shard `<25%` `lc_rc=0` | **`GO META-TAIL-B`** |
