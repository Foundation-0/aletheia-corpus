# Exoskeleton Wave 1 — Live Ecosystem Triage (`ahraz` / `43therean`)

- **Snapshot Timestamp (UTC):** `2026-11-24T12:12Z`
- **Access & Safety Mode:** Read-only live GitHub survey under `43therean` (`0` GitHub writes, pushes, comments, or merges). Visibility verified `private == false` on all **`96` public repositories** across `Foundation-0` (`47`), `Moissanite-Labs` (`31`), `aska-physical` (`12`), and `siliconcordat` (`6`); all non-public repositories excluded.
- **Companion Plan:** `cartography/PUBLIC_GITHUB_LANDING_PLAN.md` (updated with Section 6: Exoskeleton Wave 1–2 Landing Plan).

---

## 1. Deep Technical Triage of the Three Priority Open PRs

### 1.1 `Foundation-0/aletheia-shell#2` (`fix/prep-boot-drive-hardening`, `zero-aska`, `bb5d80de`)
- **Live State:** `OPEN`, `draft=False`, `mergeable=True` (`CLEAN`), `+95/-26` across `1` file (`bin/prep-boot-drive.sh`), addressing `@zero-aska`'s five open issues `#3–#7` filed after `#1` (`5cdff716`).
- **Read-Only Merge-Tree vs Live `main` (`5557bc0d`):** `git merge-tree --write-tree main pr2` -> **`RC=0`** (`tree=a7646824`).
- **What Is Solid:** Interactive device-basename confirmation gate (`--yes` override), source-based `findmnt` live-USB guard catching `/run/archiso/*`, `/run/live/*`, `/sysroot*`, ISO-on-target check, mandatory `<iso>.sha256` verification (`--allow-unverified-iso` override), `0x55AA` hybrid-MBR signature check, `DEV="$(readlink -f "$DEV")"`, `chown "$OWNER"` fix, and upfront `START_SECTORS + 1 GiB <= DEV_SECTORS` capacity check.
- **Three Concrete Blockers Caught Before Merging:**
  1. **[CRITICAL — Wrong Base Branch (`feat/prep-boot-drive` Already Merged)]:** PR `#2` targets `base_ref=feat/prep-boot-drive` (`5cdff716`), NOT `main`. Because `#1` merged `feat/prep-boot-drive` into `main` (`5557bc0d`) at `10:48:53Z` (1 minute after `#2` opened at `10:47:49Z`), merging `#2` as-is would **never land on `main`**.
     - *Fix:* Retarget PR `#2` base branch to `main` (verified `merge-tree RC=0`) and add `Closes #3, Closes #4, Closes #5, Closes #6, Closes #7` to the PR description.
  2. **[HIGH — Silent EFI-Partition Destruction on `partprobe` Failure (`bin/prep-boot-drive.sh:261,271,278`)]:** Line 261 runs `partprobe "$DEV" || true` (silently ignoring kernel partition-table reread failures such as `EBUSY` from an automounter race), and line 271 then selects `PART="$(lsblk -nr -o TYPE,PATH "$DEV" 2>/dev/null | awk '$1 == "part" { print $2 }' | tail -n 1)"`. If the kernel did not register the newly appended partition, `tail -n 1` **silently returns the existing last ISO partition** (typically `${DEV}2`, the UEFI EFI System Partition) and line 278 formats it as ext4, destroying UEFI bootability while printing `=== SUCCESS ===`. (Previously, hardcoding `${DEV}3` failed closed when the new partition did not appear.)
     - *Fix:* Require `partprobe` / `partx -u` success (or retry after `unmount_device_tree`), verify the partition count increased by exactly `1`, AND match the appended partition by its exact start sector (`lsblk -nr -o TYPE,START,PATH "$DEV" | awk -v s="$START_SECTORS" '$1=="part" && $2==s {print $3}'`).
  3. **[MED — Non-Root `--dry-run` Broken + False Destructive `ERR` Alarm (`bin/prep-boot-drive.sh:119,130-133,141`)]:** Line 119 explicitly permits non-root `--dry-run`, yet line 141 calls `blockdev --getss "$DEV"`, which opens the raw block device and fails for non-root users (`blockdev: cannot open /dev/nvme0n1: Permission denied`, `rc=1` empirically reproduced on `ahraz`!). Worse, `trap 'on_error $?' ERR` is registered at line 133 **before** read-only preflight checks and `--dry-run`, so any preflight failure prints the false alarm `"$DEV may be partially written (ISO flashed; data partition possibly missing)"`.
     - *Fix:* Replace `blockdev --getss "$DEV"` with `lsblk -dn -o LOG-SEC "$DEV"` (reads sysfs without requiring root; verified `512` / `4096` live as non-root on `ahraz`), and register `trap 'on_error $?' ERR` only immediately before the destructive write section (after `--dry-run` exits and interactive confirmation passes).
- **Coordination Note:** Zero file overlap with our upcoming `aletheia-shell` branch (`bench/rtx3080_sm86_silicon_probe.cu` + `bin/launch-screenpad-hud.sh`).

### 1.2 `Foundation-0/cave-expedition#25` (`study/amendment4-code`, `orda-aska`, `1561d0db`)
- **Live State:** `OPEN`, `draft=False`, `mergeable=True` (`BLOCKED`, `REVIEW_REQUIRED`), **`8/8` CI GREEN**, `38` files (`+1700/-408`), strictly under `verification/outside/continuum-four-transformations/`, closing the code half of issue `#24`.
- **Governance & Preregistration Integrity:** Exemplary discipline — zero plan files altered (`PREREG.md`, `AMENDMENT_1..4.md`, `FETCH_MANIFEST.tsv` byte-identical to `main @ b2ef206e`), zero K1–K5 runs executed on any epoch, `700/700` `MANIFEST.sha256` entries verified, and `37/37` diff mutants killed after honestly voiding an earlier broken-baseline sweep.
- **Line-by-Line Code Audit Findings:**
  - **`C1` (`src/transfer.py:126-202`) — VERIFIED SOUND:** `adverse_rule(n_le, R)` enforces exact integer `40 * n_le < R`, rejects `bool`/`np.bool_`/non-`int`/`R < 1`/out-of-range `n_le`. `transfer_test` keeps `p = Fraction(1 + n_ge, R + 1)` with `n_ge = R - n_lt` (ties still count against `w_A`, so `p` is invariant), while `n_le = n_lt + n_tie` removes false `"adverse"` calls on all-tied cases (`40 * R < R` is `False`) and hits the exact boundary `2499 < 99999/40 < 2500`. Non-finite scores fail closed (`nonfinite=True`, `p=1`, `adverse=False`, `pair_result -> "neither"`).
  - **`C2` (`src/law2b.py:172-275`) — VERIFIED SOUND:** `untested_instances` validates every instance against `FAMILY_OF`; `holm_family` refuses any computed test of an untested instance so `levels.holm(m=102)` treats it as `p=1`; `search_state` strictly prevents `"final"` whenever any listed instance is untested (`"transformed core"` > `"unresolved"` if `untested` > `"final"`). *(Minor nit: `search_state` filters `untested` by membership in `listed` without checking unknown instance names if called directly without `untested_instances`.)*
  - **`D14` (`src/keys.py`) — VERIFIED SOUND:** `rng(key, epoch)` has no default for `epoch`, forcing explicit propagation across `src/` and `par.pmap` worker items.
  - **`C3` Ledger Guards (`known_answer/run_full.sh`, `known_answer/epochs.py`) — Two Concrete Hardening Catches:**
    1. **[MED — Unchecked `EPOCHS_started.tsv` Write Without `set -e` (`known_answer/run_full.sh:323-324`)]:** `run_full.sh` does not enable `set -e` and only creates `$RES` (`mkdir -p "$RES"` at L305), never `$BUILD`. If `$BUILD` does not exist or `$STARTED` cannot be opened, lines 323–324 emit a shell redirect error and **continue running the full-count tests without recording the epoch in `$BUILD/EPOCHS_started.tsv`**. (Lines 312–313 also hardcode `/usr/local/bin/python3.14`.)
       - *Fix:* Run `mkdir -p "$BUILD"` and fail closed (`|| { echo "refused: cannot record $STARTED"; exit 2; }`) on writing `$STARTED`.
    2. **[LOW — Date Regex & Unbounded Digit Length (`known_answer/epochs.py:118,121`)]:** Line 121 accepts impossible calendar dates such as `2026-19-39` (replace regex check with `datetime.date.fromisoformat`), and `int(epoch)` at line 118 has no digit-length cap, so a `>4300`-digit epoch string raises plain `ValueError` that escapes `except (OSError, LedgerError):` in `main()`.
- **Next Actions Before Epoch-1 Runs:** (1) Independent reviewer reproduces `key_check.py`'s 417,545-key epoch-0 SHA-256 against `main @ b2ef206e` and reviews the two `C3` catches; (2) route `Q4-1..Q4-5` in `AMENDMENTS_NEEDED.md` to the plan's author (especially `Q4-2` fixed K1 generators before K1 epoch-1 and `Q4-5` K2/K3 round accounting); (3) coordinator logs seen outcomes and names the reviewed commit.

### 1.3 `Moissanite-Labs/ml-os#6` (`geminus/2026-11-19-m1-runtime-findings`, `averr035`, `9b7ccd89`)
- **Live State:** `OPEN`, `draft=False`, `mergeable=True` (`BLOCKED`), `8/8` CI GREEN (`ubuntu-24.04`, `windows-2022`, `macos-15`, `Analyze`, `CodeQL`), **`CHANGES_REQUESTED`** by `@ahrazzle` (`grk-proof` content review, `2026-11-20T07:34Z`), `113` files (`+63442/-1`).
- **Critical Zero-Conflict Finding for Exoskeleton Wave 1:** Against live `origin/main` (`28bcd490`, which already merged `#1`'s 48 seed files), PR `#6`'s actual delta is strictly **`65` additive files under `receipts/geminus-2026-11-19/`** (`0` files touched in `src/`, `tests/`, `profiles/`, `blueprints/`, `bin/`, or `README.md`!). Therefore, our real-silicon **`UX582HS` hardware fix branch** (`fix/ux582hs-live-silicon-probe-and-vram-baseline` covering `src/ml_os/probe.py:254` `lspci -Dnns`, NVIDIA `615.78.08` `2 MiB` KMD VRAM baseline, and ScreenPad Plus `DP-3` reference) has **ZERO merge overlap** with `#6` and can ship immediately.
- **Why `#6` Remains Blocked (`4` Evidence-Record Fixes + `2` Editorial/Privacy Notes):**
  1. `25/60` `artifact_sha256` digests were computed over Windows CRLF bytes rather than the LF bytes committed under `.gitattributes`, and `23/60` hashed inputs (`harvest_v1.npz`, GGUFs, thermal CSV/logs) are absent from the commit.
  2. Read-first note `013` and `REVIEW_ROUND_2.md` still claim round-2 fixes are `"not all applied"` / `"nothing has been sent"`, contradicting the already-updated packets `009`/`010`/`011`.
  3. `ROOT_CAUSE_NOTES.md` marks `llama.cpp` source line citations `"Verified"` without the `llama.cpp` tree or scratch scripts in the repo, and `96.6 W` in packet `010` cannot be recomputed because `thermal-nvsmi.csv` is absent.
  4. `013` states `"34/14"` effective samples without scoping to run 2 (run 1 is `47/20`), and links non-existent paths (`receipts/REVIEW_ROUND_3.md`, `m1\out\`).
  - *Privacy & Title Notices:* `make_005.py:268`, `make_011.py`, and `REVIEW_ROUND_2.md:41` reference a personal laptop hostname and Tailscale node in a public repo; `"M1"` in the PR title is a milestone label (runs used RTX 3080 Laptop CUDA, not Apple M1).

---

## 2. Live Core Ecosystem Deltas (`2026-11-24T08:04Z -> 12:12Z`)

### 2.1 `Foundation-0/aletheia` (`main @ e750006f` — `9` PRs Merged!)
- **Merged Since Pass 2:** **`#38`** (stop S31/S34 writing `/dev/null`), **`#44`** (`calculus`/`diagnose`/`mde` bounds), **`#45`** (data-rights/sign-off + `CS-04` synthetic exemption), **`#46`** (spec count binding + v2 protocol), **`#47`** (sibling cross-links + Gate-5 + external evidence index), **`#48`** (null-mutant control in `mutator.py` + `220/220` `gates_v2` R5 kills), **`#49`** (`audit-check` N2 novelty + `STALE`/`UNKNOWN` pins), **`#50`** (**CI now automatically runs every `evidence/` track test & certificate check!**), and **`#51`** (`mutator.py` refusal shapes + lexical guard-alias scoping!).
- **Remaining Open PRs (`4`, all ours) — Exact Live `merge-tree` vs `e750006f`:**
  - **`#31`** (`86373326` R3 FF already pushed at `08:47Z`): `MERGEABLE`, `11/11` CI GREEN, **`RC=0`** (`tree=78f0e42b`) -> ready for `@orda-aska` re-review!
  - **`#35`** (`c5a5513b` remote; local R2 FF `2ec35725` in `AUDIT-AL-SAFETY-R3`): `MERGEABLE`, `11/11` CI GREEN, **`RC=0`** (`tree=2534028e` on `2ec35725`) -> ready to push FF once R3 signs off!
  - **`#32`** (`8b1e49c1` remote; R4 FF completing in `publish/aletheia-v21-upgrades/`): `MERGEABLE`, `10/10` CI GREEN, **`RC=0`** (`tree=bc01711f`).
  - **`#34`** (`b1d69d78` remote): **`CONFLICTING` (`DIRTY`)** on `aletheia/audit_check.py` against merged `#46` -> R3 merge/resolution + live `Lean 4.36.0` fixture checks underway!
  - **Staged Local (`0` PR yet):** `publish/aletheia-continual-toroid-flow @ 73d4cef4` -> **`RC=0`** (`tree=9ac57189`) vs live `e750006f` (clearing `AUDIT-AL-TOROID-FLOW-R2`).
- **New Open Issues to Track:** **`#52`** (`zero-aska`, `08:24Z`: Track S38 post-merge follow-ups — tighten Pillar 3/4 claims against Gottesman–Knill & Silq type-checker, prior-art check for hardcoded `N1`, fix Test 98 non-daemon swapper hang), **`#39–#43`** (`orda-aska`: shared platform-skip helper, evidence-track CLI contract, rounded-table note, atlas pin `twin-check`, ruleset last-push-approval reviewer guide).

### 2.2 `Foundation-0/math0` (`main @ a4af6ff5` — `3` PRs Merged!)
- **Merged Since Pass 2:** **`#18`** (Round-5 pure-math), **`#22`** (Alpoge–Deligne & `generalised.si`), and **`#29`** (`/dev/null` -> scratch FIFO fix across all 7 S22–S39 studies!).
- **Key Open PRs — Exact Live `merge-tree` vs `a4af6ff5`:**
  - **`#19` (`b1f3ae66`), `#20` (`7320c200`), `#21` (`8c496ddc`):** All `MERGEABLE`, **`RC=0`**! All three were **`APPROVED` by `@zero-aska` at `08:03Z`**, then auto-dismissed on `08:05Z` branch merge-ups -> **ready for immediate re-approval and merge (`11` studies)!**
  - **`#23` (`1026ae8b`, `RC=0`) & `#24` (`25585bdc`, `AUDIT-MATH0-24R3 VERIFIED`, `RC=0`):** Both R2/R3 FF commits are already pushed on GitHub -> ready for `@orda-aska` re-review!
  - **`#17` (`2060e174`):** **`CONFLICTING`** on `README.md` only (`RC=1`) -> drop/reconcile `README.md` hunk to unlock.
  - Legacy/collaborator: `#1` (`CONFLICTING`), `#3` (`CONFLICTING`, `orda-aska`), `#4` (`MERGEABLE`, `orda-aska`), `#9` (`MERGEABLE`, `zero-aska`).

### 2.3 `Foundation-0/cave-expedition` (`main @ b2ef206e` — `4` PRs Merged!)
- **Merged Since Pass 2:** `#22` (outside rulings beside internal labels + count corrections), `#23` (R5 must-fail suites, `aletheia` CI job, `check_003` hash pin, `EXPEDITION_ROOT` pin), `#6` & `#8` (four-transformations prereg + known-answer baseline).
- **Instant Unblock on `#19` (`twin-coherence.yml`, `b3164a90`, `8/8` CI GREEN, all threads resolved):** Still `BLOCKED` (`REVIEW_REQUIRED`) solely because `@orda-aska` pushed the last commit (`b3164a90`) and then approved their own push — tripped by GitHub's **last-push approval rule** (also documented in `aletheia#43`). **One approval from `43therean` merges `#19` immediately!**

### 2.4 `Moissanite-Labs/siliquant` (`main @ ed5fbd54` + LIVE `A_16` Breakthrough on `#77`!)
- **MAJOR LIVE SCIENTIFIC BREAKTHROUGH ON `#77` (`orda-aska`, `09:03Z` & `11:31Z`, branch `bayan/charming-gates-jlas14`):**
  1. **Real-Weight Extended Hamming Lattice Sweep (`5e71a25`, `14/15` predictions hold, data-free WikiText-2 KL vs FP16):**
     - **4.5 bits:** **`A_16`** is the #1 data-free arm (`Qwen2.5`: `0.018974`, `SmolLM2`: `0.047957` [`-2.4` SE vs `E8_Had`], `Llama-3.2`: `0.034455` [`-2.2` SE vs `E8_Had`]; with 10 `ffn_down` cols kept on Llama-3.2: `0.024053`). `A_32` failed H2 on Llama-3.2 (`0.039540`, `+4.3` SE above `E8_Had`).
     - **3.0 bits:** `A_16` beats `Integer` and every `E8` arm on both `Qwen2.5` (`0.160368` vs `0.169338` E8) and `SmolLM2` (`0.380994` vs `0.419643` Integer; `A_32` `0.358845`).
     - **Fair Baselines:** `Q4_K_M@16` improves over committed `Q4_K_M`, yet every ball lead still holds; `NF4` trails `E8_Had` by `26.5–46.4` SE.
  2. **Packed 18-Byte / 32-Weight `A_16 × A_16` File (`shape/hampack.py`, `49283ff`, `6/6` predictions hold across all 3 models, byte-for-byte identical file size to `Z^32`!):**
     - **KL Ratios vs `Z^32` (`ballpack`):** No kept cols: `0.864` (`+5.2` SE Qwen2.5), `0.888` (`+4.6` SE SmolLM2), `0.765` (`+12.7` SE Llama-3.2). Ten `ffn_down` cols kept: `0.842` (`+6.2` SE), `0.826` (`+7.3` SE), `0.786` (`+12.4` SE) — beating `Q4_K_M@16` by **`15.0 / 14.9 / 21.8` SE**! Weight error `-0.827..-0.828` dB across all 6 files.
     - **Direct `Track S49` RTX 3080 GPU Hook:** CPU single-core decode dropped to `9.4–10.1 M weights/s` (`2.5–3.0×` slower than `Z^32` due to a `49×` larger count table), AND `@orda-aska` explicitly identified **72-byte / 128-weight blocks** (`560-bit` `hammingindex` + `16-bit` scale, an additional `3.1–6.7` SE KL win!) as the next target format! Our `Track S49` Ampere `sm_86` CUDA/Triton fused `A_16` GEMV kernel shootout lands squarely on this exact bottleneck.
- **Other `siliquant` Open Items:** `#58` has our `07:05Z` `12B`/`E4B` tomography addendum (`exp/gemma-ball-results` remains at `4f1d31a8`, `8/34` partial `E4B`); `#67` (`brief.txt`) remains `CHANGES_REQUESTED` on our 4 table/label catches; `#72` (Inkling-2-Mini) links to merged `#78`; `#54` is `CONFLICTING`; `#57` is draft.

### 2.5 `Moissanite-Labs/weft*` & `siliconcordat/weft`
- **`Moissanite-Labs/weft` (`main @ 0ca1ef9d`):** **`#211`, `#217`, `#224`, and `#225`** (rebased `06:59Z`, conflict cleared!) are ALL **`MERGEABLE` + `13/13` CI GREEN** (`REVIEW_REQUIRED`). **`#227`** (`WEFT-T5`) is `12/13` CI GREEN with **only `DCO` failing** (needs `git commit --amend -s` / DCO sign-off).
- **`Moissanite-Labs/weft-loom` (`main @ 4b6b7145`):**
  - **`#37`** (`zero-aska`, DAWE 4090) is **`APPROVED` + `CLEAN` + `9/9` CI GREEN — ready to merge.**
  - **`#48`** (`orda-aska`, Gemini cells Block 2 Part A, updated `08:11Z` — pilot's building gap **did not hold**: A1 `-0.087` p=`0.4286`, A2 `-0.121` p=`0.2286`, A3 holds `0.292 vs 0.167`) is `MERGEABLE`, `8/9` CI GREEN, failing **only CodeQL** on 2 clear-text `secret` alerts (`experiments/gemini-cells-relay-2026-11-17/referee/relay.py:177` and `run.py:161`).
  - **`#42`** (`abu-aska`, repair Simpson/null law) is `MERGEABLE`, `9/9` CI GREEN (`REVIEW_REQUIRED`).
- **`Moissanite-Labs/weft-eido` (`main @ be276652`):** `#8` (`MERGEABLE`, `5/5` CI, `BEHIND`), `#22` & `#25` (`MERGEABLE`, `5/5` CI, `REVIEW_REQUIRED`); `#11/#14/#15/#17` are `APPROVED` but `CONFLICTING`. **`Moissanite-Labs/weft-corpus`:** `0` open PRs/issues.
- **`siliconcordat/weft` (`main @ 5ac9e218`):** `#11` (`docs/contextual-compute`, `CHANGES_REQUESTED` — part of the 5-repo contextual-compute set with `exo#6`, `loom#5`, `mde#6`, `warp#9`), `#10` (`orda-aska` draft `safetensors` header).

---

## 3. Complete Cross-Org Open-PR Action Matrix (`70` `abu-aska` PRs + Key Collaborator PRs)

### Bucket A — Immediately Mergeable (`APPROVED` + `CLEAN`, or 1-Approval Unblock)
| Repo & PR | Author | State / CI | Exact Action for `43therean` |
| :--- | :--- | :--- | :--- |
| **`Foundation-0/cave-expedition#19`** | `zero-aska` | `MERGEABLE`, `8/8` CI GREEN, all threads resolved | **1 approval** clears `@orda-aska` last-push rule -> **merge** (activates twin-check CI!) |
| **`Foundation-0/math0#19, #20, #21`** | `abu-aska` | `MERGEABLE`, `RC=0` vs `a4af6ff5` | Re-approve (dismissed on `08:05Z` merge-up after `@zero-aska` `08:03Z` approvals) -> **merge 11 studies!** |
| **`Moissanite-Labs/abios#34`** | `abu-aska` | `MERGEABLE`, `CLEAN`, **`APPROVED`** | **Merge immediately** |
| **`Moissanite-Labs/exo-desktop#117, #118`** | `abu-aska` | `MERGEABLE`, `CLEAN`, **`APPROVED`** (`11/11`, `7/7` CI) | **Merge immediately** (in order `#117` -> `#118`) |
| **`Moissanite-Labs/exofab#6`** | `abu-aska` | `MERGEABLE`, `CLEAN`, **`APPROVED`** (`4/4` CI) | **Merge immediately** |
| **`Moissanite-Labs/weft-loom#37`** | `zero-aska` | `MERGEABLE`, `CLEAN`, **`APPROVED`** (`9/9` CI) | **Merge immediately** |
| **`aska-physical/cfrp-truss#7`**, **`fibral-rigidity#8`** | `abu-aska` | `MERGEABLE`, `CLEAN` (NaN/Zone-B hardening) | Quick review + merge |
| *Other collaborator `APPROVED` + `CLEAN`:* `Moissanite-Labs/nullmodem#3`, `synbios#64` (`4/4`), `synmerit#17` (`6/6`), `siliconcordat#9`, `exo#1178/#1188/#1192`, `exo-cli#7/#9/#13/#14/#15/#17` | collab | `MERGEABLE`, `CLEAN`, **`APPROVED`** | Ready to merge on owner/steward cadence |

### Bucket B — `MERGEABLE` + CI Green, Ready for Review / Re-Review Ping (`0` Code Edits Needed)
- **Primary Core:** `Foundation-0/aletheia#31` (`86373326` R3 FF pushed, `11/11` CI GREEN, `RC=0`), `Foundation-0/math0#23` (`1026ae8b`, `RC=0`), `Foundation-0/math0#24` (`25585bdc` `AUDIT-MATH0-24R3 VERIFIED`, `RC=0`), `Moissanite-Labs/weft#211, #217, #224, #225` (all `13/13` CI GREEN), `Moissanite-Labs/weft-loom#42` (`9/9` CI GREEN), `Moissanite-Labs/warp-drive#70` (`2/2` CI GREEN).
- **Secondary `Foundation-0` / `Moissanite-Labs`:** `point-charges#23, #24, #26` (`1/1`), `incentre-lattices#106, #107, #111` (`3/3`), `gfq-codes#20` (`4/4`), `quotient-lp-bounds#5` (`6/6`), `quantum#1`, `continuum#2`, `heedle#9` (`5/5`), `synmerit#10` (`6/6`), `tokenpage#13` (`1/1`), `weft-eido#8/#22/#25` (`5/5`), `exo#1166/#1167` (`12/12`), `exofab#5/#18`, `scry#4`.

### Bucket C — 1 Crisp FF Fix / Local Branch Ready to Push
- **`Foundation-0/aletheia#35`** -> push verified R2 FF `2ec35725` (`RC=0` vs `e750006f`) once `AUDIT-AL-SAFETY-R3` signs off.
- **`Foundation-0/aletheia#32`** -> push R4 FF from `publish/aletheia-v21-upgrades/` onto `8b1e49c1` (`RC=0` vs `e750006f`).
- **`Foundation-0/aletheia-shell#2`** -> retarget base to `main` + fix `partprobe`/`tail -1` EFI hazard & non-root `lsblk LOG-SEC` / `ERR` trap placement.
- **`Moissanite-Labs/weft#227`** -> add DCO sign-off (`12/13` CI already green, only `DCO` failing).
- **`Moissanite-Labs/weft-loom#48`** -> rename/fix the 2 CodeQL clear-text `secret` lines (`relay.py:177`, `run.py:161`) to turn `9/9` CI green.
- **`aska-physical/*` macOS `skipTest` Wave (`7` PRs):** `cfrp-truss#5`, `fibral-rigidity#7`, `funi-floors#8/#9`, `impedence-analyzers#5`, `optifab#15` (`2ok/10f`), `venturi-collars#5` (audited in Exoskeleton Wave 1).
- **`siliconcordat/*` 5-Repo Contextual-Compute Docs (`CHANGES_REQUESTED`):** `exo#6`, `loom#5`, `mde#6`, `warp#9`, `weft#11`.
- **Other `CHANGES_REQUESTED` (`MERGEABLE`):** `Foundation-0/continuum#3`, `Foundation-0/f0#40`, `Foundation-0/hawking#1`, `Moissanite-Labs/exofab#15`, `aska-physical/cfrp-strengthening#17`.

### Bucket D — All `6` `CONFLICTING` `abu-aska` PRs Across All `96` Public Repos
1. **`Foundation-0/aletheia#34`** (`b1d69d78`) — `CONFLICT` on `aletheia/audit_check.py` vs merged `#46` (active R3 fix + live `Lean 4.36.0` fixtures underway!).
2. **`Foundation-0/math0#17`** (`2060e174`) — `CONFLICT` on `README.md` only (`RC=1` vs `a4af6ff5`; 1-file resolution unlocks 5 Round-4 studies!).
3. **`Foundation-0/cave-expedition#1`** (`d435976c`) — stale Wave-2 sync; supersede with clean targeted ledger sync after `#19` lands.
4. **`Foundation-0/math0#1`** (`140e4fff`) — legacy Oct-29 OEIS showcase; close or re-cut cleanly.
5. **`aska-physical/optifab#16`** (`b35d5de0`) — rebase onto `4f8c8a44` + macOS `skipTest` fix.
6. **`aska-physical/cfrp-strengthening#7`** (`242bae87`) — rebase + close `#4` review items.
