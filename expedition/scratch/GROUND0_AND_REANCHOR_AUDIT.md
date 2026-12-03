# `Foundation-0/ground0` Preservation Audit, `SOP-12` Re-Anchor, `diagnose` Triage & `S261` Live Progress

- **Timestamp (UTC):** `2026-12-02T13:53:04Z`
- **Role:** `@g0-scout-s261` (`profiles/probe.md`, strictly CPU-only, zero GPU/weight loads, zero touches to `PREREG_Q129.md` or `PRIOR_ART_AND_GAP_AUDIT_Q129.md`)
- **Scope:** Four bounded read/doc tasks per swarm board `#5643`

---

## 1. `Foundation-0/ground0` Preservation Audit (`SOP-9` / `SOP-14`)

### 1.1 Remote Metadata, Branches & Open Pull Requests
- **`gh repo view Foundation-0/ground0 --json isPrivate,defaultBranchRef,pushedAt,url`:**
  - `url`: `https://github.com/Foundation-0/ground0`
  - `isPrivate`: `false`
  - `defaultBranchRef`: `main`
  - `pushedAt`: `2026-12-02T03:32:22Z`
- **All Branches (`3`):**
  1. `main` — `25a55525c615c2086565d78b1892fd2c8436ec30` (`protected=false`)
  2. `claude/sharp-sagan-v5880e` — `93f271c69a802dc1aa70c66712899f230e994bfa` (`ahead_by=1, behind_by=0` vs `main`, open PR `#3`)
  3. `register/pi-packing-covering-dichotomy` — `42b467fbb98befbff22035602b988e4d325b1b77` (`ahead_by=1, behind_by=1` vs `main`; stale pre-squash branch from merged PR `#2`)
- **Open Pull Requests (`1` open; `2` merged):**
  - **PR `#3` (`OPEN`):** [`zero-aska`](https://github.com/Foundation-0/ground0/pull/3), `claude/sharp-sagan-v5880e -> main`, created `2026-12-02T04:17:43Z` — *"Register eight entries: three results on main and five pending pull-request heads"*. Adds `8` `N1` entries (`78 -> 86` entries, `52 -> 56` repos: `3` empirical pilots on `main` + `5` `exact-Q` pending PR heads in `incentre-lattices#106`, `point-charges#22`, `gfq-codes#19`, `finite-state-proofs#5`, `relative-equilibria#16`). Indexed Lean theorem count stays unchanged at **`1,203`**. CI (`verify` & `CodeQL`) = `success`.
  - Merged history: PR `#1` (`355813e`, `2026-12-01T09:51:10Z`), PR `#2` (`25a5552`, `2026-12-01T10:13:16Z`).

### 1.2 Local Clone Search, Git Log, Toolchain & Layout
- **Local Git Clone Status:** **No local `.git` clone of `Foundation-0/ground0` currently exists on disk** (`find /tmp $HOME -maxdepth 4 -name ".git"` -> 0 hits for `ground0`; prior build/PR clones in `$HOME/.cache/ground0-build`, `$HOME/.cache/s249-ground0`, and `$HOME/.cache/s249-ship` were already cleaned up; `/tmp/g0test-build` is an un-git-initialized static staging tree; `/tmp/ground0-qwen` and `/tmp/opencode/ground0` are Dec-01 scout workspaces).
- **Full `main` Commit Log (`3` commits total via `gh api`):**
  - `25a5552` (`2026-12-01T10:13:15Z`) `Register pi-packing-covering-dichotomy: 203 pure-Init Lean 4.36.0 theorems (#2)`
  - `355813e` (`2026-12-01T09:51:09Z`) `CI: write isolated-mode parity outputs outside repo root (#1)`
  - `062b110` (`2026-12-01T09:48:09Z`) `Publish ground0 preservation ledger: 77 entries, 1000 certified Lean theorems`
- **`lean-toolchain` & `lakefile.toml`:** **Absent (`HTTP 404`)** across `main` and all branches (`Foundation-0/ground0` hosts zero `.lean` source files; it is a pure provenance ledger indexing external public repositories).
- **Top-Level Layout:**
  - `.github/workflows/verify.yml`
  - `01-pi-base-polytopes-and-lattices/` .. `11-bio-digital-swarms-and-collaborative-fabrics/` (each with `PROVENANCE.json`, `README.md`)
  - `INDEX.md`, `LICENSE` (`Apache-2.0`), `PRESERVATION_POLICY.md`, `PROVENANCE_MANIFEST.json`, `README.md`, `SHA256SUMS`, `scripts/verify_ground0.py`
- **Currently Indexed Lean `4.36.0` Packages on `main` (`1,203` theorems across `5` packages):**
  1. `pi-packing-covering-dichotomy` (`203`, `S249`, `Foundation-0/continuum#32` @ `d02c95b9`)
  2. `schur-steklov-galois` (`230`, `S243`, `Foundation-0/continuum#30` @ `d12fcf82`)
  3. `kahler-schur-ptkrein` (`266`, `S245`, `Foundation-0/continuum#31` @ `43f4e0a8`)
  4. `strassen-spectrum-dsi` (`292`, `S247`, `Foundation-0/math0#74` @ `df559baf`)
  5. `boltzmann-lumpability-metashield` (`212`, `S248`, `Foundation-0/formal-claims-audit#21` @ `6b1347dd`)

### 1.3 Missing Sealed/Audited `track-s*` Lean Theorems (`S250..S261`)
Per `PRESERVATION_POLICY.md`, `Foundation-0/ground0` only links commits already published on public (`isPrivate=false`) origin repositories. Live GitHub checks confirm **none** of the `S250..S261` Lean packages below have landed on `Foundation-0/continuum`, `Foundation-0/math0`, `Foundation-0/aletheia`, or `Foundation-0/formal-claims-audit` `main` yet (nor in `ground0` `main` or PR `#3`):

| Track / Arm | Status | Lean Root & Toolchain | Audited `#print axioms` Decls | In `ground0`? | Notes |
|---|---|---|---:|:---:|---|
| **`S250`** (`track-s250-continuum-core-option2`) | Verified (`CONTINUUM_CORE_RECEIPT.md` + `S260` anchor) | `core/` (`ContinuumCore`, `v4.36.0`, `lakefile.toml` `packages=[]`) | **`444`** | **No** | `6` `.lean` files (`294` in initial receipt + `SinEnclosure.lean` addition) |
| **`S251..S255`**, **`S257..S258`** | — | `0` `.lean` files | `0` | N/A | Non-Lean tracks |
| **`S256`** (`track-s256-resistance-solg-lean/arm_a_lean/`) | R1 Blinded `PASS` (`0` defects) | `S256Resistance.lean` (`v4.36.0`, standalone `.lean`) | **`31`** | **No** | `6` zero-ax, `25` `[propext]` |
| **`S259` Arm A** (`track-s259-wall-breaker-continuum/arm_a_lean_adelic`) | **SEALED** (`4/4` R2 `PASS`, `2026-12-02T05:57Z`) | `Lean/` (`WallBreakerA`, `v4.36.0`, `lakefile.toml` `packages=[]`) | **`228`** | **No** | `146` zero-ax, `7` `.lean` files |
| **`S259` Arm C** (`track-s259-wall-breaker-continuum/arm_c_pisot_period`) | **SEALED** (`4/4` R2 `PASS`, `2026-12-02T05:57Z`) | `Lean/` (`TrigCReal`, `v4.36.0`, `lakefile.toml` `packages=[]`) | **`416`** | **No** | `28` zero-ax, `6` `.lean` files (`S259` combined = **`644`**) |
| **`S260` Arm 1** (`track-s260-trigcreal-unconditional-upgrade/arm1_niven_engine`) | **SEALED** (`3/3` R1 `PASS`, `2026-12-02T13:30Z`) | `Lean/` (`TrigCReal`, `v4.36.0`, `lakefile.toml` `packages=[]`) | **`702`** | **No** | `52` zero-ax, `5` `[propext]`, `1` `[Quot.sound]`, `644` both |
| **`S260` Arm 2** (`track-s260-trigcreal-unconditional-upgrade/arm2_s243_s244_upgrade`) | **SEALED** (`3/3` R1 `PASS`, `2026-12-02T13:30Z`) | `Lean/` (`S243S244Upgrade`, `v4.36.0`, `lakefile.toml` `packages=[]`) | **`190`** | **No** | `1` `[propext]`, `189` both; upgrades `44/467` `S243/S244` |
| **`S260` Arm 3** (`track-s260-trigcreal-unconditional-upgrade/arm3_s249_nonade_upgrade`) | **SEALED** (`3/3` R1 `PASS`, `2026-12-02T13:30Z`) | `Lean/` (`S249NonADEUpgrade`, `v4.36.0`, `lakefile.toml` `packages=[]`) | **`255`** | **No** | `35` zero-ax, `15` `[propext]`, `205` both (`102` new non-ADE + `S249` upgrade; `S260` combined = **`1,147`**) |
| **`S261` Arm 1** (`track-s261-transverse-interpretability/arm1_smooth_dag_theory`) | **R2 `PASS`** (`0 P0 / 0 P1 / 2 P2`, `2026-12-02T13:00Z`) | `lean/` (`TransverseDAG`, `v4.36.0`, `lakefile.toml` `packages=[]`) | **`191`** | **No** | `151` zero-ax, `6` `[propext]`, `34` `[propext, Quot.sound]`; track `S261` Arms 2–3 still active |
| **Total Missing (`S250..S261`)** | — | — | **`2,457`** | **No** | **`1,982`** in sealed `S259+S260+S261 Arm 1` (`1,338` in `S260+S261 Arm 1`) |

---

## 2. `SOP-12` Standing Policy Capture

- Appended standing policy entry `SOP-12 Standing Policy — Foundation-0/ground0 Collection of All New Sealed Theorems` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`:
  - Post-edit SHA-256: `c9a6d935570e399f2e6fb22cb5e80d11e7b79145739a01005a58ec498e8c25ce`
  - `aletheia audit-check $HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md --safety-scan --include-host-hygiene` = **`PASS`** (`0` findings, `0` leaks, `0` CRLF).
- Matching row `GROUND0-REANCHOR-SOP12-AUDIT` queued/appended in `$HOME/Projects/expedition/verification/AUDIT_LOG.md` immediately after finalizing this report's SHA-256.
- **Sealed `Q129` Anchors Verified Untouched:**
  - `track-s261-transverse-interpretability/PREREG_Q129.md`: `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55` (`23,621 B`)
  - `track-s261-transverse-interpretability/PRIOR_ART_AND_GAP_AUDIT_Q129.md`: `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c` (`23,396 B`)

---

## 3. `aletheia diagnose` Triage (`CS-05`, `CS-10`, `CS-12`)

- **Command:** `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose $HOME/Projects/expedition` (note: running without `expedition_dir` returns usage error `RC=2`).
- **Summary Output (`RC=1`):** `overall_status = RELAPSE_DETECTED`, `health_score = 81.7`, `alert_count = 3`, `warning_count = 0` (`9/12` patterns `CLEAR` at `risk=0`; `3/12` `ALERT`):

1. **`CS-05` (`Glass Gate`, `risk=100`, `ALERT`, `6` evidence hits):**
   - `verification/checks/check_015_aletheia_framework.py:333-335` (*claims zero-float while containing float threshold/eigvalsh*): **False positive (NOT actionable)** — regression test harness writing a synthetic temp bad fixture (`"# exact zero-float check\ndef f(x):\n    assert abs(x) < 1e-12\n"`) to verify `CS-05` detection.
   - `probes/fractals/probe_all_n_theorem.py:27` (`1` bare `assert`), `probes/fractals/probe_dn_fold_exact.py:67-68` (`2` bare `assert`s), `probes/fractals/probe_e8_spinor_fold.py:41,48` (`2` bare `assert`s): **Actionable — low priority** (`5` real bare `assert`s stripped under `python3 -O` in legacy `probes/fractals/` scripts; no impact on active `S259..S261` pipelines).
   - `probes/gravity/probe4_witness_zeno_schur.py`: **Mostly false positive / minor docstring precision mismatch (low priority)** — Parts A & B are pure `Fraction + math.isqrt`, while L937-938 and Part C (L1059-1231) run secondary float64 Riccati/RK4 cross-checks (`< 1e-12` / `< 1e-11`) without top-level `numpy`/`scipy`, tripping `diagnose.py:315-321` against the `"ZERO floats"` phrase at L10.
   - `synthesis/optimal_inertia_rank.py`: **False positive (NOT actionable)** — core certification is pure `Fraction` with `reject_float` strict JSON; L730-733 converts eigenvalues to float solely in an auxiliary check comparing Shannon `r_eff = exp(H_1)` vs exact rank/Rényi-2 (`1e-12` tolerance).
2. **`CS-10` (`Sparse-Collision Denominator Collapse`, `risk=60`, `ALERT`, `1` hit):**
   - `verification/checks/check_031_audit040_aletheia_v12.py:105`: **False positive (NOT actionable)** — Aletheia regression test writing a temp bad fixture `scatter_reduce_('mean', idx, src, include_self=False)` to test `CS-10` detection.
3. **`CS-12` (`Trust-Boundary Shadow`, `risk=60`, `ALERT`, `1` hit):**
   - `verification/checks/check_057_audit067_aletheia_v140.py:258`: **False positive (NOT actionable)** — Aletheia regression test writing a temp bad fixture `re.compile(r'^[0-9a-f]{64}$')` to verify `CS12-REGEX-MISS` detection.

**Overall Actionability Assessment:** **Zero blockers** for `S259..S261`; `CS-10` and `CS-12` are 100% test-fixture false positives inside `verification/checks/`, and `CS-05` has 3 false positives plus 5 non-blocking bare `assert`s in 3 older `probes/fractals/` scripts. (Future `aletheia` improvement: exempt/isolate synthetic fixture blocks in `verification/checks/` inside `diagnose.py:297`.)

---

## 4. Live Progress of `fix-q129-a2` & `neon-interp-3` (Non-Invasive Snapshot)

### 4.1 Active Swarm Roster (`members.json` via `jq '.members | to_entries[] | select(.value.killed!=true)'`)
- `coordinator`: `phase=RUNNING`, `wake_mode=anything`, `model=gemini-4-neon-xhigh`, `wait_since=5643`
- `fix-q129-a2`: `phase=RUNNING`, `wake_mode=working`, `model=gemini-4-neon-xhigh`, `wait_since=5643`
- `g0-scout-s261`: `phase=RUNNING`, `wake_mode=working`, `model=gemini-4-hydrogen-xhigh`, `wait_since=5643`
- `neon-interp-3`: `phase=RUNNING`, `wake_mode=mentions`, `model=gemini-4-neon-xhigh`, `wait_since=5643`

### 4.2 `fix-q129-a2` (`track-s261-transverse-interpretability/arm2_superposition_grokking/`)
- **Live OS Process:** `PID 508102` active (`python3 -I -B .../arm2_verify.py`, started `07:52` local, `99%` CPU, `00:01:45` elapsed at `07:52:44` -> `00:06:54` CPU time at `07:53:18`).
- **Artifacts on Disk (no `.pt`/`.npy`/`__pycache__`):**
  - `arm2_verify.py`: updated `2026-12-02 07:52:16` (`168,349 B`, up from `168,018 B` at `07:28:14`).
  - Prior completed run (`2026-12-02 07:36:36`, `elapsed_s=474.288`, `peak_rss_mib=810.85`):
    - `STAGE1_VERDICT.json` (`725,571 B`, `sha256:6a6e7cbcee991655531a8610a1d36aa78225be470472b65765fd287b53373c17`): `overall_pass=false`, `overall_status="FAIL"`, `KG_2_1=PASS` (full `d in {8,16,32}`), `KG_2_2=FAIL` (`tx113_gelu` + `random_label` checks), `KG_2_3=PARTIAL` (`10/24` strict Welch + flatness clauses, `15/24` separation-only across `p in {97,113}` ReLU+GELU x `3` controls), `KG_2_4=PASS`.
    - `STAGE1_REPORT.md` (`35,952 B`, `sha256:7a947d79e72c4c1cffdc3885be177efa0712e0d674f41de960e98f0f98ecffa3`).
- **Assessment:** Actively re-running `arm2_verify.py` after `07:52:16` update; `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` will update once `PID 508102` + `3x -I` / `audit-check` finish.

### 4.3 `neon-interp-3` (`track-s261-transverse-interpretability/arm3_real_llm_tomography/`)
- **Live OS Process:** `PID 503052` active under `host_resource_guard.py --exec --min-mem-gib 5 --require-gpu-idle --timeout-seconds 900` (`PID 503047`, authorized in `#5631`), started `07:49` local (`99%` CPU, `~20.1%` mem, `00:05:26` elapsed at `07:53:18`) executing `arm3_verify.py --run-model gemma4`.
- **Artifacts on Disk (no `.pt`/`.npy`/`__pycache__`):**
  - `metrics_inkling_silqing.json` (`2026-12-02 07:00:08`, `80,626 B`, `sha256:022449bddaf8e23765c8ffaa9f454ee07f584850ee00045d0920ded1626e05e7`): `Silqing V2 .slqi` complete (`elapsed_s=270.691`, `peak_vram_gib=6.1797`, `post_teardown_allocated_bytes=0`).
  - `metrics_inkling.json` (`2026-12-02 07:29:44`, `68,062 B`, `sha256:e9e6a096caa96fe4061672e29e83fa7c553826b1b2e7902af817c404b0d93f92`): `SiliInkling-2-Mini-FormA` 48-pass streaming complete (`elapsed_s=213.713`, `peak_vram_gib=0.6942`; note `post_teardown_allocated_bytes=230471680`).
  - `arm3_verify.py` (`2026-12-02 07:49:20`, `257,637 B`, `sha256:06ae171860533baa401ddd544c4ac9634bc2d72b81f4780090834b6381caca69`).
- **Assessment:** `Inkling-2-Mini` (`Silqing V2` + `FormA`) receipts saved; `Gemma-4-E2B-it` (`--run-model gemma4`) is currently executing; `SiliGemma V2`, `Qwen2.5-1.5B` Base vs. Instruct, and final `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` assembly remain ahead.
