# AUDIT-208-S108-EXT2 — Independent Cross-Family Audit of Completed `Track S108` (`51` GPU Runs)

- **Report ID:** `AUDIT-208-S108-EXT2`
- **Date:** 2026-11-25
- **Target:** `track-s108-tokenizer-looping-bridge/` (`13` files) audited against immutable protocols `notes/sphere_pi_forces_2026_11_25/PREREG_S108_TOKENIZER_CROSS_POLLINATION_INKLING_LOOP.md` and `PREREG_S107_S108_AMENDMENT1_COUNCIL_HARDENING.md`
- **External Collaborator Provenance:** xAI Grok 4.7 Fast (`grok-4.7-build-fast`, `--reasoning-effort low`, Grok CLI `1.0.92`, session `01a213a8-ccf9-7d83-b7c3-e1d96a145aa2`, resumed cleanly after `--max-turns 14`, strict read-only CPU-only `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, zero GPU touch, zero model/CLI identity in prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** (`0` blocking scientific/protocol defects; `1` actionable pre-staging R4 parity nit when passing `--scripts s108_cpu_preflight.py` + `4` precision nits) — All `13/13` frozen SHA-256 digests unchanged pre & post (`0` weights, `0` `__pycache__`, `0` bare `assert`s, `0` `arccos`/`acos` calls, `0` `/home/` leaks), direct `s108_cpu_preflight.py` passes **`7/7 OK ×3 -I`**, all `4` live-replayed corpus splits are disjoint and match locked digests identically, `3/3` Zone-B `mlos` receipts are clean, and independent paired-seed recomputation confirms every `H8a`/`H8b`/`H8c` verdict.

---

## 1. Frozen `13/13` File SHA-256 Inventory, Hygiene & Pre-Flight Parity — `PASS` (With `--scripts` R4 Nit)

- **Integrity & Hygiene (`Pre == Post`):** `13` regular files, `0` byte drift pre vs post, `0` `__pycache__`/`*.pyc`, `0` weight files (`*.pt`, `*.pth`, `*.bin`, `*.safetensors`, `*.ckpt`), `0` AST bare `Assert` nodes, `0` `acos`/`arccos` calls across all `3` `.py` files, `0` `/home/` leaks in `*.py`, `*.md`, `*.json`.
- **PREREG & Canonical Digest Replay:**
  - `PREREG_S108_TOKENIZER_CROSS_POLLINATION_INKLING_LOOP.md` = `f0343be88c9f0702855b0631abcf68199bebae93b36e4690aa5ada7eab3628a8` (`== parent_preregistration_sha256` in all 3 `s108_locked_protocol.json` & `s108_gpu_full_results.json` files).
  - `PREREG_S107_S108_AMENDMENT1_COUNCIL_HARDENING.md` = `5a9ddf089adb378c339d6f0e85b40cab673e80e6161f0f6725aef52728483194` (`== amendment1_sha256`).
  - Each `result_sha256` recomputes identically from canonical JSON with `result_sha256` stripped; each `protocol_sha256` matches sibling `s108_locked_protocol.json`; all presets pin `seeds = [42, 137, 2026]`.
- **Direct 3-Mode CPU Pre-Flight (`s108_cpu_preflight.py`, venv Python, `CUDA_VISIBLE_DEVICES=""`):** `-I -B` (`3.277s`), `-I -O -B` (`4.566s`), `-I -B -W error` (`3.320s`) -> **`Ran 7 tests OK ×3`, `rc=0 ×3`**.
- **Actionable R4 Staging Finding (`audit-check --strict-ancestors --safety-scan --scripts s108_cpu_preflight.py`):** Static & safety checks pass cleanly (`files_scanned=13, bare_assert_count=0, leak_count=0, pycache_count=0, safety_findings_count=0, ancestor_permission_findings_count=0`), **but `--scripts s108_cpu_preflight.py` exits `1` (`r4_scripts_passed=0`)** because `test_07_end_to_end_cpu_smoke_harness` invokes `s108_train_eval.main(...)`, whose stdout prints `protocol_sha256` (hashing `created_utc` minute clock: `6d16ed47…`, `a2bb0e43…`, `8e59cd5a…`) and `result_sha256` (hashing `elapsed_s`), violating R4 byte-identical stdout parity.
- **Zone-B `mlos` Receipts (`3/3` Clean):** `mlos_zone_b_h8{a,b,c}_receipt.json` all record `clean_hardware_run=True`, `anomalies=[]`, `execution.exit_code=0`.

| File | SHA-256 (`Pre == Post`) |
|---|---|
| `REPORT_S108_GPU_EVAL.md` | `f3f078a8555b1dd00e2660c34df0851e94255f5bbd3c5014ff4708f95ff37f5c` |
| `gpu_results_h8a/s108_gpu_full_results.json` | `f49e72bb10dc94fa49b65005624fc279996a0907054116bea8d41fad64d617e5` |
| `gpu_results_h8a/s108_locked_protocol.json` | `a206684b02b5a5dcbd093e7972e1b4916f38b32532e05dc9282b3920c38fb373` |
| `gpu_results_h8b/s108_gpu_full_results.json` | `f37ef6186910dd865594a05e3abf010baf73b789cafbaa265e71ae6f3477601a` |
| `gpu_results_h8b/s108_locked_protocol.json` | `9640e7c67e94f6a3d7f7de94830b54c96d961b383becb5b51ffbf648735ea2ea` |
| `gpu_results_h8c/s108_gpu_full_results.json` | `b65bec15c6cfd8afc515b6d84d62943ae0bac09764f0f6c81968fdb2698a4ead` |
| `gpu_results_h8c/s108_locked_protocol.json` | `6c832bcf24a6f41c8d8c50b6de60cb31473f42b6b54f7ea0eedd46415d8e2d99` |
| `mlos_zone_b_h8a_receipt.json` | `9ec7963ca6bc82446a40975154f0639bf6a0fe5eea4560193af6cfba7ee48606` |
| `mlos_zone_b_h8b_receipt.json` | `b5920ca5e91d527bd694397837753581373bd780380c877ced69ba7378f28539` |
| `mlos_zone_b_h8c_receipt.json` | `5836c7c087c8dac4b96d5b4c381695dc8b56a817b63fc6b9eb3c7930f44019e8` |
| `s108_cpu_preflight.py` | `e9463160ba25899c808f1898d96614b1924d8d4fa1f3e1da505a529b355a69f6` |
| `s108_tokenizer_loop_ops.py` | `1405959fb75bd7aff4dbfb661494961e773d27f435f43a87778f258de95f65ad` |
| `s108_train_eval.py` | `c31d0c8f1c2e5dc21ae0f4a1e20f15a6bbe5f950734694f81291d286be2bbdd2` |

---

## 2. Amendment-1 Architecture, Corpus Replay & Independent Paired-Seed Recomputation — `PASS`

- **Amendment-1 Mechanism Checks:** `BlockStructuredProj` slice-normalizes Kronecker/root/pattern slices with $\gamma_k^2+\gamma_a^2+\gamma_b^2=1$ and `HybridKronSphereEmbedding.raw_blocks` unit-normalizes factors pre-Kronecker (`FlatSphereEmbedding` also implements `C_row=1`); `H8b` contains zero `arccos` calls, uses causal left-padded byte encoder, $s_t = (1-\langle u_t, u_{t-1}\rangle)/2$ H-Net baseline, 2nd-order parallel-transport curvature $0.5(1-\langle v_t, \mathcal{P}(v_{t-1})\rangle)$, and Portal-2 $J=[[7,15],[-10.5,-10]]$; `allocate_exact_loop_budget` enforces $\sum r = \operatorname{round}(\bar{r} B P)$ on `SafeHopfLoopCore` (`1e-4` floor) reading current patch + prior surprisal only; `Markov-MTP8`, `Parallel-MTP8`, and `LocalAR` are cleanly separated; Block-8 `E_8` wire packet (`HEADER_FMT="!4sBBH"` 8B + 4 index B + 32B SHA-256 = **`32 + 320 = 352` bits**) matches `112+128=240` normalized $E_8$ roots ($1/\sqrt{2}$).
- **Live 4-Domain Corpus Disjointness Replay (`load_multidomain_byte_splits`):** Verified zero eval-in-train substring overlap across all 4 domains (`262,144` B train / `87,381` B eval each; `arabic` `78` files -> `59/19`; `abios_calculus` `104` files -> `78/26`; overlap `0`) and exact SHA-256 reproduction matching all 3 locked protocols (`english` `c7767b12...`, `python` `eb47ed59...`, `arabic` `6d5afa88...`, `abios_calculus` `2773d7b0...`).
- **Independent Paired-Seed Recomputation (`n=3` `[42, 137, 2026]`):**
  - **`H8a` — `FALSIFIED`:** Embed `54,272` vs `1,572,864` = **`28.981x`** (`29.0x`); `hybrid_kron_sphere` vs `flat_bpe` loses **`+8.547%` (`+0.211632`, `SE=0.006954`, `z=+30.434`)** on `arabic+abios` and **`+5.281%` (`+0.140289`, `SE=0.004004`, `z=+35.040`)** on `english+python`, indistinguishable from `rank1_kron` (`+0.316% z=+0.653`) and `randpair` (`+0.222% z=+1.069`); `flat_bpe_sphere` matches `flat_bpe` (`+0.065% z=+0.880`).
  - **`H8b` — `FALSIFIED`:** `ctx_bytes=512`; `spherepatch_geodesic2` (`4.956906` BPB, `avg_plen=1.02022`) loses to `hnet_cosine` (**`+11.182% z=+6.171`**), `fixed_byte4` (**`+14.101% z=+9.809`**), `blt_entropy` (**`+17.398% z=+16.157`**), and `bpe_std` (**`+87.849% z=+40.591`**). Portal-2 diagnostic: `D=(1,10)` `growth_ratio=1.3318, num_peaks=10, mean_boundary_period=3.2222, nucleated=true`; `D=(5,5)` `growth_ratio=0.0, num_peaks=0, nucleated=false`.
  - **`H8c` Part 1 — `FALSIFIED`:** `exact_mean_r=2.0` (`sum=8192 = 2x4096`) on all seeds/modes (`rho` adaptive `0.8765..0.9601`, norm drift `1.19e-7`); `adaptive` (`3.632883`) vs `uniform` (`3.633812`) **`-0.0256% z=-0.185`**, vs `random` (`3.630925`) **`+0.0539% z=+0.536`**.
  - **`H8c` Part 2 — `CONFIRMED` vs `parallel_mtp8` / `PARTIAL` vs `local_ar`:** `markov_mtp8` (`3.700759` TF BPB) beats `parallel_mtp8` (`4.587873`) by **`-19.336%` (`-0.887114` BPB, `SE=0.014013`, `z=-63.306`)** and improves primary loop-exit BPB (`3.631617` vs `3.693005`, `-1.662% z=-9.197`); `local_ar` (`3.608771`) leads TF (`+2.549% z=+6.211`), while `markov_mtp8` cuts unrolled exposure-bias BPB by **`-12.366%` (`5.284007` vs `6.029609`, `z=-5.577`)**.
  - **`H8c` Part 3 — `PARTIAL`:** `n_eval=256 × 3` seeds: SHA-256 verified **`100%`** (`1, 1, 1`), frozen-judge field acc **`0.997396` (`99.74%`)**, exact 4-field acc **`0.989583` (`98.96%`)**, counterfactual edit acc **`0.998698` (`99.87%`)**, `32` payload + `320` framing = **`352 > 144` (`ABIOS/3`)** single-cell bits (`(320+128)/4 = 112 < 144` yields the `>= 4` states/cell amortization threshold).

---

## 3. Non-Blocking Nits (`0` Gate Defects)

1. **`audit-check --scripts s108_cpu_preflight.py` Exits `1` on R4 Stdout Parity (Pre-Staging Fix Required):** Tests pass `7/7 ×3 -I`, but `main` prints timestamps/elapsed-hashed `protocol_sha256` & `result_sha256` in `test_07` — making CI `--scripts` fail until silenced/stabilized before staging.
2. **Turing `D=(5,5)` Null Period Sentinel:** `D=(5,5)` logs `growth_ratio=0.0` & `num_peaks=0`, while `mean_boundary_period` holds the sentinel `32.0` (`seq_len` when `< 2` peaks exist).
3. **`c_t ~ 0.5` Narrative & Rounding Notes:** `c_t ~ 0.5` is mechanistic prose interpretation rather than a logged JSON scalar (`avg_plen=1.020` is logged); report `rho` band `0.88–0.97` rounds `0.8765` min; `grading.part2_verdict` stores `'CONFIRMED'` (for the parallel gate only) while report prose notes the `PARTIAL vs local_ar` split; `abios_calculus` holds `104` source files (`78+26`) vs `105` in report table.

---

## 4. Staging Delta Sign-Off (`AUDIT-208-STAGE-EXT` on `publish/aletheia-s108-tokenizer-looping-bridge @ dbfafb55caf0`) — **`VERIFIED`** (`0` Defects)

- **Provenance (`AUDIT-208-STAGE-EXT`):** Zhipu GLM 5.3 Flash (`zai-glm-5-3-flash`, Mistral Vibe CLI `vibe 3.1.4`, session `7ac27b83-f065-4129-b269-8de17acc619e`, raw journal stdout cross-checked), strict read-only CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`), zero GPU touch, zero-model-pollution clean-room prompt per `SOP-11`.
- **Git, Hygiene & `13/13` Source Bit-Parity (`PASS`):** `git status --short` empty pre & post (`0` `__pycache__` in repo and source track), `HEAD == dbfafb55caf09c1e1fa251c69c88b2dad1ab4257` (`parent == b60d61df1ea2`, `origin/main`), `DCO=1` (`Signed-off-by`), strictly `19` additive files (`A`, `+4,730/-0`) under `evidence/track-s108-tokenizer-looping-bridge/`. **`0` weight files, `0` `/home/` leaks, `0` `AUDIT-*` tags, `0` bare `assert`s.** All `13/13` source files compare `cmp -s` bit-identical (`REPORT_S108_GPU_EVAL.md`, `3` Zone-B receipts, `6` GPU JSONs, and `3` `gpu_harnesses/*.py`).
- **Closed `AUDIT-208` Nits & Source-Track R4 Fix (`PASS`):** Confirmed `6/6` closures in `REPORT_S108_GPU_EVAL.md` (`104` `abios_calculus` files `78+26`, `D=(5,5)` `mean_boundary_period=32.0` sentinel, exact `H8a` param/FLOP deltas & `H8c-P2` no-BPE note, `avg_plen=1.020` measured vs `c_t ~ 0.50` geometric prose explanation, `BLT` 1-step shifted-sequence lag) AND verified fixed source-track R4 parity via venv Python (`audit-check --strict-ancestors --safety-scan --scripts s108_cpu_preflight.py` -> **`RC=0, PASS, r4_scripts_passed=1/1`**).
- **Stock System `/usr/bin/python3` CI, R5 & Mergeability (`PASS`):** `.github/workflows/aletheia-ci.yml:154,165` `evidence/*/*_certificate.json` glob satisfies `[ "${#audits[@]}" -eq 1 ]`; `s108_tokenizer_loop_audit.py --check s108_tokenizer_loop_certificate.json` **`rc=0 ×3`** across `-I -B`, `-I -O -B`, `-I -B -W error`; `test_s108_tokenizer_loop_audit_r5.py` **`9/9 OK ×3` (`rc=0 ×3`, `0.018s`)**; **`tests/run_all.py -I -B` `RC=0` (`Ran 180 tests in 23.169s OK`, `13/13` mutants `100.0%`, `bare_asserts=0`)**; repo `audit-check evidence/track-s108-tokenizer-looping-bridge --strict-ancestors --safety-scan --scripts s108_tokenizer_loop_audit.py test_s108_tokenizer_loop_audit_r5.py` **`RC=0, PASS` (`files=19, py=5, json=10, r4_scripts_passed=2/2`)**; `twin-check` confirms `aletheia.cites_known_audits OK` (`unknown=0`; overall `OK=4/DRIFT=5` strictly pre-existing `cave` drift); `git merge-tree --write-tree HEAD origin/main` = **`RC=0`**.

