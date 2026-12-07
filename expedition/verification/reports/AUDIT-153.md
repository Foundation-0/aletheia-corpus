# Independent Clean-Room Audit Report: `AUDIT-153` (`Track S53` — Beyond-Language Raw Physical Sensor Tomography on Living Silicon, Phases 1A, 1B & 2)

- **Audit ID:** `AUDIT-153`
- **Target:** `track-s53-beyond-language-sensor-tomography/` (`11` frozen public files; `local_raw_av/` strictly excluded and untouched)
- **Auditor:** `spectral-prover` (zero shared code with target; isolated `0o700` snap `sp-audit153` verified and deleted [`SNAP_GONE=True`]; `0` source writes, `SRC_PYC=0`, `11/11` public source SHA-256 bit-identical untouched; `0` GitHub pushes)
- **Overall Verdict:** **`PARTIAL/FRAGILE`**
  - **Core Pure-$\mathbb{Z}/\mathbb{Q}$ Mathematics, Live Silicon Captures (`3` Phases), Privacy Isolation, Parity, Mutation, `BoolOp` & `audit-check`:** **`100.0%` VERIFIED** (zero-shared-code re-derivation matched every algebraic invariant, Schur dark-mode ablation `89.67% -> 65.69% -> 58.74%`, Bareiss inertia `[13,1,0]`/`[16,1,0]`/`[17,3,0]`, blind `5/5` RAPL cluster `clP2=1`, blind `5/5` electrical-source vs. `5/5` thermal-sink $\Phi_i$, exact SI-2019 Landauer brackets `1.639e24` / `1.202e24` bits, Phase 2 acoustic-power/fan lag correlations `r=+0.7789` / `r=+0.9456` & `tau=12` arrows, split-half concordance `3/10 -> 4/10 -> 7/10`, honest Law-5 null obstruction, and all `10/10` report manifest rows with **zero changes needed to any snapshot, certificate, capture script, or report**!).
  - **Live-Reproduced Verifier Hardening Defects (`4` Findings `S53-VER-01..04` in `sensor_tomography_audit.py` ONLY):** `2` HIGH + `1` MED + `1` LOW verifier gaps allowing forged headline `physical_partition_schur["mean_unexplained_variance_eta_q"]` / dropped optional sections / arbitrary physical partitions / `bool`-in-`int` / hardlinked certificates to pass (`rc=0, valid=True`), plus v2.1 in-memory `zone_b_fuzzer` `13/19 FAIL` (`bypasses=2, crashes=4`) — all closable via a crisp ~45-line R2 polish in `sensor_tomography_audit.py` + `test_sensor_tomography_r5.py` with **zero change to any frozen snapshot or certificate**!

---

## 1. Frozen 11-File Public Manifest & Source Integrity (`11/11` Bit-Identical Untouched)

| File | Lines | Bytes | Mode | SHA-256 | Report Manifest Match |
|---|---:|---:|---:|---|---|
| `BEYOND_LANGUAGE_SENSOR_REPORT.md` | `170` | `21,935` | `0o644` | `5ba81a6277aad5c1df9aaa7b18a73f4b613ddf18394edad286c3ccad90597515` | self |
| `sensor_tomography_probe.py` | `1,571` | `65,224` | `0o644` | `a30f6bea7a3b27c1bf98aa1d1a4bdb21f734e869b1eb8fc506aff9300b590002` | EXACT |
| `phase2_controlled_capture.py` | `534` | `21,068` | `0o644` | `b379124b7771611aedfad9f6a87258c3fcae44ab1102c0864a760e2645b0c319` | EXACT |
| `sensor_tomography_audit.py` | `997` | `44,217` | `0o644` | `f31b2db68e508e53c1e0e0112ecce6bf73366770991bdd029e59e2a40658ff34` | EXACT |
| `test_sensor_tomography_r5.py` | `706` | `42,078` | `0o644` | `30b005d19e4b44314dda9134fef896d577cbf6016f23e442b8c10a594e52b349` | EXACT |
| `pre_rapl_baseline_snapshot.json` | `1` | `56,524` | `0o600` | `510a9a76a876e7b359203514cc09190147ef21a30a774b5176cdc8a1e0cd9b71` | EXACT |
| `pre_rapl_baseline_certificate.json` | `1` | `18,065` | `0o600` | `ac191f235fec87357ee7a73987483ab5d1019721245cae1c1c6b2a7a1d44a8d4` | EXACT |
| `raw_sensor_snapshot.json` | `1` | `65,599` | `0o600` | `35704929e5579ea89f6a0289ac3fa044e4dcd07a7c82e022284359704ae62bf5` | EXACT |
| `sensor_tomography_certificate.json` | `1` | `21,873` | `0o600` | `b127d37b3f94a64bd8afbcb39f386d42e9f2ffcc6e542d86a8203909afdbdac7` | EXACT |
| `phase2_controlled_snapshot.json` | `1` | `97,968` | `0o600` | `130a7ab018ed5e3291903bf7c2f7027172caa880cf44f77c6f876ce5122422dc` | EXACT |
| `phase2_controlled_certificate.json` | `1` | `28,213` | `0o600` | `6379283a41723d96637c83a7217e099da477baddc9715ef68dcbb55913c47338` | EXACT |

- **Privacy & Raw Audio Boundary:** Confirmed `local_raw_av/` was strictly excluded from the audit snap and never read; `phase2_controlled_snapshot.json` stores only coarse 250 ms band-energy integers and bare `local_wav_filename` (`phase2_60s_48khz_mono_20261124T130710Z.wav`) provenance with zero PCM samples and zero local-path leaks.

---

## 2. What Passed `100.0%` (Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Math, Live Captures, Parity, Mutation & Static Gates)

1. **Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Re-Derivation Across All `3` Live Captures (`0` Mismatches):**
   - Independently recomputed canonical SHA-256 bindings (`raw_snapshot_sha256`, `x_anonymous_sha256`, `payload_sha256`), exact zero-variance dropout (`26`, `36`, `48` dynamic channels), exact centered covariances, exact ridge-regularized inverses ($\lambda = 1/20$), exact Bunch–Kaufman / Sylvester congruence inertia, exact Schur complements $S_{A|B}$, exact SI-2019 Landauer brackets, and exact Phase 2 lagged correlations directly from raw integer `X_anonymous`:
     - **Phase 1A Pre-RAPL:** `T=190, D=48, dyn=26, |A|=14 |B|=12` (`pa_mods=['chassis_acpi_thermal', 'cpu_die_thermal', 'nvme_thermal']`), inertia **`[13, 1, 0]`**, **`eta = 0.896680` (`89.67%`)**, `rawR2 = 0.072903 -> resRho2 = 0.070557`, `meanR2 = 0.028367`, `Q_P2 = 0.5571`, `ARI_P2 = 6413/20388 (0.3145)`, `circ p(R^2) = 1/201`, `IAAFT z^2 = 1090.91`, `circ p(A^2) = 190/201` (null), split-half `3/10`.
     - **Phase 1B Post-RAPL:** `T=190, D=53, dyn=36, |A|=17 |B|=19`, inertia **`[16, 1, 0]`**, **`eta = 0.656927` (`65.69%`, `-23.98` pp)**, `rawR2 = 0.116229 -> resRho2 = 0.060024 (-48.4%)`, `meanR2 = 0.089624`, `Q_P2 = 0.7071`, `ARI_P2 = 1108/2823 (0.3925)`, blind `clP2=1` isolates **`5/5` RAPL domains (`100%` P/R)**, blind $\Phi_i(\tau=2)$ cleanly separates **`5/5` electrical clock/RAPL sources** (`+0.008230..+0.003106`) from **`5/5` silicon/NVMe heat sinks** (`-0.006506..-0.003899`), exact SI-2019 Landauer (`5,739,791,702 uJ` @ `365.913 K`) **`[1639114762572878216469658, 1639114762575242959209074]`** bits, `circ p(R^2) = 1/201`, `IAAFT z^2 = 1642.44`, `circ p(A^2) = 191/201` (null), split-half `4/10`.
     - **Phase 2 Controlled 4-Regime:** `T=240, D=60, dyn=48, |A|=20 |B|=28`, inertia **`[17, 3, 0]`**, **`eta = 0.587383` (`58.74%`, `-30.93` pp)**, `rawR2 = 0.088872 -> resRho2 = 0.040938 (-53.9%)`, `meanR2 = 0.099362`, `Q_P2 = 0.6452`, `ARI_P2 = 21889/59489 (0.3680)`, exact SI-2019 Landauer (`4,199,960,562 uJ` @ `365.017 K`) **`[1202330249891633791804104, 1202330249893368387693137]`** bits, `r(6–20 kHz, psys, lag=0.00 s) = +0.7789`, `r(cpu_fan, 2–6 kHz, lag=-0.50 s) = +0.9456`, `r(cpu_fan, 500–2000 Hz, lag=-0.25 s) = +0.7928`, 4-regime means `6–20 kHz` `4.95M -> 37.01M -> 37.79M -> 59.31M` (`11.98x`), `2–6 kHz` `3.68x`, `20–100 Hz` `1.07x` (flat distant fan), `cpu_fan` `3331.7 -> 3315.0 -> 3333.3 -> 3915.0 RPM` (`1.18x`), `tau=12` arrows `0.2254`/`0.2136`/`0.2132` (`8.15x` growth `tau=1..12`), `circ p(R^2) = 1/201`, `IAAFT z^2 = 892.59`, `circ p(A^2) = 1` (null, `0.006182 < 0.008456`), split-half **`7/10`**.
2. **4-Mode Isolation Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`):**
   - `--self-test` (`45b643d7...`), `--check pre_rapl_baseline_certificate.json` (`00841415...`), `--check sensor_tomography_certificate.json` (`2daaae02...`), `--check phase2_controlled_certificate.json` (`20c9cefe...`) bit-identical ×4; `test_sensor_tomography_r5.py` **`7/7 OK` ×4**.
3. **Live Mutation, Whole-File AST `BoolOp`, v2.1 CLI Fuzzer & Static Hygiene:**
   - Live `aletheia mutate sensor_tomography_audit.py --guards require_ok --max-mutants 0 --work-root . --add-cwd`: **`177/177` (`100.0%`, `survived=0`, `truncated=False`, `PASS`)**.
   - Whole-file AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`): **`42/42` (`100.0%`, `timeouts_killed=3`, `survived=0`)**.
   - Upgraded v2.1 CLI `zone_b_fuzzer`: **`25/25 PASS` (`bypasses=0, crashes=0`)**.
   - `aletheia audit-check . --strict-ancestors --safety-scan --scripts sensor_tomography_audit.py test_sensor_tomography_r5.py`: **`PASS`** (`11` files, `2/2` R4, `0` findings, `0` leaks, `0` bare `assert`s, `0` AST floats/`float()` in `audit.py` & `test_r5.py`, `0` CRLF, `PYC=0`).

---

## 3. `4` Live-Reproduced Verifier Findings Requiring ~45-Line R2 Polish (`S53-VER-01..04`, Zero Snapshot/Cert Changes)

1. **`S53-VER-01` [HIGH — Headline Physical Schur `eta` / `raw_r2` Unverified, Optional-Section Drop, & Unbound Physical Partition Indices (`sensor_tomography_audit.py:702-718, 743-789`)]:**
   - **Live CLI & In-Memory Exploit (`rc=0, valid=True`):** Forging `physical_partition_schur["mean_unexplained_variance_eta_q"] = "0"` (the paper's headline `89.67% -> 65.69% -> 58.74%` dark-mode metric!) or `mean_raw_offdiag_r2_q = "1"` and re-signing `payload_sha256` is **ACCEPTED (`rc=0, valid=True`)** by both `verify_certificate_dict` and live CLI `--raw raw_sensor_snapshot.json --check forged.json`, because `L707-717` omit checking `mean_unexplained_variance_eta_q` and `mean_raw_offdiag_r2_q`.
   - **Live Optional-Section Drop Bypass (`valid=True`):** Setting `physical_partition_schur = None` or `landauer_thermodynamic_bridge = None` on RAPL-bearing Phase 1B and re-signing is **ACCEPTED (`valid=True`)** because `L702` / `L744` only branch on `is not None` without checking whether thermal/RAPL channels exist in `held_out_ground_truth_channels`.
   - **Live Arbitrary Physical Partition Bypass (`valid=True`):** Replacing `physical_thermal_a_indices = [0, 1]` and `physical_driver_b_indices = [2, 3]` with recomputed inertia/`rho2`/`PR` and forged `eta = "1/1000000"` is **ACCEPTED (`valid=True`)** because `pa`/`pb` are never independently re-derived from `held_out_ground_truth_channels` thermal vs. driver modules (and `ba`/`bb` are not validated against `comm_p2` / bounds).
   - *Fix:* Independently re-derive expected thermal/driver partitions (`pa`, `pb`) and RAPL presence from `held_out_ground_truth_channels` + `active`, require `physical_partition_schur` & `landauer_thermodynamic_bridge` whenever those channels exist, verify `pa`/`pb` equality, and check `mean_unexplained_variance_eta_q == q12_floor(sch_p["eta_mean"])` and `mean_raw_offdiag_r2_q == q12_floor(sch_p["raw_r2_mean"])` (plus `mean_raw_offdiag_r2_q` on `blind_partition_schur`).

2. **`S53-VER-02` [HIGH — v2.1 In-Memory `zone_b_fuzzer` `13/19 FAIL` (`2` Bypasses, `4` Crashes), `bool`-in-`int` Bypass, Malformed Container Crashes, & Missing `allow_nan=False` (`sensor_tomography_audit.py:298-300, 572-860`)]:**
   - **Live v2.1 `zone_b_fuzzer.fuzz_python_validator` on `verify_certificate_dict`:** **`FAIL` (`13/19`, `bypasses=2, crashes=4`)**:
     - `ZB12_hostile_mapping_and_subclasses` (`lying_mapping_root`, `evil_dict_root`): **2 BYPASSES** (`verify_certificate_dict` omits `type(...) is dict` and iterative exact-type JSON tree validation on `raw_obj` / `cert_obj`).
     - `ZB03_huge_int_5000_digits` (`ValueError`), `ZB09_non_dict_root` (`list_root`, `none_root` -> `AttributeError`), `ZB11_lying_sequence_container` (`TypeError`): **4 RAW CRASHES**.
   - **Live `bool`-in-`int` Bypass (`valid=True`):** Re-signing with `schur_inertia = [16, True, False]`, `s38_qfree_reversible_bits = False`, and `blind_r2_labels` using `False`/`True` for `0`/`1` is **ACCEPTED (`valid=True`)** because equality comparisons (`==`) do not reject `bool` subclasses of `int`.
   - **Additional Malformed-Container Raw Crashes:** `non_dict_raw_list` (`AttributeError`), `phys_schur_is_list` (`AttributeError`), `blind_schur_empty_a` (`ZeroDivisionError`), `blind_schur_str_idx` (`TypeError`), `lag_rec_is_list` (`AttributeError`), and `gt_ch_item_is_int` (`TypeError`).
   - **`allow_nan=False` Omitted (`L299`):** `canonical_json_bytes({"x": float("nan")})` emits invalid JSON `b'{"x":NaN}\n'`.
   - *Fix:* Add an iterative `_validate_json_tree_iter` (enforcing exact `dict`/`list`/`int`/`bool`/`str`/`None` with no subclasses, `depth <= 64`, `abs(int).bit_length() <= MAX_INT_BITS`, rejecting `float` & surrogates) at entry to `verify_certificate_dict` for both `raw_obj` and `cert_obj`; add `allow_nan=False` to `canonical_json_bytes`; validate container types/bounds (`pa`/`pb`/`ba`/`bb` exact in-range ints, `len >= 2`, `type(cert_sp) is dict`, `type(lag_rec) is dict`, `type(ch) is dict`) and exact `type(v) is int` on integer leaves (`inertia`, `labels`, `active`, `zvar`, `dynamic_channel_count`, Landauer integers).

3. **`S53-VER-03` [MED — Hardlinked Certificate Accepted on CLI `--check` & Missing `st_size` Fast-Reject (`sensor_tomography_audit.py:214-225`)]:**
   - **Live CLI Reproducer:** Running `sensor_tomography_audit.py --raw raw.json --check c2_hardlink.json` where `c2_hardlink.json` is an `os.link` hardlink (`st_nlink == 2`) returns **`rc=0` (`valid=True`)** because `read_regular_bytes_safe` checks `stat.S_ISREG(st.st_mode)` without checking `st.st_nlink == 1` (and does not fast-reject `st.st_size > max_bytes` before calling `os.read`).
   - *Fix:* Add `require_ok(st.st_nlink == 1, "HARDLINK_FORBIDDEN", ...)` and `require_ok(st.st_size <= max_bytes, "FILE_TOO_LARGE", ...)` immediately after `os.fstat(fd)` at `L215`.

4. **`S53-VER-04` [LOW — Unchecked Auxiliary Certificate Fields (`blind_cluster_gauge_ari_q`, `split_half_replication_exact`, Non-Primary Lags & Loose IAAFT Bounds) (`sensor_tomography_audit.py:669-675, 720-740, 851-860`)]:**
   - Re-signing with `stage_a_gauge_invariance["blind_cluster_gauge_ari_q"] = "0"` and forged `iaaft_null_sampled["p_mean_r2_q"] = "1/1000000"`, `z_squared_mean_r2_q = "999999999"` is accepted (`valid=True`). Recommend verifying `blind_cluster_gauge_ari_q == 1`, `schur_gauge_exact_match is True`, and exact replay of `split_half_replication_exact` and all lags in `by_lag` (including `tau=12` in Phase 2) during R2 polish.
