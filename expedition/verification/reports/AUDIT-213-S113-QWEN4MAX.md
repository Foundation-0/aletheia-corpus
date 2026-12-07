# AUDIT-213-S113-QWEN4MAX — Independent Cross-Family Adversarial Audit of `Track S113` (`PREREG-S113` + `AMENDMENT1`)

- **Report ID:** `AUDIT-213-S113-QWEN4MAX`
- **Date:** 2026-11-25
- **Target:** `track-s113-multisensor-silicon-physics/` (`8` deliverables + `notes/multisensor_silicon_2026_11_25/PREREG_S113*.md`; zero touch of `local_raw_av/`, `/dev/*`, or `s113_stimulus`)
- **External Collaborator Provenance:** Alibaba Qwen4-Max (`qwen4-max`, Qwen Code CLI `qwen 0.28.4`, session `71493398-4353-4fa5-b8e8-98bbcd525a0b`, resumed cleanly via `qwen -r`, strict read-only `--approval-mode yolo --exclude-tools edit write_file ...`, `--advisor off`, CPU-only `CUDA_VISIBLE_DEVICES=""`, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** (`0` falsified/blocking claims; minor audit-scope & report-nuance items noted below; dynamic `test_06` & hunter `2/2` coverage completed concurrently in companion `AUDIT-213-S113-EXT2.md`) — All `8/8` deliverable SHA-256 digests unchanged pre/post (`0` `__pycache__`), `0` bare `assert`s across all `4` `.py` files, `0` `/home/` leaks or frame payloads (`aletheia audit-check <file> --safety-scan` exited `0` on `8/8` files), `s113_analyze_and_certify.py --check ×3 -I` byte-identical (`sha 650d2bf3d4ac`), canonical `payload_sha256` & `certificate_sha256` independently recomputed exact, pure-`Fraction` H5 algebra (`R^2_{dark|CPU,Q}`, `incremental_exact_q == R^2_all - R^2_cpu` exact `Fraction` equality, Haynsworth/Krein `(13,0,0)=(10,0,0)+(3,0,0)`), `p_shift = 63/2001`, preregistered thresholds (`0` shifting), and all `193` `A1–A7` Half-1->Half-2 survivors (`p_holm * 800 ∈ Z`, `m ∈ {1,2,3}`, strict `< 0.005`) independently audited.

---

## 1. Frozen `8/8` Integrity, Import-Safety & Hygiene — `PASS`

| Deliverable | SHA-256 (Pre == Post) |
|---|---|
| `REPORT_S113_PHYSICS.md` | `63f0b300a5a4232a79a5f14c9f337629ff9a8807fbacc1d6051e3da58fa1fd82` |
| `REPORT_S113_BLIND_ANOMALIES.md` | `674ebbd50297b5e3d515745db2988dc70e1ef8f798c908efd2e9084ca0598e84` |
| `s113_analyze_and_certify.py` | `c79b7cb28bfeb0fe1a89ccf230d27a213c0914f9094f0990aa9a50ff897121f9` |
| `test_s113_r5.py` | `12442c25c866e6100bef09fea01cec804dac94dbd8c93e6061508b0a9fd57c94` |
| `s113_blind_anomaly_hunter.py` | `b99c92049d24a55857c483f45d3849314f230a5d5801b98bcc5a4b80acab6c72` |
| `test_s113_blind_anomaly_hunter.py` | `1adae8853ec1d9cadd500f13682937cdcd47458aec5ab42389338da7822ec8c5` |
| `s113_multisensor_certificate.json` | `831ab9604578479ae25abe83d1e00eff703b86d584a76c18f50f615b73197bc0` |
| `s113_blind_anomalies_receipt.json` | `cb0c95482c5b25aeca391928199f63c552bb89a1ad6431257daa137b9e114e9c` |

- `S5_POST_ALL_MATCH = True`, `0` `__pycache__`, `0` `.pyc`; AST `ast.Assert = 0` across all `4` `.py` files (`_ensure` / `raise AssertionError` survive `-O`); `0` `/home/` leaks across `8/8`; all relative `local_raw_av` / device mentions are privacy/prereg-mandated ingest/docstring references (`raw_av_staged_count=0`, zero frame bytes).
- **Import Side-Effects:** Both 100 KB modules execute only `if __name__ == "__main__":` at import (`:2562` / `:2212`); writer/CLI-subprocess calls are isolated from `--check` / lens functions.
- **`aletheia audit-check <file> --safety-scan` (`8/8` individual files):** `exit 0 ×8`, `unreadable_count = 0`.

---

## 2. Executable Scope (`--check` & R5 Subset Executed Read-Only)

- **`s113_analyze_and_certify.py --check s113_multisensor_certificate.json` (`-I -B`, `-I -O -B`, `-I -B -W error`):** **`exit 0 ×3`, byte-identical stdout** (`sha 650d2bf3d4ac`), `OK TRACK-S113`, `payload_sha256=0ea12245…`, `certificate_sha256=b18744a6…`.
- **`test_s113_r5.py` (`tests 01..05, 07` × `-I -B`, `-I -O -B`, `-I -B -W error`):** **`6/6 OK ×3`** *(withheld `test_06` dynamically because it exercises temp-dir writes under zero-create audit discipline; statically verified L200–205 secure `os.fdopen` writer + leak scanner + `S113Error` tamper check, and dynamically confirmed `7/7 OK ×3` in companion `AUDIT-213-S113-EXT2.md`)*.
- **`test_s113_blind_anomaly_hunter.py`:** First run interrupted on user cancellation and not retried in this session (`0` bare asserts, in-memory synthetic injection/null tests confirmed statically; dynamically passed **`2/2 OK ×3 -I`** in companion `AUDIT-213-S113-EXT2.md`).

---

## 3. Independent Crypto, Pure-$\mathbb{Q}$ Algebra, Prereg & Blind-Hunter Audit — `PASS`

- **Canonical Digests:** Independent `json.dumps(sort_keys=True, separators=(",",":"), allow_nan=False)` recomputation matches both `payload_sha256` (`0ea122458a73ef1a97b3b7471d252a9679e7fb885d14178ae4f2c30754fa0845`) and `certificate_sha256` (`b18744a69571acf501a25fd2340082804bf0d390d2012495d4a2b571fe39d3d5`), and `parent_prereg_sha256 == cebe48326461ef048c6e8ccfb51f76f661f33b44c32d7e0178777d2ad8221e67`.
- **Pure-$\mathbb{Q}$ H5 Kernel (`0` Floats in Exact Path):** `R^2_{dark|CPU,Q} = 11341092347173644541029269983561/11451792812642246596158410050832 ≈ 0.990333`, `R^2_{dark|sensors,Q} ≈ 0.475116`, `R^2_{dark|all,Q} ≈ 0.996255`, **`incremental_exact_q == R^2_all - R^2_cpu` exact `Fraction` equality (`True`, `0.005922`)**, inertia `(13,0,0) = (10,0,0) + (3,0,0)`, `haynsworth_inertia_additivity_exact = True`. Six `*_exact_q` rational fields have zero floats; floats are solely Monte-Carlo `p` / decimal display summaries (`63/2001 = 0.0314842579…`, `18/501 = 0.0359281…`).
- **Verdicts vs `PREREG-S113`:** Exact gate match (`0.005`, `0.01`, `0.98`, `4\sigma`, `60%`): `H1` `min_holm_p = 6/2001 = 0.0029985 < 0.005` (`CONFIRMED_H1_VRM_AIRBORNE_PIEZO`), `H2` residualized LOBO `0.48`, `p_perm = 0.0150 >= 0.01` (`FALSIFIED`), `H3` `0` `>=4\sigma` (`FALSIFIED`, RGB bound `0.000202 DN`), `H4/E1c` `0.9727 < 0.98` (`FALSIFIED`), `H5` `p_shift = 0.031484 >= 0.005` (`FALSIFIED`), `E1b`/`E2b` `FALSIFIED_NOISE_FLUCTUATION`, `E1a`/`E2a`/`E1d` confirmatory (`+0.329 DN^2/°C`).
- **Blind Amendment (`193` Survivors, `A1–A7`):** Counts (`17, 45, 2, 48+13+6=67, 18, 22, 22`) match report; `n_surrogates_confirm = 799` across all `193`, floor `1/800 = 0.00125`; **`half2_p_holm < 0.005` (`0` violations) with `p_holm * 800` integer on every row** (`m ∈ {1:23, 2:30, 3:140}`, strict `< 0.005` cleanly excludes borderline `m=4` -> `0.0050` cases). Disjoint `mid = len(x)//2` Half-1 screen -> locked Half-2 coordinate evaluation (`A7` excludes `j <= i` and same-sensor pairs); `0` A1 survivors at IMD `{692, 1326, 220, 414} Hz`, `0` inverted shot-noise records, `0` 1 Hz H5-residual survivors.

---

## 4. Non-Blocking Nits & Transparency Notes (`0` Defects)

1. **Dynamic Subset Scope (closed by companion `AUDIT-213-S113-EXT2.md`):** `test_06` was withheld (`6/6` ran) and hunter `2/2` was interrupted here (`7/7 ×3 -I` and `2/2 ×3 -I` both passed dynamically in `AUDIT-213-S113-EXT2.md`).
2. **`H3` IR Stratified vs Max Bound:** Cert `ir_max_4sigma_bound_ppm = 1267.01` (`0.142552 DN`, max across strata) while `REPORT_S113_PHYSICS.md` headlines stratified `<= 20.16 ppm` on IR (`1009 Hz`) — clarify stratified vs max wording; RGB `0.000202 DN` matches directly.
3. **`H4` Sub-Fit Field Naming:** Top-level `H4.ptc_r2 = 0.017642` (default-`γ`) vs prose Phase-D Anscombe `0.4866` and nested `E1c` `0.9727` (all fail `> 0.98`).
4. **Holm & `p_shift` Storage Nuances:** `p_shift` (`0.031484`) stored as rounded float rather than fraction `63/2001`; blind Holm families are per-locked-coordinate (`m <= 3`, amendment-compliant) rather than global `m = 193`; dense `13×13` Gram is stored as `sigma_pp`/`schur` block matrices.
