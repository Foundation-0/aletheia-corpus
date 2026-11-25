# AUDIT-213-S113-EXT2 — Independent Cross-Family Adversarial Audit of `Track S113` (`PREREG-S113` + `AMENDMENT1`)

- **Report ID:** `AUDIT-213-S113-EXT2`
- **Date:** 2026-11-25
- **Target:** `track-s113-multisensor-silicon-physics/` (`8` deliverables + `notes/multisensor_silicon_2026_11_25/PREREG_S113*.md`; zero touch of `local_raw_av/`, `/dev/*`, or `s113_stimulus`)
- **External Collaborator Provenance:** xAI Grok 4.7 Build Fast (`grok-4.7-build-fast`, `--reasoning-effort low`, Grok CLI `1.0.92`, session `01a21354-1dc4-7b43-96ef-26c1b922bb17`, strict read-only `--disallowed-tools search_replace`, resumed via `--disallowed-tools read_file,grep,list_dir,search_replace`, CPU-only `CUDA_VISIBLE_DEVICES=""`, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** (`0` blocking defects; `5` minor precision/transparency nits noted below) — All `8/8` deliverable SHA-256 digests unchanged pre/post (`0` `__pycache__`), `0` bare `assert`s across all `4` Python files, `aletheia audit-check --safety-scan PASS` on all `8/8` files (`path_findings=0, symlink=0, non_regular=0, unreadable=0`), `0` `/home/` leaks or frame payloads, **`test_s113_r5.py` `7/7 OK ×3 -I`**, **`test_s113_blind_anomaly_hunter.py` `2/2 OK ×3 -I`**, `s113_analyze_and_certify.py --check ×3 -I` `exit 0`, exact pure-`Fraction` `S113-H5` Krein `(13,0,0)=(10,0,0)+(3,0,0)`, Haynsworth=true, `R^2_{dark|CPU,Q}=0.990333`, `R^2_{dark|all,Q}=0.996255`, `p_shift=0.031484 >= 0.005`, literal preregistered verdicts confirmed against `PREREG_S113*.md` thresholds without goalpost shifting, and Half-1 -> Half-2 (`N=799`) + step-down Holm-Bonferroni logic (`193` survivors across `A1–A7`, `p_Holm < 0.005`) independently checked.

---

## 1. Frozen `8/8` File Digests (`Pre == Post`) & Hygiene — `PASS`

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

- Receipt metadata matches: payload `0ea122458a73ef1a97b3b7471d252a9679e7fb885d14178ae4f2c30754fa0845`, body `b18744a69571acf501a25fd2340082804bf0d390d2012495d4a2b571fe39d3d5`, parent prereg `cebe48326461ef048c6e8ccfb51f76f661f33b44c32d7e0178777d2ad8221e67`.
- `0` `__pycache__`, `0` bare `assert`s across all `4` `.py` files, `0` `/home/` strings, `0` `.yuyv`/`.s32le`/`.grey` frame payloads in JSON; `aletheia audit-check <file> --safety-scan` exited `0` on each of the `8/8` files (`path=0, symlink=0, non_regular=0, unreadable=0`).

---

## 2. Isolated 3-Mode Execution — `PASS`

Using `.venvs/aletheia-gpu` Python (`CUDA_VISIBLE_DEVICES=""`) across `-I -B`, `-I -O -B`, and `-I -B -W error`:
- **`test_s113_r5.py`:** **`7/7 OK ×3`** (`rc=0`).
- **`test_s113_blind_anomaly_hunter.py`:** **`2/2 OK ×3`** (`rc=0`).
- **`s113_analyze_and_certify.py --check s113_multisensor_certificate.json`:** **`exit 0 ×3`** (`H1 CONFIRMED_H1_VRM_AIRBORNE_PIEZO`, `H2–H5 FALSIFIED`, `H3_E1b FALSIFIED_NOISE_FLUCTUATION`, `H4_E1c FALSIFIED`).

---

## 3. Independent Pure-$\mathbb{Q}$, Preregistration & Blind-Hunter Audit — `PASS`

- **Exact `S113-H5` Kernel:** `q_mul`, `q_solve`, `q_pinv_sym`, `q_schur_pushforward`, `q_krein_inertia` use zero `float`/`numpy` calls (`analyze_h5_exact_schur_q` converts z-scores prior to exact quantization). Re-diagonalizing the stored Schur complement gives exact inertia `(3, 0, 0)`; full `(13,0,0)` = observed `(10,0,0)` + Schur `(3,0,0)` with `haynsworth=True`; `R^2_{dark|CPU,Q} = 11341092347173644541029269983561/11451792812642246596158410050832 = 0.990333`, `R^2_{dark|sensors,Q} = 0.475116`, `R^2_{dark|all,Q} = 0.996255` (`ΔR^2 = 0.005922` exact); circular-shift `p = 0.031484` (`n=2000`, `p_500 = 0.035928`), `>= 0.005` (`569` windows). *(10×10 observed Gram is verified via `--check` payload hash rather than printed raw.)*
- **Preregistration Verdicts (`0` Goalpost Shifting):** Locked thresholds (`0.005`, `0.01`, `60%`, `4.0\sigma`, `R^2 > 0.98`) match code & `PREREG_S113`:
  - `H1`: `min_holm_p = 0.0029985 < 0.005`, `passes_null_gate=True`, `max |Δτ| = 250.4171 µs` sits in airborne `100–500 µs` (falsifying EMI `< 2 µs` & chassis piezo `[5, 80] µs`), PRBS `p = 0.9545`.
  - `H2`: Residualized LOBO `0.48 < 0.60` (unresidualized `0.64`), partial-F `p = 0.014993 >= 0.01` -> `FALSIFIED`.
  - `H3`: `0` certified carriers meet `4\sigma` & Holm `< 0.005` -> `FALSIFIED` (`E1b`: `FALSIFIED_NOISE_FLUCTUATION`; `E2b`: `FALSIFIED`).
  - `H4 / E1c`: `ptc_r2 = 0.972693 <= 0.98` (`K = 0.002585`) -> `FALSIFIED`.
  - `H5`: `p_shift = 0.031484 >= 0.005` -> `FALSIFIED`.
  - `E1d` slopes match (`+0.329027 DN^2/°C` IR LED-off, `-0.000342` RGB).
- **Blind Amendment (`A1–A7`, `193` Survivors):** Counts `A1=17, A2=45, A3=2, A4=48+13+6=67, A5=18, A6=22, A7=22`; all `replicated_anomaly=True`, `n_surrogates_confirm=799` (exceeding `N>=200`), `half2_p_holm < 0.005` (floor `1/800=0.00125` on `192/193`, `0.0025` on 1). Half-1 locks coordinates before Half-2 IAAFT/shift/rank-1 surrogates; `holm_bonferroni` verified step-down accurate (probe `[0.01,0.001,0.02,0.001] -> [0.02,0.004,0.02,0.004]`); `0` surviving rows for `A4_INVERTED_SHOT_NOISE_VARIANCE` or `692/1326 Hz` IMD.

---

## 4. Non-Blocking Nits (`0` Defects)

1. `REPORT_S113_PHYSICS.md` prints Phase D Anscombe `R^2 = 0.4866, K = -0.00131` while the certificate's `H4` linear fit holds `ptc_r2 = 0.017642, K = -0.000144` (both fail `R^2 > 0.98`).
2. `H1` token `CONFIRMED_H1_VRM_AIRBORNE_PIEZO` contains `"PIEZO"` whereas `250.42 µs` lies outside the preregistered `[5, 80] µs` chassis-piezo band (airborne `100–500 µs`).
3. `E2b` stores `FALSIFIED` in JSON while prose groups it with `E1b`'s `FALSIFIED_NOISE_FLUCTUATION`.
4. `s113_blind_anomalies_receipt.json` retains survivors (`193`) only, and omitted candidates (`IMD p_Holm >= 0.918`, `"1 Hz H5 residual"`) are not emitted as failed rows in the receipt JSON.
5. Device-node names (`/dev/video*`) appear in the physics report and local raw-container filenames are referenced in `s113_blind_anomaly_hunter.py` source (`0` `/home/` strings and `0` frame bytes in the 8 deliverables).

---

## 5. Staging Delta Sign-Off (`AUDIT-213-STAGE-EXT` on `publish/aletheia-s113-multisensor-silicon-physics @ bbb604aa52a6`) — **`VERIFIED`** (`0` Defects)

- **Provenance (`AUDIT-213-STAGE-EXT`):** Zhipu GLM 5.3 Flash (`zai-glm-5-3-flash`, Mistral Vibe CLI `vibe 3.1.4`, session `85e0f9ae-7f2e-af6f-a893-101212446af0`, strict read-only `--enabled-tools bash --enabled-tools read_file`, CPU-only `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`, zero-model-pollution clean-room prompt per `SOP-11`; journal raw bash stdout cross-checked directly before persistence to strip final-summary token stutters).
- **Git & Privacy Hygiene (`PASS`):** `git status --short` empty pre & post (`0` `__pycache__`), `HEAD == bbb604aa52a695d2797fb2c66c4e4d7a21233bb7` (`parent == 214cff654890`), `DCO=1`, strictly `13` additive files (`A`, `+11,624/-0`) under `evidence/track-s113-multisensor-silicon-physics/`. Verified **`0` raw A/V files**, **`0` ELF binaries** (`file(1)` confirms UTF-8 text / Python scripts / JSON only), **`0` weights**, **`0` `/home/` leaks**, **`0` `AUDIT-*` tokens**, **`0` bare `assert`s**, and `git merge-tree --write-tree HEAD origin/main` = **`rc=0`**. (`/dev/*`, GPU, and `local_raw_av/` untouched; session-created temporary `/tmp` artifacts removed cleanly.)
- **Bit-Parity & All 5 Clarity Nits (`PASS`):** `s113_multisensor_certificate.json` (`831ab960...`) and `s113_blind_anomalies_receipt.json` (`cb0c9548...`) plus `REPORT_S113_BLIND_ANOMALIES.md` and all `4` `dsp_harnesses/*.py` files match source-track copies `cmp` bit-identically; `REPORT_S113_PHYSICS.md` (`e8ddb938...`, `68` L) cleanly closes all `5` clarity nits (`H1` line `16`/`34` piezo transducer + `343 m/s` airborne wave; `H3` line `18`/`43` `1,267.01 ppm` max + `<= 20.16 ppm` `1009 Hz` IR; `H4` line `19`/`44` `0.017642` / `0.4866` / `0.972693`; `H5` line `20` `p_shift = 63/2001 = 0.031484 >= 0.005`; separate `E1b` line `22` `FALSIFIED_NOISE_FLUCTUATION` & `E2b` line `23` `FALSIFIED`).
- **System Pure-Stdlib CI, Suites & Gates (`PASS` on `/usr/bin/python3` `3.14.8`):**
  - `.github/workflows/aletheia-ci.yml` `evidence-tracks` discovery contract across all `36` `evidence/*/*_certificate.json` certs: **`36/36` resolve `audits=1`**.
  - `s113_multisensor_audit.py --check s113_multisensor_certificate.json`: **`rc=0 ×3`** across `-I -B`, `-I -O -B`, `-I -B -W error`.
  - `test_s113_multisensor_audit_r5.py`: **`OK ×3, rc=0 ×3`** across `-I -B`, `-I -O -B`, `-I -B -W error`.
  - `/usr/bin/python3 -I -B tests/run_all.py`: **`Ran 173 tests in 19.161s, rc=0`** (`"ok": true, "aletheia_pkg_passed": true, "tests_passed": true`).
  - `aletheia twin-check`: `unknown=0` (with pre-existing `cave` baseline drift notes outside PR scope); `aletheia audit-check evidence/track-s113-multisensor-silicon-physics --strict-ancestors --safety-scan --scripts s113_multisensor_audit.py test_s113_multisensor_audit_r5.py`: **`rc=0`** (`stale=0, unknown=0, path=0, symlink=0`).

