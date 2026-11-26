# Evidence Track S115 — `Project SiliSense`: Silicon Physics Metrology, Delay-Bandwidth-Locked Governor, & Anti-Goodhart `EDP` Autotuner (`PREREG-S115`)

- **Standalone Zero-Dependency Library (`SOP-14`):** [`https://github.com/Moissanite-Labs/silisense`](https://github.com/Moissanite-Labs/silisense) (`main @ b549354396a8c58717b3958035ef0e6930142a15`, `100%` Python stdlib, `dependencies = []`, `5/5` GitHub CI checks green)
- **Open Breakthrough & Convergence Tracker (`SOP-15`):** [`https://github.com/Moissanite-Labs/silisense/issues/1`](https://github.com/Moissanite-Labs/silisense/issues/1)
- **Immutable Preregistration Lock:** [`PREREG_S115_SILICON_PHYSICS_FEEDBACK_OPTIMIZER.md`](PREREG_S115_SILICON_PHYSICS_FEEDBACK_OPTIMIZER.md) (`SHA-256: 4787a4f407bb09b440c19190a24e89fead862ba9cec96edd68e5d222e0f0dc75`)
- **Live Evaluation Report:** [`REPORT_S115_SILISENSE_GPU_EVAL.md`](REPORT_S115_SILISENSE_GPU_EVAL.md) (`SHA-256: 9809dd78397be07114b25795f711250601d051f28458bcf92a7b3cc4bc4cd816`)
- **Canonical Pure-Stdlib Audit & Certificate:** [`s115_silisense_audit.py`](s115_silisense_audit.py) (`128/128 = 100.0%` mutation-killed by [`test_s115_silisense_audit_r5.py`](test_s115_silisense_audit_r5.py)) + [`s115_silisense_certificate.json`](s115_silisense_certificate.json) (`cert_sha256: 19afe9bdd041215574eb1f44f981f5a4d7ae7fc9f5a150969d1f30815c0241d6`)
- **Ring-0 `mlos` Zone-B Provenance:** [`mlos_zone_b_s115_mode1.json`](mlos_zone_b_s115_mode1.json) (`receipt_sha256: 654b67bdfce8b8f7dbc77e4576d67759d843ad2332d126945f3aebe6d54088fa`, `clean_hardware_run: true`, `anomalies: []`, `WEIGHTS=0`, `AV=0`, `ELF=0`)

## Honest Literal-Gate Scorecard (`N1`, `n2_claims = 0`, Mode 1 `telemetry-only`, `0` Sensor Opens)

| Hypothesis | Scope (`3` Seeds `{42, 137, 2026}`) | Locked Verdict | Machine-Verified Silicon Outcome |
| :--- | :--- | :---: | :--- |
| **`H15a`** (`EXP-Q21a`) | `18` paired `AB` blocks (`9` unpaced `CS-08` + `9` equal-watt): `Eager H7b` vs `HoloSphere-V2-sm86` (`27/27` `0 B` spills) | **`FALSIFIED`** | `HoloSphere-V2-sm86` achieved **`6.30×` speedup** (`10.20s -> 1.62s`), **`5.97×` lower `mJ/tok`** (`11.16` vs `66.59 mJ/tok`), **`-45.7%`** `OP1_SEAM1` leverage shock, and **`-26.0%`** `OP2_SEAM3` HVG $\beta_1/N$. Criterion 1 passed (`A7` uncore copula MI `z_iaaft = +5.50σ, p_Holm = 0.00375 < 0.005`, linear residual corr `0.0 <= 1e-9`); Criteria 2 & 3 failed (`A7` `-14.66%` vs `-20%` gate; `|A3|` inflated by `OBS-S115-01` `~10 Hz` NVML zero-order-hold stepping). |
| **`H15b`** (`EXP-Q21b`) | `4` closed-loop governor arms × `3` seeds (`NoGovernor`, `Reactive-1Hz-SMI`, duty-matched `Shuffled-Trigger-Control`, `SiliSense-Precursor-Gov`) | **`FALSIFIED`** | `SiliSense-Precursor-Gov` (`f*tau = 0.10 < 1/6`, `floor_to_exact_f32` `g_min = 0.72`) reduced `SwPowerCap` stall fraction vs `NoGovernor` by **`-9.30%` (`z = -7.922, p_t(df=2) = 0.01556`)** (`-5.63%` vs `Shuffled-Trigger-Control`) and step `mJ/tok` CV by **`-11.41%` (`z = -2.098`)** at `-4.09%` `tok/s`, short of the `-25%` / `-20%` / `-2%` Mode-2-calibrated gates. |
| **`H15c`** (`EXP-Q21c`) | `6` `CS-08` `8,192`-tok/step kernel configs × `3` tuners × `3` seeds + 5-gate exact-`Fraction` anti-Goodhart ratchet | **`FALSIFIED`** | Bare-metal `cfg_sm86_mb16_ga1_ckpt0` won both throughput (`57,913 tok/s`) and sustained `EDP` (`0.1885–0.1941 mJ·ms/tok²`) across `3/3` seeds. When `OBS-S115-01` ZOH-inflated `|z_A3|` perturbed `J(theta)` on seeds `137`/`2026`, **`FiveGateAntiGoodhartRatchet` (`G1..G5`) rejected `2/2` suboptimal picks (`accepted = false`)**. |

## Provenance, Workload & Shipped File Disclosures

1. **Pre-Staging Workspace & `git_head: null`:** The live RTX 3080 campaign (`2026-11-26T00:08:20Z .. 00:18:33Z`) ran inside an isolated non-git staging workspace prior to creating the PR branch, so `mlos_zone_b_s115_mode1.json` records `"git_head": null` while cryptographically binding `PREREG_S115_SILICON_PHYSICS_FEEDBACK_OPTIMIZER.md` (`4787a4f4...`) and `s115_live_gpu_results.json` (`d3b4b330...`).
2. **Cross-Track Kernel & Model Provenance:** `s115_live_gpu_eval.py` benchmarks `S107TransformerLM` (`evidence/track-s107-hypersphere-transformer/gpu_harnesses/s107_models.py`) against `HoloSphere-V2-sm86` (`cu_sha256: 15f9b3a2cd55752edc24e33664f8c6a3d60a8ade24036345ef7ebdc9def1f79f`, archived in `Foundation-0/aletheia#111` `su2_holonomy_scan_sm86.cu`; companion standalone [`Moissanite-Labs/holosphere@42acf10c42a7`](https://github.com/Moissanite-Labs/holosphere) & [`Moissanite-Labs/silisense@b549354396a8`](https://github.com/Moissanite-Labs/silisense)).
3. **Workload & Telemetry Stream Summary Policy:** All GPU runs use deterministic seeded synthetic integer token batches (`VOCAB_SIZE = 260`, seeds `[42, 137, 2026]`, zero external corpus dependency). Per the `AV=0` / compact-evidence rule, raw `64 B` high-rate telemetry frames are hashed online into per-run `frame64_merkle_sha256` digests inside `s115_live_gpu_results.json` rather than persisted as raw binary dumps; `s115_silisense_audit.py` recomputes all paired statistics, `J(theta)` rankings, and verdicts from the shipped per-block/per-seed summary vectors.
4. **Complete `12`-File Shipped Bundle (`evidence/track-s115-silisense-chip-feedback/`):** `PREREG_S115_SILICON_PHYSICS_FEEDBACK_OPTIMIZER.md`, `README.md`, `REPORT_S115_SILISENSE_GPU_EVAL.md`, `mlos_zone_b_s115_mode1.json`, `s115_live_gpu_results.json`, `s115_live_gpu_eval.py`, `s115_silisense_profiler.py`, `s115_feedback_autotuner.py`, `s115_silisense_audit.py`, `s115_silisense_certificate.json`, `test_s115_silisense_audit_r5.py` (pure stdlib, `5/5 OK`), and `test_s115_r5.py` (`@unittest.skipUnless` optional `numpy`/`scipy` guard).

## Verification (Pure Python Stdlib, Zero External Dependencies, Zero Sensor Opens)

```bash
python3 -I -B evidence/track-s115-silisense-chip-feedback/s115_silisense_audit.py --check s115_silisense_certificate.json
python3 -I -B evidence/track-s115-silisense-chip-feedback/test_s115_silisense_audit_r5.py
```
