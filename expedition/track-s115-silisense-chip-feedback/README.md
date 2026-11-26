# Track S115 — `Project SiliSense`: Closed-Loop Silicon Physics Profiler, Precursor Governor, & `EDP` Kernel Autotuner

- **Preregistration (Immutable Lock):** `notes/holosphere_kernel_transformer_2026_11_25/PREREG_S115_SILICON_PHYSICS_FEEDBACK_OPTIMIZER.md` (`SHA-256: 4787a4f407bb09b440c19190a24e89fead862ba9cec96edd68e5d222e0f0dc75`)
- **Live Evaluation Report:** [`REPORT_S115_SILISENSE_GPU_EVAL.md`](REPORT_S115_SILISENSE_GPU_EVAL.md)
- **Canonical Pure-Stdlib Audit & Certificate:** `s115_silisense_audit.py` + `s115_silisense_certificate.json`
- **Ring-0 `mlos` Zone-B Provenance:** `mlos_zone_b_s115_mode1.json` (`receipt_sha256: 654b67bdfce8b8f7dbc77e4576d67759d843ad2332d126945f3aebe6d54088fa`, `clean_hardware_run: true`, `WEIGHTS=0`, `AV=0`, `ELF=0`)

## Live Mode-1 RTX 3080 Scorecard (`Seeds = [42, 137, 2026]`, Zero Mic/Camera/IR Opens)

| Hypothesis | Verdict | Headline Live Measurement |
| :--- | :---: | :--- |
| **`H15a`** (`EXP-Q21a`) | **`FALSIFIED`** | `HoloSphere-V2-sm86` (`27/27` `0 B` spills) achieved **`6.30×` speedup** and **`5.97×` lower `mJ/tok`** (`11.16` vs `66.59 mJ/tok`) over `Eager H7b`; Criterion 1 passed (`A7` uncore copula MI `z_iaaft = +5.50σ, p_Holm = 0.00375 < 0.005`), while Mode-1 `A7` (`-14.66%`) and `10 Hz` NVML ZOH-limited `|A3|` missed `-20%` (`OBS-S115-01`). |
| **`H15b`** (`EXP-Q21b`) | **`FALSIFIED`** | `SiliSense-Precursor-Gov` (`f*tau = 0.10 < 1/6`, `floor_to_exact_f32` `g_min = 0.72`) cut `SwPowerCap` stall fraction vs `NoGovernor` by **`-9.30%` (`z = -7.922, p_t(df=2) = 0.0156`)** and step `mJ/tok` CV by **`-11.41%` (`z = -2.098`)** (`-5.63%` vs `Shuffled-Trigger-Control`), falling short of locked `-25%` / `-20%` Mode-2-calibrated gates. |
| **`H15c`** (`EXP-Q21c`) | **`FALSIFIED`** | Bare-metal `cfg_sm86_mb16_ga1_ckpt0` won both throughput (`57,913 tok/s`) and sustained `EDP` (`0.1885–0.1941 mJ·ms/tok²`); ZOH-inflated `|z_A3|` perturbed `J(theta)` on `2/3` seeds, and **`FiveGateAntiGoodhartRatchet` rejected `2/2` suboptimal picks (`accepted = false`)**. |

## Verification Commands (CPU-Only, Zero Sensor Opens)

```bash
/usr/bin/python3 -I -B s115_silisense_audit.py --check s115_silisense_certificate.json
/usr/bin/python3 -I -B test_s115_silisense_audit_r5.py
```
