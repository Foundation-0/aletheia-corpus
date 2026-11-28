# Track S183c (`EXP-Q82`) - Inkling-2-Mini Form A Stage-1 Report

- **Overall Stage-1 Verdict:** `KILL_FALSIFIED` (`aletheia.s183c.stage1_verdict.v1`)
- **Target HF Repo / Staging:** `ahrazzle/SiliInkling-2-Mini-FormA` (`$HOME/hf-releases/staging-siliinkling-2-mini-forma/`, `upload_authorized=False`, `WEIGHTS=0` in `expedition/`)
- **KG-IA1 (`Wire & Gauges & 168 BF16`):** `PASS` (`rss=3.5844 GiB`, `SECDED=0`, `fp32_gauge_err=1.073e-06`, `bf16_norm_round_diff=0.018034`)
- **KG-IA2 (`HYST_2 3x Expert Cache`):** `KILL_FALSIFIED` (`vram=6.8965 GiB`, `hit=0.802675`, `chatter_cut=0.940039`, `reload_diff=0.0`)
- **KG-IA3 (`L17 QR FP-Solve + Riccati`):** `KILL_FALSIFIED` (`leak=3.782888924998994e-15`, `K4 cos=-0.000769`, `K4 rho=5.584008`, `K5 rho=5.584008`, `K3 wt2_drift=0.0`)
- **KG-IA4 (`L0..5 Hoist + LOO-ROLL + FT_PIWL`):** `KILL_FALSIFIED` (`hoist_diff=0.0`, `cd_gain=0.0`, `gsm_gain=0.0`, `wt2_drift=0.0`, `experts_mod=0`)
- **Live Decode Throughput & NVML Energy (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `K=3 2.71 tok/s` (`66.92 W` avg, `69.17 W` peak, `24.692972 J/tok`, `0.0405 tok/J`, `peak 72 C`)
> *Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*
