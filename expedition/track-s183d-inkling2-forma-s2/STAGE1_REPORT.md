# Track S183d (`EXP-Q82b`) - Inkling-2-Mini Form A Stage-2 Report

- **Overall Verdict:** `KILL_FALSIFIED` (`aletheia.s183d.stage1_verdict.v1`)
- **Target HF Repo / Staging:** `ahrazzle/SiliInkling-2-Mini-FormA` (`$HOME/hf-releases/staging-siliinkling-2-mini-forma-v2/`, `upload_authorized=False`, `WEIGHTS=0` in `expedition/`)
- **KG-IA1-R1 (`0s Reuse & 168 BF16 & 0 SECDED`):** `PASS` (`convert_wall_s=0.0`, `SECDED=0`, `non168_diff=0.0`)
- **KG-IA2-R1 (`<= 6.2 GiB Global HYST_2 & Speedup`):** `KILL_FALSIFIED` (`vram=6.1063 GiB`, `reserved=6.9629 GiB`, `hit=0.860693`, `chatter_cut=0.488759`, `K=3 3.608 tok/s`, `11.668025 J/tok`)
- **KG-IA3-R1 (`Full-Orbit [6..17] K=3/4/5 Contraction`):** `KILL_FALSIFIED` (`leak=3.663396289537065e-15`, `postK3_rho4=0.676245`, `postK3_cos4=0.267666`, `K4 CD 1.490845->1.49722`, `K4 GSM 1.281626->1.252984`, `K4 WT2 2.888532->2.881669`)
- **KG-IA4-R1 (`Hoisted Zero-Backprop ES <= 720s`):** `KILL_FALSIFIED` (`updates=15`, `hoist=1.3451x`, `K3 CD 1.262549->1.237713`, `K3 GSM 1.07709->1.085959`, `K3 WT2 2.438784->2.442325`, `wall=710.516s`)
- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `K=3 3.608 tok/s` (`42.103 W` avg, `52.674 W` peak, `11.668025 J/tok`, `0.0857 tok/J`, `peak 63 C`)
> *Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*
