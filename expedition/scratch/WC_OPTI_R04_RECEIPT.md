# Receipt: `Foundation-0/wc-opti` Round 04 (`opti-r4-h4had16-llm`)

- **Repository:** `Foundation-0/wc-opti` (`isPrivate = true`, `experiments/round_01..03/` untouched)
- **Plan Commit (Preregistration Ancestor):** `8d0bf72f3fe740e8dca297af866443afe7fc292f`
- **Data/Report/Verifier Commit (`main`):** `f2e79f536443d2a2bd2cba33866b2535844c2feb` (pushed to `origin/main`)
- **Issue #2 Summary Comment:** `https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7386941643`
- **Live Compute & Spend:** Modal `mlabs` `1x NVIDIA H200` (`ap-Gum8Tz1U1ZqmgORxj2vP7O`, `public.ecr.aws/whitecircle/halo:hopper-1.3.0`), **`185.946 s`** GPU wall (`203.62 s` client) = **`$0.2345 USD`** (`9.4%` of `$2.50` cap, `<= 1,500 s` cap; `wc-spec-scale-cache` mounted READ-ONLY `$0` weight pull; **`0` local GPU launches**).
- **Overall Verdict (`Law 4: N0`):** **`MIXED_PARTIAL_FALSIFICATION`** (**`3/7` `PROMOTE`**, **`4/7` honest `FALSIFIED`**, `engineering_integrity_passed = True`, zero waivers).

## Headline Results by Arm

| Arm | Gates | Verified Live H200 Results |
|---|---|---|
| **Arm A** (`U_64` on `63` real `14B/26B-A4B/31B` weights + H200 Triton) | `G1 FALSIFIED`, `G2 PROMOTE`, `G3 FALSIFIED` | `INT4_g64`: `U_64` beats `Identity` (`+0.434..+0.892 dB`), `Had.16.3`, and `GSR-64` on `3/3` models; `NVFP4_g64`: `U_64` beats all on `3/3` models; `cr_peak` cut `29%–49%`; BF16 ortho `0.00000000` vs `GSR-64` `0.01944521` (`1.93x` lower roundtrip); R5 `U_64_wrong_inv_r5` collapses `-20.0..-21.0 dB` (to `-0.52..-0.56 dB`). Honest falsifications: `NVFP4_g16` micro-block scale dilution (`-0.047..-0.093 dB` for ALL rotations incl. `GSR-64`), `NVFP4_g64` cov drift (`0.0071..0.0113` vs `0.0064..0.0101`), and H200 HBM-bound Triton `U_64` (`3,033.3 GB/s`, `0.0` BF16 diff, `11.5x` vs PyTorch factored, `1.147x` vs `Block-H16`, `0.8699x` vs cuBLAS `GSR-64` `3,360.6 GB/s`). |
| **Arm B** (`BW_16^int` vs `2Z^16+RM(1,4)` + `Q_16` automorphism) | `G4 PROMOTE`, `G5 PROMOTE` | On `32,768` real 16-blocks/model (`100%` verified lattice membership, FP64): `BW_16^int` beats `2Z^16+RM(1,4)` by **`+0.0535 dB` (`z=+10.13σ`, Qwen3-14B)** and **`+0.0644 dB` (`z=+14.20σ`, Gemma-4-31B)** and `Z^16` by `+0.8240 / +0.8628 dB` (clipped 4-bit `+1.20..+1.54 dB` over `NVFP4_g16`). Exact `Q_16` automorphism invariance: `BW_16^int` **`|ΔSQNR| = 0.000e+00 dB`**, `max |Δrel| <= 9.02e-17`, **`0.00%`** broken blocks vs `2Z^16+RM(1,4)` **`66.86% / 67.45%`** broken blocks (`|ΔSQNR| = 5.87e-3 / 4.32e-3 dB`). |
| **Arm C** (`W_white ⊗ U_64` held-out layer-output MSE) | `G6 FALSIFIED` | Cauchy-Schwarz `Σ^{1/4} ⊗ U_64` (`w_white_zca64_opt_u64`) cuts held-out L2 error **`-36.2% / -35.6%`** on `Gemma-4-31B` (`0.03290 / 0.03722`, unanimous `#1`) and **`-9.8% / -9.3%`** on `Qwen3-14B` (`0.05860 / 0.06531`; zero-overhead `w_white_diag_half_u64` wins `#1` at `0.05790 / 0.06459`, `-10.9%/-10.3%`), while full `Σ^{1/2}` degrades on both models. `G6` honestly falsified on 1/16 sub-clauses (`Qwen3-14B NVFP4_g16`: `0.05860` vs unrotated `w_white_zca64_opt` `0.05840`, `+0.00020`). Controls: R5 wrong-inv `0.758 / 0.636`, shuffled null `0.109–0.181`. |
| **Arm D** (`Inkling-2-Mini` `mxfp8` row-0/`K=1152` + steady NVML) | `G7 FALSIFIED` | **`8/8`** real `mxfp8` banks pass row-0/boundary audit (`Δ=0.0`, full 128-expert `torch.equal`), **`6/6`** live GPU R5 faults caught, **`27/27`** steady-window `20 Hz` NVML records pass (`sample_count=40..55`, `wall_s>=2.20 s`, `poll_fail=0`, `thr_fail=0`, `telemetry_complete=True`), `24L` steady (fresh independent caches) **`37.473x`** (`77.766 ms`, `-97.43%` J/step, **`239.926 tok/J`**, `evict=0`, `max_inter_layer_tier0_bytes=0`). `mxfp8 K=1152` hits **`2.280x`** (`3.7528 -> 1.6462 ms`, `0` warnings, `Δ=0.0`, `-59.6%` J/call, matching `K=2304` `1.6428 ms`) — honestly falsified solely vs prereg `2.5x` threshold. |

## Artifact SHA-256 Digests & Verification Gates

| File (`$HOME/Projects/wc-opti/`) | SHA-256 |
|---|---|
| `experiments/round_04_h4had16_bw16_nvfp4/PREREGISTRATION.md` | `22a2b6277b53763ffd06b03de176ed980fe64005bc0f940cea8c520f932ea26a` |
| `experiments/round_04_h4had16_bw16_nvfp4/REPORT.md` | `82c8cfc1842ae6be16e836c0db090d1875c9cfeadf275de096f29bd49435811a` |
| `experiments/round_04_h4had16_bw16_nvfp4/results.json` | `c921150a79d2551d62ff55c153d00be0e3ed78a4ad78e7ad3270872b64d24119` |
| `experiments/round_04_h4had16_bw16_nvfp4/verify.py` | `eddc4700e358c9ca787caabf988271e9f9484214349a91b41a1c1f4eb2c7a2cc` |
| `experiments/round_04_h4had16_bw16_nvfp4/test_round4.py` | `2cf7935f215e7e3a57a58e1cb1f55910dbe4145b39465cbc4893da771992fbdb` |
| `infra/modal_round4_h200.py` | `fe20c8d9706d6209281a75dba842c284988f6595e4d10700b2312130de0eb747` |

- **`3x -I -B` Parity:** `verify.py` bit-identical (`9f775d713d6f31a393062a72cda53b1222fe6ff7c53d2ae5118adcc3db07a93e`, `24.82 MiB` peak VmHWM, `0.04 s`) & `test_round4.py` `10/10` PASS across `-I -B`, `-I -O -B`, `-I -B -W error`.
- **Mutation Gate:** `aletheia mutate verify.py --test-cmd "python3 -I -B test_round4.py"`: **`68 / 68` (`100.0%` kill rate, `0` survived, `null_mutant: passed`)**.
- **Audit Gate:** `aletheia audit-check $HOME/Projects/wc-opti/experiments/round_04_h4had16_bw16_nvfp4 --scripts verify.py test_round4.py --safety-scan --strict-ancestors --prereg-check --plan-commit 8d0bf72 --data-commit f2e79f5`: **`PASS` (`0` findings, `r4_scripts_passed=2/2`, `WEIGHTS=0`, `PYCACHE=0`)**.
- **Regression Check:** `round_01..03` verifiers + `scripts/check_submission_readiness.py` all **`PASS`**.
- **Energy Disclaimer:** *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*
