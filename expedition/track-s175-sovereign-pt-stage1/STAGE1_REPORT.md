# Track S175 (`EXP-Q55`) — Sovereign `8 GiB` Closed-Loop Post-Training Stage-1 Report

- **Track / Queue / Preregistration:** `TRACK-S175` / `EXP-Q55` / `PREREG-W22-SOVEREIGN-PT` (`SHA-256: faeef00a351a69bd0bfdbb03df0cac2c32b5651c21c159614325b25606000fec`)
- **Overall Stage-1 Disposition:** **`PARTIAL_PROMOTE_SELECTIVE`** (`passed=['KG-3']`, `killed=['KG-1', 'KG-2']`)
- **Hardware & Governance:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`8192 MiB`), overall peak VRAM **`4978.0 MiB`** (`4.86 GiB < 6.5 GiB`), wall-clock **`1586.7 s`** (`26.44 min`), `WEIGHTS = 0` inside `expedition/`, `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`payload_sha256: 0ee0f8384ff5eaf154355ccf657ff4f7f9a03bd9ae84aba9dca9bc2fdc3f474b`)

---

## 1. Law-4 Programmatic Kill-Gate Scorecard

| Gate | Preregistered Criterion | Measured Live Outcome | Law-4 Verdict |
|---|---|---|---|
| **`KG-1`** (`FT_PIWL` Anti-Windup) | `>= 50%` OOB revert cut vs exact `s167:1178` on BOTH `0.5B` (`n=7`) AND `1.5B` (`28/28L`), `0` SECDED/OOB | `0.5B`: **`65.46%`** cut (`63,665,746 -> 21,990,345`; repeated cut `97.25%`); `1.5B`: **`49.71%`** cut (`31,235,236 -> 15,709,535`; repeated cut `75.48%`); `syn=0`, `oob=0` | **`KILL_FALSIFIED`** |
| **`KG-2`** (Unified Wave-22 vs `S167` & Base) | `A4_Unified_Laminar` beats BOTH `A1` & `A0` (`p_Holm < 0.05` & 95% bootstrap CI > 0), `< 6.5 GiB`, `0` SECDED, WT2 `<= +0.15` | GT NLL delta vs `A1`: `+0.0907` (`p_Holm=0.21875`, CI `[+0.0589, +0.1221]`), vs `A0`: `-0.0497` (`p_Holm=0.21875`, CI `[-0.0678, -0.0320]`); Pass gain vs `A1`/`A0`: `-1.79 pp` / `-2.46 pp`; WT2 delta `+0.4002` nats; Peak `4978.0 MiB` | **`KILL_FALSIFIED`** |
| **`KG-3`** (`S172` Laminar vs Uniform ES) | `A4_Unified_Laminar` (`12/24L`) beats `A3_Unified_Uniform` (`24/24L`) at matched budget (`p < 0.05` & 95% CI > 0) | GT NLL delta (`A3 - A4`): `+0.1649` (`p_seed=0.01562`, CI `[+0.1384, +0.1917]`); Pass delta (`A4 - A3`): `+1.23 pp` (`p_seed=0.56250`) | **`PASS`** |

---

## 2. Real `SiliQuant A_16` (`3.0 bpw`, `R^2 = 651`, `+0 B` Fold) `Qwen2.5-0.5B` Results (`n = 7` Seeds, `128` Unseen Test Items)

| Arm / Reference | Held-Out Pass@1 | Held-Out Verifier Rew | Held-Out GT NLL (nats) | Held-Out WT2 NLL (PPL) | Total OOB Reverts (Repeated) | Peak VRAM Alloc / Resv (`MiB`) | Wall (`s`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| *Ref: Unquantized `BF16` `0.5B`* | `4.69%` | `0.3082` | `0.6339` | `3.0081` (`20.25`) | — | — | — |
| *Ref: Frozen `BF16` `1.5B` Teacher* | `7.81%` | `0.3425` | `0.5365` | — | — | `3840.9 / 4458.0` | — |
| **`A0_Base`** (`3.0 bpw` `A_16`, `0` ES) | `6.25%` | `0.1996` | `0.7882` | `3.4492` (`31.48`) | `0` (`0`) | — | — |
| **`A1_S167_Baseline`** | `5.58%` | `0.2473` | `0.9286` | `3.9675` (`52.85`) | `63,665,746` (`42,681,333`) | `2989.1 / 4094.0` | `298.4` |
| **`A2_S167_Plus_PIWL`** | `5.92%` | `0.2453` | `0.9801` | `3.8230` (`45.74`) | `21,990,345` (`1,175,798`) | `2988.7 / 3654.0` | `326.8` |
| **`A3_Unified_Uniform`** | `2.57%` | `0.1931` | `1.0028` | `3.9979` (`54.48`) | `28,495,730` (`1,908,922`) | `3145.6 / 3650.0` | `410.3` |
| **`A4_Unified_Laminar`** | `3.79%` | `0.2084` | `0.8379` | `3.8494` (`46.97`) | `12,872,877` (`1,847,830`) | `3145.6 / 3650.0` | `332.3` |

- **VOPD Phase-0 Diagnostics (`112` prompt-seed groups):** `c_x > 0` (extrapolate past `1.5B` teacher): `59`, `c_x < 0` (teacher-verifier conflict pullback): `35`, `sigma_V == 0` (`EXP-Q54c` variance-gated safe `c_x = 0` fallback): `18`.
- **Diagnostic `A3_Unified_Uniform` vs `A1` / `A0` GT NLL Reduction:** vs `A1` = `-0.0742` (`p_Holm=0.14062`), vs `A0` = `-0.2146` (`p_Holm=0.03125`).

---

## 3. Full `28/28`-Layer `Qwen2.5-1.5B` Packed Live `5`-Step `FT_PIWL` Scale Probe (`81,887,232` `A_16` Blocks)

| Arm (`4.5 bpw`, `R^2 = 5213`, `196` Linears) | Total OOB Reverts | Repeated OOB Reverts | Tangential Moves Saved | `A_16` Flips | SECDED Syndromes | Peak Alloc / Resv (`MiB`) | Wall (`s`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`S167_1178_Unclamped`** | `31,235,236` | `19,857,560` | `0` | `708,753,772` | `0` | `4338.5 / 4976.0` | `22.1` |
| **`S173_FT_PIWL_Tangential`** | `15,709,535` | `4,869,139` | `6,059,572` | `1,133,089,244` | `0` | `4336.2 / 4978.0` | `31.3` |

- **Live `1.5B` `FT_PIWL` Impact:** Cuts total committed OOB reverts by **`49.71%`** and repeated OOB reverts by **`75.48%`**, while staying strictly `< 6.5 GiB` (`4338.5 MiB` alloc / `4978.0 MiB` reserved, resident `3343.6 MiB`, `0` SECDED syndromes, `0` committed OOB groups, `+0 B` fold error `5.72e-06`).

---

## 4. Pinned Anchor Provenance (`SHA-256` Verified on Disk)

- `dossier_quad_2611`: `bcebfcc4fcc7275ebe74933ab8cc87ca1b70bed9e96e64c5df7d2e3b0b277e1f`
- `s167_empirical_results`: `d6edf352c5b8ba76d04550a506812c8c22223cb117a666582fb065f65cde9e67`
- `s167_es_live_bench`: `759852360383f08c46eb10fcb3e8aa1c744e11bfc8b7e8a6c9427f19ae8e4439`
- `s172_exp_q63a_results`: `a18d0ae441fc7d6d2416d256594e163e13adf710078f3c83d780e52cffadf016`
- `s172_stage1_verdict`: `bc6f8db6057cfcd438d4f3a4198de9fea8203162b613f6562920fd936adad9de`
- `s173_plc_flow_stage1`: `f840d6a2dcd342a728cc2e650a09eca0bcb72f397db5e9b426f0d6f8e08f75bb`
- `s173_stage1_verdict`: `8e945c8db0da77ed90ee26980e0f85049943fc41b5ec61ee236f956d11444f1d`

---

## 5. Law-4 Forensic Analysis & Stage-2 Implications

- **`KG-3 = PASS` (`Track S172` Laminar `step_norm_rel` Layer Allocation Validated Live):** Freezing the `12` lowest-`step_norm_rel` middle layers (`84/168` active linears) beats uniform `24/24`-layer ES (`A3`) on held-out Countdown verified-solution NLL across **`7/7` seeds** (`0.8379` vs `1.0028`, `+0.1649` nats, exact two-sided `p = 0.015625`, 95% item bootstrap CI `[+0.1384, +0.1917]`), improves pass@1 (`+1.23 pp`) and WikiText-2 PPL (`46.97` vs `54.48`), cuts OOB reverts `54.8%`, and runs `19%` faster.
- **`KG-1 = KILL_FALSIFIED` (Honest `0.29 pp` Hairline Miss on `1.5B` Total Reverts):** `FT_PIWL` cuts live OOB reverts **`65.46%`** (repeated **`97.25%`**) on `Qwen2.5-0.5B` (`PASS`), and cuts repeated OOB reverts **`75.48%`** (`19.86M -> 4.87M`, saving `6.06M` tangential moves and lifting `A_16` flips `+59.9%`) on full `28/28`-layer `Qwen2.5-1.5B` (`4978.0 MiB` peak `< 6.5 GiB`, `0` SECDED syndromes), **but** `1.5B` total reverts (`5`-step probe incl. cold step-1 boundary hits) land at **`49.71% < 50.0%`**. Under strict Law-4 preregistration discipline we keep `KG-1 = KILL_FALSIFIED` without moving thresholds.
- **`KG-2 = KILL_FALSIFIED` (`d/N` Diffusive Drift Obstruction on `3.0 bpw` Full-Param ES):** While `A4_Unified_Laminar` beats `A1_S167_Baseline` on held-out GT NLL (`0.8379` vs `0.9286`, item 95% CI `[+0.0589, +0.1221]`) and WT2 PPL (`46.97` vs `52.85`), **all four** full-param ES arms (`N = 8` rollouts in `d = 179M–358M`) diffuse away from `A0_Base` (`0.7882` GT NLL, `3.4492` WT2 NLL, `+0.4002 > +0.15` WT2 drift). Total wall-clock was `1586.7 s` (`26.44 min > 12 min` target, logged honestly as `within_12min_budget = false`).
- **Stage-2 Action:** Promote `Track S172` laminar `step_norm_rel` layer targeting + `Track S173` `FT_PIWL` tangential anti-windup into low-rank (`EGGROLL`/subspace) ES inside the top-12 laminar layers so `d_eff / N` drops `100x–1000x` and eliminates diffusive drift below `A0_Base` within `< 6.5 GiB` VRAM.

