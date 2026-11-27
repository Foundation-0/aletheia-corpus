# Track S173 — Velocity Engine Stage-1 Rapid Kill-Gate Report (`EXP-Q64a`, `EXP-Q64b`)

- **Track / Preregistration Lock:** `TRACK-S173` / `PREREG-W22-PLC-FLOW` (`SHA-256: e8fee6596b6b46ecb22fe294f26a3f96d4a8a6bb78c76d75f8701b2f29c5f050`)
- **Stage-1 Scope & Velocity Rules:** Pure Python 3 stdlib exact-$\mathbb{Q}$ (`int` / `Fraction`, `0` IEEE-754 floats, `0` `ast.Div` `/`, `0` bare `assert`s, `0` unseeded RNG) + pinned disk trace verification; `0` premature Lean 4 files and `0` 500-mutant fortress sweeps in Stage 1.
- **Execution Mode & Energy Policy:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), `seed = 20261126`, `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`, CPU precheck `within_200ms_budget = True`.
- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`payload_sha256: fee69d0a5c9bf084c2899676c6b38dd7b628b085e6bd00212943ee99b2286389`, `verdict_sha256: 3be9c89edc8bfddec6cbfdf024e6b02a7354dd08588d2e7d5a326f34355dfab9`)

---

## 1. Stage-1 Kill-Gate Scorecard

| Arm | PLC Idioms & Silicon Targets | Measured Exact-$\mathbb{Q}$ Outcome | Negative Controls Caught | Stage-1 Verdict |
|---|---|---|---|---|
| **`EXP-Q64a`** | `FT_PIWL` / `PIDAntiWindup#Combined` vs `s167:1178` (`4,413,737` `1.5B` + `63,634,691` `0.5B` OOB reverts), `HYST_2`+`ACTUATOR_PUMP`, `OverrideLoop` | Repeated OOB reverts cut **`1/1`** (`100.00%`, `4.5 bpw`) & **`1/1`** (`100.00%`, `3.0 bpw`) on boundary reversal; `7`-seed stress cut **`167/189`** (`88.36%`) & **`52/63`** (`82.54%`); `0` SECDED / `0` OOB commits; `HYST`+dwell cuts chatter **`62/67`** (`92.54%`, `EXP-Q61b`) & **`22/29`** (`75.86%`, MoE); tracked override release jump **`0/1`** | `s167:1178` windup (`36` repeated reverts, `2`-step reversal lag); `O-AW1` naive all-zero (`loss 160` vs `FT_PIWL` `0`); untracked override jump `55/1`; `O-HS1` immediate bypass `True` | **`PROMOTE_TO_STAGE2`** |
| **`EXP-Q64b`** | `OpenPLC`/`Beremiz` Scan Cycle + `SafeHalt`, `OverrideLoop` (`30 kHz` SECDED / `SwPowerCap`), `FT_RMP` (`k=6,16`), `SEL2_OF_3` (`SOP-11`) & `SOP-21` Swap | `0` torn reads + `SafeHalt` on `45 > 100/3 us`; tracked auctioneer `0` violations & bumpless release **`0/1 W`** / **`0/1 mV`**; `FT_RMP` (`KR=3`) caps `k=6,16` step surge at **`1/1`** (`<= 1/1`) + **`0`-cycle** `rmp:=FALSE` bypass; `SEL2_OF_3` isolates `1/3` (`W in {1,2,3}`) & fails closed (`W=4`); `36/36` `S115` arms `< 110 W` | Non-atomic mid-scan torn read (`1`); untracked release spike **`45/2 W`** / **`44/1 mV`**; un-ramped `k=6,16` surge **`3/2` & `24/11`**; `rmp=True` delayed halt; `O-SC1` 2/3 monoculture consensus | **`PROMOTE_TO_STAGE2`** |

---

## 2. Detailed Exact-$\mathbb{Q}$ Verification Evidence

### 2.1 `EXP-Q64a`: `FT_PIWL` Anti-Windup vs `Track S167:1178`, `HYST`+`ACTUATOR_PUMP`, & `OverrideLoop`

- **Pinned `Track S167` Defect Verification:** Verified exact line `1178` in `s167_es_live_bench.py` (`ef_res[n] = (u_fixed - realized * ALKASHI_Q).clamp(-127, 127).to(torch.int8)`) and reconciled `s167_empirical_results.json`: **`4,413,737`** `Qwen2.5-1.5B` OOB reverts (`81,887,232` `A_16` blocks) + **`63,634,691`** `Qwen2.5-0.5B` `T1` OOB reverts across `7` seeds.
- **`A_16^8` Boundary Reversal (`R^2 = 5213` / `651`):** `s167:1178` accumulates `ef_res` to `±127`, producing `36` (`4.5 bpw`) and `36` (`3.0 bpw`) repeated OOB reverts and delaying sign-reversal recovery by `2` / `2` steps. `FT_PIWL` tangential anti-windup cuts repeated OOB reverts to `0` (`100.00%`) and `0` (`100.00%`), recovers at step **`0`**, and maintains `0` SECDED/OOB commits.
- **7-Seed (`1671..1677`) ES Stress & `O-AW1` Oblique Flow:** Across `7` seeds, repeated OOB reverts drop `189 -> 22` (`88.36%` at `4.5 bpw`, mean loss `78/7 -> 50/7`) and `189 -> 33` (`82.54%` at `3.0 bpw`, mean loss `62/7 -> 48/7`). On oblique `O-AW1` boundary optimization (`4.5 bpw`), `FT_PIWL` tangential reaches loss `0` vs `160` (naive all-zero) and `160` (`s167`).
- **`HYST_2` + `ACTUATOR_PUMP` (`MIN_ONTIME=4`) & `OverrideLoop`:** Cuts `EXP-Q61b` `draft_k` switches `67 -> 5` (`92.54%`, matched throughput ratio `638552327547/644103309887`) and MoE route chatter `29 -> 7` (`75.86%`), with `O-HS1` `0`-cycle emergency bypass verified; `OverrideLoop` (`Tracking=True`) cuts release jump `55/1 -> 0/1` (`0` post-release ceiling violations).

### 2.2 `EXP-Q64b`: `30 kHz` Scan Cycle, Tracked Auctioneer, `FT_RMP` Slew Cap, & `SEL2_OF_3`

- **Scan Cycle & Watchdog:** `Read-All -> Compute -> Commit-All` incurs `0` torn reads vs `1` mid-scan torn read; watchdog triggers `SafeHalt` (`70/1 W`) on `45 > 100/3 us` overrun.
- **Tracked Auctioneer (`LowSelect` + `HighSelect` + `O-OV1`):** `Tracking=True` eliminates release jump (`45/2 W` / `44/1 mV` -> `0/1 W` / `0/1 mV`, `<= 1` unit, `0` violations), while preserving `O-OV1` discrete `+25/1 mV` `DED` rollback on injected fault.
- **`FT_RMP` & `SEL2_OF_3` (`SOP-11`/`SOP-21`):** `FT_RMP` (`KR=3`) ramps `k=6` (`[3, 6]`) and `k=16` (`[3, 6, 9, 12, 15, 16]`) with peak step surge `1/1 <= 1/1` vs un-ramped `3/2` and `24/11`; `_RMP_NEXT` holds `TL=2` reversal lockout; `rmp:=FALSE` halts `12 -> 0/1` in `0` cycles (`neg_ctrl = 6/1`). `SEL2_OF_3` isolates `1/3` faulty channels (`W=1,2,3`), fails closed (`W=4, E=True`) on 3-way divergence, detects `O-SC1` 2/3 monoculture failure, and `Beremiz` `swap_pending` commits valid updates while rolling back invalid updates (`98/1 W`). Replayed `36` pinned `S115` GPU arms (`max power = 45323/500 W < 110 W`, `f*tau = 1/10 < 1/6`).

---

## 3. Stage-2 Promotion Verdict

- **Promoted Arms (`2 / 2`):** `EXP-Q64a, EXP-Q64b` (`killed_arms = []`, `stage2_promotion_recommended = True`).
