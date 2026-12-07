# Track S170 — Velocity Engine Stage-1 Rapid Kill-Gate Report (`EXP-Q62a..c`)

- **Track / Preregistration Lock:** `TRACK-S170` / `PREREG-W22-FLOW-CONTROL` (`AMENDMENT-1-PI-PHYSICAL-CORRECTION-4364`, SHA-256 `0e2ad6a25611186cfe473516a96124688c4ad00cc85622dabff2a66f6cd6be14`)
- **Stage-1 Scope & Velocity Rules:** Strictly pure Python 3 stdlib exact-$\mathbb{Q}$ (`int` / `Fraction`, `0` IEEE-754 floats, `0` `ast.Div` `/`, `0` bare `assert`s) + zero-proxy local data replay; `0` premature Lean 4 files and `0` 500-mutant fortress sweeps in Stage 1.
- **Execution Mode & Energy Policy:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), deterministic (`seed = 20261126`), `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `< 0.4 s` probe wall-clock (`<< 10 min` budget), `<= 0.2 s` CPU differential precheck (`aletheia.s170.cpu_precheck.v1`: `passed = True`, `within_200ms_budget = True`).
- **Canonical Verdict Artifact:** [`STAGE1_VERDICT.json`](STAGE1_VERDICT.json) (`payload_sha256 = 4ac3566151d296bed350303eff7d0b43462d0c0c4186a2c797b213adbb7971c7`, `verdict_sha256 = 464add339002b697a927634bf69ad88b9103925861988db4605d1359fea631e7`).

---

## 1. Executive Stage-1 Kill-Gate Scorecard (`3 / 3 PROMOTE_TO_STAGE2`)

| Arm | Target Pillar & Mechanism | Key Exact-$\mathbb{Q}$ & Real-Data Findings | Locked Negative Controls | Stage-1 Verdict |
|---|---|---|---|---|
| **`EXP-Q62a`** | Coupled Pilot-Valve Kirchhoff Network ($B_{\mathrm{ext}}^\top I_{\mathrm{ext}} = 0$) + Max-Weight Backpressure + $\check{H}^1$ (`⧇`) Braess/Farkas Guard + Duato Escape VC | `B_ext^T I_ext` & closed-loop KCL hold identically for $k \in \{1,2,3,6,16\}$; unbuffered surge crosses $1/1$ at $k=6$ (`3/2`) & $k=16$ (`24/11`); `100%` (`1/1`) burst drop & lossless peak backlog cut (`9->0` finite, `254->0` / `48->0` lossless) + `50%` (`1/2`) rail droop cut (`2/3 -> 1/3`) on both seeded (`20261126`) & real `Qwen3.6-35B-A3B` (`hot.jsonl`) loads | Open-loop `Top-k` (`1859/3072` syn, `89/768` real drops; `2/3` rail droop), Logical-subgraph `⧅` (`sum_sig != 0`), Uniform Random (`2/3` syn, `5/8` real droop), Unchecked Braess (`4/3 = +33.33%` blocked to `3/2`, `2174` / `2031` trapped vs `0`) | **`PROMOTE_TO_STAGE2`** |
| **`EXP-Q62b`** | Silicon 3-Timescale Droop/Surge-Tank Envelope (`30 kHz` Canary $\to$ `1875/16 Hz` `N=256` EWMA + `DualAxisCarry` $\beta_{\min}=11/20$ + Petra `k>=2` $\to$ `1 Hz` Kaizen) | All operating points satisfy $f_c\tau < 1/6$ (`1/10`, `32/375`, `1/10`, `H15b` `1/10`); separation ratios $\rho_{12} = 256/1$, $\rho_{23} = 1875/16$ ($\ge 10/1$); AVP $\Gamma = 0/1$; `48/48` upper-nibble fault detection; `Weft 16 B` `0/1` rollback drift; `DualAxisCarry` `72051579/68181865` exact `S164` parity | `10 Hz` NVML ZOH `OBS-S115-01` (`f*tau = 14/1..18/1 >> 1/6`, `3000/1` blind window, `H15c` `G5` `max_shock_z = 751839/5000..3368523/10000` rejecting `3/3` live `s115` seeds), `beta=0` shock (`3/2`), bang-bang chatter (`39` vs `0` switches), `k=6,16` surge cliff | **`PROMOTE_TO_STAGE2`** |
| **`EXP-Q62c`** | `OptiFab` Darcy–Forchheimer Geometric Diodicity ($\mathrm{Di} > 1$) + `SOP-16` Banū Mūsā (`850 CE`) / Al-Jazarī (`1206 CE`) Conical Float-Valves & Concentric Siphons | Darcy–Forchheimer `Di > 1` (`205/201 -> 3/1 -> 251/51 < 5/1`), `OptiFab C_4` upwind skew `2/1`; conical float-valve Banach contraction `L = 1/4 -> h* = 4/1` (`[2/1, 7/2, 31/8, 127/32, 511/128, 2047/512]`, verified across dense grid); concentric siphon hysteresis $\Delta h = 4/1$; read-only heritage SHA pins (`100` Banū Mūsā, `50` Al-Jazarī) | Linear Helmholtz–Stokes control (`Di = 1/1` identically) & symmetric M-matrix (`0/1` skew), Unregulated drain (`6561/16384 < 2`), Over-gain fountain limit cycle (`|T'|=2`, `3 -> 6 -> 0 -> 8 -> 0 -> 8`), `Ibn al-Nafīs` / `#45` `0/1` reverse leak vs Tesla `1/3` | **`PROMOTE_TO_STAGE2`** |

---

## 2. Exact Pure-$\mathbb{Q}$ & Real-Data Summaries

### 2.1 `EXP-Q62a`: Coupled Pilot-Valve Kirchhoff Fan-Out Sweep & Routing Replay

- **Extended Physical Manifold (`V_DD=1, g_rail=6, g_ch=g_load=2 => g_eff=1, L_rail=1/16, C_dec=16, tau_r=1/4, V_margin=1/2`):**
  - `k=1`: `p_rail = 6/7`, droop `1/7`, `I_tot = 6/7`, `L*di/dt = 3/14`, surge ratio `3/7` (`safe`), `B_closed^T I_closed = 0`.
  - `k=2`: `p_rail = 3/4`, droop `1/4`, `I_tot = 3/2`, `L*di/dt = 3/8`, surge ratio `3/4` (`safe`).
  - `k=3`: `p_rail = 2/3`, droop `1/3`, `I_tot = 2/1`, `L*di/dt = 1/2`, surge ratio `1/1` (boundary).
  - `k=6`: `p_rail = 1/2`, droop `1/2`, `I_tot = 3/1`, `L*di/dt = 3/4`, surge ratio `3/2` (`TRIPS` unbuffered margin).
  - `k=16`: `p_rail = 3/11`, droop `8/11`, `I_tot = 48/11`, `L*di/dt = 12/11`, surge ratio `24/11` (`TRIPS` unbuffered margin).
  - Off-state control (`k=6, pilot_on=False`): `p_rail = 1/1`, `I_tot = 0/1`, droop `0/1`.
- **Wheatstone Čech `⧇`, Braess Guard, & Duato Escape:** Exact potential `p = [5/7, 3/7, 2/7, 0]`, `omega_pot = 0/1`, loop-injected `omega_loop = 5/6`; Braess shortcut `3/2 -> 2/1` (`4/3` degradation) blocked by `⧇` guard (`slope = 1/2 > 0`); 4-router ring traps `4` packets in cyclic `V_a` vs `0` trapped in Duato acyclic `V_e`.
- **Routing Comparison (`T=512` steps, `3,072` tokens; both seeded `20261126` & real `Qwen3.6-35B-A3B` `hot.jsonl` `8,008` records + `S137` Zipf):**
  - Candidate (`BP+Cech+Duato+PilotGuard`): `0/1` drop rate, `0` peak backlog, `peak_bank_fanout_k = 3`, `1/3` peak rail droop, `1/1` surge ratio, `0` trapped packets.
  - Open-loop `Top-k`: `1859/3072` (`60.51%`) seeded drops & `89/768` (`11.59%`) real drops; under lossless matched throughput (`3,072/3,072` delivered), peak backlog is `254` (seeded) / `48` (real) vs `0` (`100%` cut) and peak rail droop is `2/3` vs `1/3` (`50%` cut).

### 2.2 `EXP-Q62b`: 3-Timescale Silicon Envelope & Pinned `S115`/`S113`/`S164` Replay

- **Delay-Bandwidth & Separation:** Tier 1 (`30,000 Hz`, `f_c*tau = 1/10`), Tier 2 (`1875/16 Hz`, `32/375`), Tier 3 (`1 Hz`, `1/10`), `H15b` MSR (`1/10`) all satisfy `< 1/6`; $\rho_{12} = 256/1$, $\rho_{23} = 1875/16$, NVML/Razor period ratio `3000/1`.
- **Pinned Real-Silicon Telemetry Replay (`s115_live_gpu_results.json` @ `8bdfe5f4...`, `s113` @ `831ab960...`, `s164` @ `c17ed72e...`):** Verified `36/36` `H15a` arms (`max |z_A3| = 529683/2500`, `dt_ms` in `[27639/5000, 20563/2500]`), `H15c` `G5` `max_shock_z` in `[751839/5000, 3368523/10000]` rejecting `3/3` seeds under `OBS-S115-01`, `S113 E1 CORE0` `kappa_h1 = 17371924671689/30362481371231`, and exact `S164` `DualAxisCarry` `72051579/68181865` vs `beta=0` `3/2`.

### 2.3 `EXP-Q62c`: Geometric Diodicity & `SOP-16` Constant-Head Float-Valves

- **Darcy–Forchheimer vs Stokes:** `Di(1/100)=205/201`, `Di(1/10)=25/21`, `Di(1/2)=9/5`, `Di(1)=7/3`, `Di(2)=3/1`, `Di(10)=13/3`, `Di(100)=251/51` vs Stokes `1/1` identically; `OptiFab C_4` skew `2/1` vs symmetric `0/1`; Tesla `1/3` reverse leak vs `Ibn al-Nafīs` / `Al-Jazarī #45` `0/1`.
- **Banū Mūsā (`850 CE`) & Al-Jazarī (`1206 CE`):** Conical float-valve `T(h) = h/4 + 3` (`L = 1/4`, `h* = 4/1`) vs unregulated drain (`6561/16384 < 2/1`) and over-gain alternating fountain limit cycle (`[3/1, 6/1, 0/1, 8/1, 0/1, 8/1, 0/1, 8/1, 0/1]`), plus concentric siphon hysteresis `delta_h = 4/1`.

---

## 3. Verification Receipts & Promotion Recommendation

- **`3x -I` Bit-Identical & Test Suite (`0` bare asserts, `0` floats, `0` `ast.Div`):**
  - `test_s170_flow_stage1.py` (`6/6 OK` across `-I -B`, `-I -O -B`, `-I -B -W error`, `< 0.9 s` each).
  - `s170_pilot_valve_stage1.py --check STAGE1_VERDICT.json`: `PASS` across all 3 isolated modes (`verdict_sha256 = 464add339002b697a927634bf69ad88b9103925861988db4605d1359fea631e7`).
- **Stage-2 Recommendation:** **`PROMOTE_TO_STAGE2` on all `3/3` arms (`EXP-Q62a`, `EXP-Q62b`, `EXP-Q62c`)** — ready to unlock Stage-2 pure-`Init` Lean 4.36.0 formalization and cross-repo integration (`Moissanite-Labs/{holosphere,silikernels,silisense}`, `aska-physical/optifab`, `Foundation-0/{continuum,bayt-al-hikma}`).
- **Artifact SHA-256 Manifest:**
  - `s170_pilot_valve_stage1.py`: `e2bb8dc95b32ba418adc488921891d079c6214d1978521428c14f4019ec7b4a0`
  - `test_s170_flow_stage1.py`: `ba79405fde6f2282e3002067a1b90b9069bcb8f04b9fae407777d9efa86b96d3`
  - `STAGE1_VERDICT.json`: `b3a1cb250437c786ca85dc5587c7cab573dc969fdd8786c7c7d68be9a45d40cd`
