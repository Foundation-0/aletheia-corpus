# Wave-22 Portal 211 Dossier: Learning Directly From Real Open-Source Flow-Management PLC Code (`IEC 61131-3` ST, `OSCAT`, `OpenPLC`, `Beremiz`, `SWaT`/`MiniCPS`, `EPANET`/`WNTR`)

- **Portal / Queue IDs:** `EXP-Q64a`, `EXP-Q64b` (PI Insight: *Learning Directly From Real Open-Source Flow-Management PLC Code*)
- **Preregistration Lock:** `PREREG-W22-PLC-FLOW` (`scratch/wave22/portal_plc_flow_control/PREREG_W22_PLC_FLOW.json`)
- **Cycle-Safe Link Graph:** `scratch/wave22/portal_plc_flow_control/nested_link_graph.json` (`31` nodes, `30` directed edges, `max_depth=2`, `has_cycle=false`, `100%` public `isPrivate == false`)
- **Timestamp (UTC):** `2026-11-27T05:06:00Z`
- **Law-4 Honesty & Novelty Scope:** `N0` (industrial PLC standards & libraries: IEC 61131-3 / IEC 61511, OSCAT Basic/Building, truST Platform, OpenPLC v3, Beremiz, SUTD SWaT / MiniCPS, EPANET 2.3 / WNTR, and `SOP-16` Banū Mūsā `~850 CE` / Al-Jazarī `1206 CE` hydraulic automata) + **`N1`** (concrete root-cause defect discovery in `Track S167` `s167_es_live_bench.py:1178` showing un-clamped `Al-Kāshī` `ef_res` integrator windup drives **`4,413,737`** OOB lattice reverts; Law-5 coordinate-free exact-operator transfer of 4 battle-hardened PLC idioms onto `SiliQuant`, `SiliSense`/`HoloSphere-Razor`, `EXP-Q61b`, `EXP-Q62`, `SOP-11`, and `SOP-21` with explicit obstructions and two `< 10 min` Stage-1 kill-gates).
- **Energy & Hardware Policy:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (`0` weights/large data in `expedition/`, temporary clones in `/tmp/plc_audit/` deleted after extraction).

---

## 1. Turn-0 `CS-28` & `SOP-16` Full-Portfolio Re-Entry

Executed `tools/portal_ingest_interpose.py` (`interpose.json`), `tools/epistemic_rag_graph.py --interpose --verify-operators` (`rag_interpose.json`), and `tools/epistemic_web_indexer.py --interpose --no-gh` (`web_interpose.json`).

### 1.1 Portfolio Interposition Summary
- **`interpose.json` (`3/7` strict keyword hits on Turn-0 query):**
  - `optimization_quantization` (`score=2`: `convex_covering_packing`, `zeroth_order_evolution_perturbation` -> `SiliQuant`, `Track S49b/S60/S72b/S167`)
  - `architecture_silicon` (`score=2`: `recurrent_loop_state_transport`, `hardware_memory_sparsity` -> `HoloSphere`, `Track S118/S123/S126/S131`)
  - `physical_engineering` (`score=1`: `physical_mechanics_field` -> `OptiFab`, `Track S51`)
- **`rag_interpose.json` & `web_interpose.json` cross-archive hits:**
  - Verified archive hits (`EXACT_OPERATOR_VERIFIED`): `Moissanite-Labs/silisense` (`score_q=13/40`, `web_hits=536`), `Moissanite-Labs/siliquant` (`97/300`, `496`), `Moissanite-Labs/silikernels` (`61/200`, `564`), `Moissanite-Labs/holosphere` (`49/200`, `705`), `aska-physical/optifab` (`107/840`, `524`), `Track S115`, `Track S49b`, `Track S20c`, `Track S151`.
  - Candidate hits requiring exact operator proof (`CANDIDATE_NEEDS_OPERATOR_PROOF`): `Portal 119`, `Portal 34`, `Portal 26`, `Moissanite-Labs/holosphere#5`, expanding effective coverage to `6/7` active pillars alongside `SOP-16` historical corpora.

### 1.2 `SOP-16` Historical Mechanical Interlocks (`Banū Mūsā ~850 CE`, `Al-Jazarī 1206 CE`)
Inspected read-only in `hf-datasets/islamic-scientific-heritage-text/04_optics_mechanics_chemistry/`:
1. **Banū Mūsā ibn Shākir (`d. 265 AH / ~850 CE`, *Kitāb al-Ḥiyal*, `banu_musa_hiyal_catalog.jsonl`):**
   - **Group 1 (`Models 1–74`):** Trick vessels, self-closing float-regulated valves (`مكاييل ذاتية الإغلاق`), and concentric siphons implementing **discrete mechanical hysteresis latches** and **pneumatic air-vent interlocks** (pouring stops instantaneously unless the operator covers/uncovers the hidden air-bleed orifice — an early 2-input `AND` valve interlock).
   - **Group 2 (`Models 75–88`):** Alternating hydraulic fountains (`النوافير الهيدروليكية المتبادلة`) using self-tripping changeover siphons (two-state alternating oscillator analogous to an unstably tuned dual-tank PLC toggle).
2. **Badīʿ al-Zamān al-Jazarī (`530–602 AH / 1136–1206 CE`, *al-Ḥiyal*, `al_jazari_machines_catalog.jsonl`):**
   - **Machine `#1` (Elephant Water Clock):** Constant-head hollow float & precision-orifice flow regulator (`طوافة مفرغة، صمام دقيق التدفق`).
   - **Machine `#29` (Dual-Float Ablution Basin):** Brass float-valve (`صمام العوامة`) mechanical proportional level governor preventing tank overflow (`HH` mechanical interlock).
   - **Machine `#45` (Double-Acting Two-Cylinder Piston Pump):** Crank-connecting rod + **4 non-return check valves (`صمامات عدم رجوع`)**, creating a mechanical 4-diode bridge preventing reverse flow dead-heading.
- **Explicit `SOP-16` Obstruction:** Mechanical float/check interlocks actuate continuously at `~0.1–1 Hz` via physical buoyancy and gravity seals without floating-point/integer accumulators, whereas IEC 61131-3 PLCs execute discrete synchronous scan cycles (`1–100 ms`) with software anti-windup, mode-tracking, and TMR voting, and silicon `HoloSphere-Razor` runs at `30 kHz` (`33.3 us/tok`).

---

## 2. Excavated Public Open-Source PLC Flow-Control Codebases (`isPrivate == false`, `SOP-9` / `SOP-10`)

Every repository below was verified `isPrivate == false` via `gh`, inspected directly at exact commit SHAs, checked for non-`main` branches/PRs (`SOP-9`), and scanned for author sibling portfolios (`SOP-10`).

| Repository (`isPrivate=false`) | License | Checked Branch & Commit SHA | Primary Source Files & Lines Inspected | `SOP-9` Branches/PRs & `SOP-10` Findings |
|---|---|---|---|---|
| **`RWTH-EBC/AixOCAT`** | `MIT` | `develop` @ `580100c2eb280a9e50ce7f22ae6bc9536157900b` | `FT_PIDWL.TcPOU:39-65`, `FT_PIWL.TcPOU:44-86`, `FT_PIDW.TcPOU:40-62`, `CTRL_PID.TcPOU:42-50`, `CTRL_OUT.TcPOU:24-32`, `HYST.TcPOU:28-48`, `HYST_1.TcPOU:26-34`, `FT_RMP.TcPOU:36-67`, `SRAMP.TcPOU:34-66`, `_RMP_NEXT.TcPOU:41-69`, `OVERRIDE.TcPOU:23-25`, `SCALE_X2.TcPOU:32`, `SEL2_OF_3.TcPOU:35-63`, `SEL2_OF_3B.TcPOU:33-35`, `ACTUATOR_PUMP.TcPOU:59-68`, `ACTUATOR_3P.TcPOU:78-160` | **PR `#109`** (`i108_pump_percent_voltage_conversion`) catches real integer-division bug `USINT_TO_SINT(nPercentRPM)/100` truncating `0..99%` to `0` (`-> USINT_TO_REAL/100.0`); `104-SensorLib`, `i89_tcunit_test`; `SOP-10`: `AixLib`, `BESMod`, `AgentLib` |
| **`tkucic/brOscatLib`** | `MIT` | `main` @ `a4c2967438a7e11e9ad3f6bab98b0d988aa85682` | `oscatBasic/FT_PIDWL.st:4-30`, `FT_PIWL.st:26-45`, `HYST.st:3-21`, `HYST_2.st:3-12`, `HYST_3.st:3-13`, `SCALE_R.st:3-7`, `OVERRIDE.st:3-5` | Clean vendor-neutral `.st` IEC 61131-3 OSCAT Basic ports + `oscatBasic_tests/` |
| **`PLC-lang/oscat`** | `OSCAT User Agreement` | `main` @ `54160c2933addefbf361b664ca910c093392315c` | `oscat.st:2229,2347,3249,3834` (`CTRL_OUT`, `CTRL_PID`, `FT_PIDWL`, `HYST`, `SRAMP`, `RMP_SOFT`) | Non-main branches `anbt/PRG-4659/4660/4692`; `SOP-10`: `PLC-lang/rusty` ST LLVM compiler, `StandardFunctions` |
| **`johannesPettersson80/trust-platform`** | `Apache-2.0` / `MIT` | `main` @ `af08ec5e6f0114fc9b7f86bb91869d51fead9519` | `libraries/control/src/control.st:146-214`, `examples/control/.../55-override-control/src/Main.st:20-115`, `40-bumpless-transfer/src/Main.st:185-252`, `libraries/plant/src/control_valve.st:46-90`, `district_pump_network_proxy_mediator/.../Main.st:25-48`, `crates/trust-runtime-core/src/{cycle.rs:12-44,watchdog.rs:13-75}` | Open PRs `#842..#844`; `SOP-10`: `codesys-mcp-toolkit`, `iec61131-conformance`, `open-ot-experiments` |
| **`OttoMeister/Siemens-Tia-Portal-PID-Controller`** | `WTFPL` | `master` @ `8c11eed3b586d199ef8093b094826ba81d109194` | `Source/fb_PI-Control_V18.0.1.scl:39-60`, `Source/fb_PID-Control_V18.0.2.scl:34-48` | Production Siemens S7 SCL TIA Portal PI/PID blocks with cycle-spike rejection & integral back-clamp |
| **`thiagoralves/OpenPLC_v3`** | `GPL-3.0` | `master` @ `b5d41356dab4aeadca0dd7ca64ba542f870b595d` | `webserver/core/main.cpp:133-237`, `webserver/lib/pid_st.txt:11-34`, `webserver/lib/ramp_st.txt:11-34` | Branches `feature/NOFWD`, `feature/TAG`, `dev-python3`; `SOP-10`: `OpenPLC_Editor` (`GPL-2.0`), `matiec`, `OpenPLC_Files` |
| **`beremiz/beremiz`** | `GPL-3.0` | `master` @ `b857b7f7552de165a3755022aac30c6624feb412` | `targets/Linux/plc_Linux_main.c:166-237`, `targets/Xenomai/plc_Xenomai_main.c:137-158`, `targets/plc_logic_main.c:41-49`, `targets/plc_ios_main_head.c:123-192` | PR `#92`; `SOP-10`: `beremiz/matiec`, `beremiz/Modbus` |
| **`iburres/otforge`**, **`pierredantas/esbmc-plc-benchmark-suite`**, **`alialaqoul/OpenUnit`** | Educational / `CC-BY-4.0`+`MIT` / `NONE_DETECTED` | `e87fe3d5...` / `02836d8b...` / `1cf0705b...` | `example_2oo3_hpsd.st:64-99`, `reactor_2oo3_trip.st:16-20`, `pump_pressure_relief.st:17-27`, `VOTE2OO3.st:8`, `MEDIAN3.st:8` | Verified `2oo3` TMR safety shutdown, anti-deadhead pump-relief interlock, and median-3 voting |
| **`scy-phy/minicps`** | `MIT` | `master` @ `ebb2d3cf03fdf2823c294684fcf8489c2bca2150` | `examples/swat-s1/{plc1.py:51-106,plc2.py:37-47,plc3.py:37-45,utils.py:49-89,physical_process.py:56-117}`, `real-tags/P1..P6-MainProgram-Tags.CSV` | `SOP-9` `swat-ta` (`d88f1099...`) single-tank vs dual-tank diff; `SOP-10`: `PreFence`, `whiteboxDimva23`, `ICS_Generic_Concealment_Attacks` |
| **`OpenWaterAnalytics/EPANET`** | `MIT` | `dev` @ `57d8bd8ad60e89b57f2a1ac591f05c8e13589866` | `src/hydstatus.c:33-441`, `src/hydsolver.c:115-212`, `src/rules.c:527-571,1219-1337` | `SOP-9` **`dev-PSV_Fix`** (`abc015f6...`) fixes `tankstatus` volume-vs-head limit (`NodeHead[n] >= tank->Hmax`); PR `#954`, `#944`; `SOP-10`: `EPyT`, `epanet-rtx` |
| **`USEPA/WNTR`** | `Revised-BSD` | `main` @ `39e6b34f37d4b2d074f107d822752c989bf108aa` | `wntr/network/controls.py:20-47,212-236,1352-1666` | PR `#582` (`AT` control crash & zero line-search), PR `#577` (decimal hours); 7-level `ControlPriority` |

---

## 3. Verbatim PLC Control Idioms & Exact Law-5 Operator Mappings

### Mechanism (1): Anti-Windup Clamping & Back-Calculation (`FT_PIDWL` / `FT_PIWL` / `fb_PI-Control` / `Control.PID`)

#### Verbatim Real PLC Source Code
From `RWTH-EBC/AixOCAT` (`MIT`, `FT_PIWL.TcPOU:66-85`, also `brOscatLib/oscatBasic/FT_PIWL.st:26-45`):
```iecst
	(* check output for limits *)
	IF Y >= LIM_H THEN
		Y := LIM_H;
		IF ki <> 0.0 THEN
			i := LIM_H - p;
		ELSE
			i := 0.0;
		END_IF;
		LIM := TRUE;
	ELSIF Y <= LIM_L THEN
		Y := LIM_L;
		IF ki <> 0.0 THEN
			i := LIM_L - p;
		ELSE
			i := 0.0;
		END_IF;
		LIM := TRUE;
	ELSE
		LIM := FALSE;
	END_IF;
```
And from `OttoMeister/Siemens-Tia-Portal-PID-Controller` (`WTFPL`, `Source/fb_PI-Control_V18.0.1.scl:39-60`):
```iecst
	IF #PastTime > 0 AND #PastTime < 2.0 THEN
	    #Controller_Response_Integral += #ir_IntegrationGain * (#ir_Setpoint - #ir_Input) * #PastTime;
	END_IF;
	...
	IF #Controller_Response_Proportional + #Controller_Response_Integral > #Upper_limit THEN
	    #Controller_Response_Integral := #Upper_limit - #Controller_Response_Proportional;
	END_IF;
```
And `johannesPettersson80/trust-platform` (`Apache-2.0`, `libraries/control/src/control.st:189-208`, `PIDAntiWindup#Combined`):
```iecst
        SaturatedCandidate := MAX(MIN(NominalOutput, UpperLimit), LowerLimit);
        IF ParametersValue.AntiWindup = PIDAntiWindup#Combined THEN
            SaturationError := NominalOutput - SaturatedCandidate;
            IF IntegralIncrement * SaturationError > LREAL#0.0 THEN
                ConditionalCorrection := MIN(ABS(IntegralIncrement), ABS(SaturationError));
                IF SaturationError > LREAL#0.0 THEN
                    NominalOutput := NominalOutput - ConditionalCorrection;
                ELSE
                    NominalOutput := NominalOutput + ConditionalCorrection;
                END_IF;
            END_IF;
            NominalOutput := NominalOutput
                - MIN(Applied.CycleTime / ParametersValue.TrackingTime, LREAL#1.0)
                    * (NominalOutput - SaturatedCandidate);
```

#### Concrete Internal Defect Discovered & Law-5 Exact Mapping
- **Root-Cause Defect in `SiliQuant` (`Track S167` Delta-2, `s167_es_live_bench.py:1152-1179`):**
  In `T1_SiliQuant_ES_A16_BlockH4_Folded0B_EF`, each weight update computes `u_fixed = ef_res[n] + round(delta_lat * 64)`, proposes `y_cand = _a16_closest(y_cur + u_fixed/64)`, checks the $L_2$ ball cap (`g_norm2 > 5213`), and reverts out-of-bounds 16-blocks (`yc_g = where(oob_m, yo_g, yc_g)`). **However, line `1178` then computes:**
  `ef_res[n] = (u_fixed - realized * ALKASHI_Q).clamp(-127, 127)`
  where `realized = y_new_i8 - y_cur[n] = 0` on every reverted block! Consequently `ef_res[n]` **winds up unchecked against `±127`**, repeatedly pushing `target_f` back outside the `R^2 <= 5213` shell and generating **`4,413,737` OOB reverts** across `196` `Qwen2.5-1.5B` layers (`REPORT.md:88`; `~9.1M/seed` in `0.5B` `T1`, `REPORT.md:92`; `2,045,684` in `ArmC`, `REPORT.md:124`).
- **Typed Law-5 Operator ($\Phi_{\mathrm{AW}}$):**
  Map `(p, i, LIM_L, LIM_H)` onto `(y_cur, ef_res, B_R)` where $\mathcal{B}(R) = \{y \in \mathbb{Z}^{16} : \|y\|_2^2 \le R^2\}$:
  - **Conditional Freeze (`FT_PIDW` / `PIDAntiWindup#Combined`):** Whenever `oob_m` trips and $\langle u_{\mathrm{fixed}}, y_{\mathrm{cur}} \rangle > 0$, freeze outward radial accumulation on that group (accepting only the tangential projection $u_{\mathrm{tan}} = u - \frac{\langle u, y\rangle}{\|y\|_2^2} y$).
  - **Back-Calculation (`FT_PIWL`):** On saturation $\Pi_{\mathcal{B}(R)}$, reset `ef_res` to `u_sat_resid = (y_sat - y_cur)*Q` plus strictly bounded tangential residual `<= T_track`, eliminating radial wall-banging while keeping non-radial optimization active.
  - **SiliSense Mapping (`s115_feedback_autotuner.py:443-446`):** Clamp/freeze `thermal_accum` and `margin_mv_q` (`holosphere_razor_controller.py:1159`) against `SwPowerCap` (`104.5 W`) and `[min_power_cap_w_q, max_margin_mv_q]` identically.
- **Explicit Obstructions:**
  - **`O-AW1` (Coupled 16D Norm vs. 1D Box Bound):** Standard OSCAT `i := LIM_H - p` acts per-scalar; in `A_16` `g=128`, the saturation boundary is a coupled 16D sphere ($\sum_{j=1}^{16} y_j^2 \le R^2$). Scalar coordinate clamping alters update angle, whereas radial-outward projection preserves $\mathfrak{so}(16)$ tangential flow.
  - **`O-AW2` (Fixed-Radix `int8` Quantization):** `Al-Kāshī` `Q=64` EF uses integer arithmetic (`int8`/`int32`), requiring rational `Fraction`/integer tracking instead of continuous `CycleTime / TrackingTime` floats.

---

### Mechanism (2): Override / Min-Max Auctioneering with Tracking (`Selector Control`)

#### Verbatim Real PLC Source Code
From `johannesPettersson80/trust-platform` (`Apache-2.0`, `examples/control/09-industrial-control-structures/55-override-control/src/Main.st:20-26, 94-115`):
```iecst
FUNCTION LowSelect : LREAL
VAR_INPUT
    NormalPct : LREAL;
    LimitPct : LREAL;
END_VAR
LowSelect := MIN(NormalPct, LimitPct);
END_FUNCTION
...
VesselInput.Mode := PIDMode#Auto;
JacketInput.Mode := PIDMode#Auto;
IF Tracking THEN
    IF JacketSelected THEN
        VesselInput.Mode := PIDMode#Track;
    ELSE
        JacketInput.Mode := PIDMode#Track;
    END_IF;
END_IF;
VesselInput.TrackingOutput := HeaterPct;
...
JacketInput.TrackingOutput := HeaterPct;
...
HeaterPct := LIMIT(LREAL#0.0, LowSelect(NormalPct := VesselRequestPct, LimitPct := JacketRequestPct), LREAL#100.0);
JacketSelected := JacketRequestPct < VesselRequestPct;
```
And `OpenPLC_v3` (`GPL-3.0`, `webserver/lib/pid_st.txt:29-31`):
```iecst
   (*** Adjust ITERM so that XOUT := X0 when AUTO = 0 ***)
   ITERM (RUN := AUTO, R1 := NOT AUTO, XIN := ERROR,
          X0 := TR * (X0 - ERROR), CYCLE := CYCLE) ;
```
With priority arbitration counterpart in `EPANET` (`MIT`, `src/rules.c:1242-1246`: `if (net->Rule[i].priority > net->Rule[i1].priority)`) and `WNTR` (`Revised-BSD`, `wntr/network/controls.py:20-47, 212-236`: 7-level `ControlPriority`).

#### Exact Law-5 Mapping
- **Shared Actuator Sharing:** One silicon actuator $u_t$ (GPU SM clock/power cap $P_{\mathrm{cap}, t}$ or `margin_mv_q` or quantization bit-width / speculative draft length $k$) is shared between:
  1. **Throughput Loop ($\mathcal{L}_{\mathrm{thru}}$):** `SiliSense` `H15c` / `PrecursorThrottleGovernor` maximizing `tok/s` / minimizing EDP.
  2. **Hard Safety Protection Loop ($\mathcal{L}_{\mathrm{safe}}$):** `Track S118` `30 kHz` SECDED BER / `V_min` margin / `SwPowerCap` ceiling (`104.5 W` / `108 W`).
- **Typed Operator ($\Phi_{\mathrm{OVR}}$):**
  $$u_t = \operatorname{LowSelect}(u^{\mathrm{thru}}_t, u^{\mathrm{safe}}_t) = \min(u^{\mathrm{thru}}_t, u^{\mathrm{safe}}_t), \qquad \text{inactive loop } \ell^* \leftarrow \operatorname{Track}(u_t).$$
  Dual high-select $\max(m^{\mathrm{thru}}_t, m^{\mathrm{safe}}_t)$ governs voltage margin `margin_mv_q`. Because the unselected loop tracks the *actually applied* $u_t$ (`PIDMode#Track`), handoff when SECDED/thermal pressure clears is **bumpless** (`|u_t - u_{t-1}| \le \Delta_{\max}`), avoiding the overshoot surge documented in `55-override-control` when `Tracking := FALSE`.
- **Explicit Obstruction (`O-OV1`):** `Track S118`'s `TIER2_DED_ROLLBACK_LATCH64` (`holosphere_razor_controller.py:1227`) triggers a **non-linear discrete state rollback** (`Weft 16 B` $\Pi_{t_0}$) upon uncorrectable `DED` errors; discrete rollback intentionally breaks continuous bumplessness on fault entry (`fail-closed`), while tracked auctioneering governs continuous power/clock throttling and recovery release.

---

### Mechanism (3): Deadband Hysteresis (`HYST`) & Slew-Rate Limiting (`FT_RMP` / `SRAMP`)

#### Verbatim Real PLC Source Code
From `RWTH-EBC/AixOCAT` (`MIT`, `HYST.TcPOU:28-37`, `HYST_2.st:3-12`, `FT_RMP.TcPOU:44-55`, `_RMP_NEXT.TcPOU:45-67`, `ACTUATOR_PUMP.TcPOU:59-68`):
```iecst
(* HYST.TcPOU — asymmetric ON/OFF hysteresis + WIN inside-band indicator *)
IF ON >= OFF THEN
	IF IN < OFF THEN Q := FALSE; WIN := FALSE;
	ELSIF IN > ON THEN Q := TRUE; WIN := FALSE;
	ELSE WIN := TRUE;
	END_IF;
```
```iecst
(* FT_RMP.TcPOU — asymmetric rise/fall slew-rate limiter (KR, KF units/sec) *)
IF NOT rmp THEN
	out := in; busy := FALSE;
ELSIF out > in THEN
	out := out - TIME_TO_REAL(tx) * 0.001 * KF;
	out := MAX(in, out);
ELSIF out < in THEN
	out := out + TIME_TO_REAL(tx) * 0.001 * KR;
	out := MIN(in, out);
END_IF;
```
```iecst
(* ACTUATOR_PUMP.TcPOU — dwell-time anti-chatter timers MIN_ONTIME / MIN_OFFTIME *)
ELSIF in AND NOT pump AND tx - last_change >= min_offtime THEN
	last_change := tx; pump := TRUE;
ELSIF pump AND NOT in AND NOT manual AND tx - last_change >= min_ontime THEN
	last_change := tx; pump := FALSE;
```
And multi-stage tank hysteresis + emergency interlock in `scy-phy/minicps` (`MIT`, `examples/swat-s1/plc1.py:59-78`):
```python
if lit101 >= LIT_101_M['H']:       # 0.800 m -> close inflow MV101
    self.set(MV101, 0)
elif lit101 <= LIT_101_M['LL']:    # 0.250 m -> emergency close pump P101 (anti-dry-run)
    self.set(P101, 0)
elif lit101 <= LIT_101_M['L']:     # 0.500 m -> open inflow MV101
    self.set(MV101, 1)
```
And `EPANET` (`MIT`, `src/hydstatus.c:189-199`, `src/hydsolver.c:152-158`): `Htol`/`Qtol` deadband + `RelaxFactor = 0.6` damping when `*relerr <= hyd->DampLimit`.

#### Exact Law-5 Mappings
1. **Hysteresis & Minimum Dwell (`HYST_2` + `ACTUATOR_PUMP`) $\to$ MoE Expert Routing & `EXP-Q61b` Speculative Draft Length $k$:**
   Switching draft depth $k \in \{2, 4, 6\}$ or MoE expert choice on noisy instantaneous acceptance rate $\hat{\alpha}_t$ causes rapid chatter and KV/L1 cache thrashing. Applying `HYST_2(VAL, HYS)` + `MIN_ONTIME` dwell window creates an exact hysteresis gap $\Delta\alpha = \mathrm{HYS} > 0$, eliminating oscillatory switches while keeping `WIN = TRUE` inside the deadband.
2. **Asymmetric Slew-Rate Limiter (`FT_RMP` `KR/KF` + `_RMP_NEXT` lockout `TL` + `SRAMP` braking) $\to$ `EXP-Q62` Coupled Pilot-Valve Kirchhoff $L\,\mathrm{d}i/\mathrm{d}t$ Water Hammer:**
   In `EXP-Q62` (`DOSSIER_FLOW_CONTROL.md §2.0`), $k$-branch fan-out draws simultaneous charge $I_{\mathrm{fanout}}(t) = \sum_{j=1}^k C_j \frac{\mathrm{d}V_j}{\mathrm{d}t}$, causing Joukowsky rail droop $|\Delta V_{\mathrm{droop}}| = L_{\mathrm{rail}} |\mathrm{d}I/\mathrm{d}t|$. Enforcing `FT_RMP` with calibrated up-slew $K_R \le \frac{\Delta V_{\max}}{L_{\mathrm{rail}}}$ (and `_RMP_NEXT` direction-reversal lockout `TL`) provably bounds $|\mathrm{d}I/\mathrm{d}t|$ below the `V_min` setup-time cliff while allowing rapid `KF` shed on thermal/BER faults!
- **Explicit Obstruction (`O-HS1`):** Slew-limiting adds ramp delay $\tau_{\mathrm{ramp}} = \Delta u / K_R$ and hysteresis adds deadband bias $\le \mathrm{HYS}/2$; therefore hard fault trips (`ded_delta > 0`, `lit101 <= LL`) MUST set `rmp := FALSE` (instantaneous bypass) rather than ramping through a fault!

---

### Mechanism (4): Deterministic Scan Cycle (`Read-All -> Compute -> Commit-All` + Deadman Watchdog + `2oo3` TMR Voting)

#### Verbatim Real PLC Source Code
From `thiagoralves/OpenPLC_v3` (`GPL-3.0`, `webserver/core/main.cpp:182-210, 223`):
```cpp
        updateBuffersIn(); //read input image
        pthread_mutex_lock(&bufferLock); //lock mutex
        updateBuffersIn_MB(); //update input image table with data from slave devices
        handleSpecialFunctions();
        config_run__(__tick++); // execute plc program logic
        updateBuffersOut_MB(); //update slave devices with data from the output image table
        pthread_mutex_unlock(&bufferLock); //unlock mutex
        updateBuffersOut(); //write output image
        ...
        sleep_until(&timer_start, common_ticktime__);
```
From `beremiz/beremiz` (`GPL-3.0`, `targets/Linux/plc_Linux_main.c:178-236` & `targets/plc_ios_main_head.c:123-192`):
```c
        if(periods > 1) {
            struct timespec earliest_possible_time = plc_end_time;
            inc_timespec(&earliest_possible_time, MIN_IDLE_TIME_NS);
            while(timespec_gt(earliest_possible_time, next_cycle_time)){
                periods += 1;
                inc_timespec(&next_cycle_time, period_ns);
            }
            _LogWarning("PLC execution time is longer than requested PLC cyclic task interval. %d cycles skipped\n", periods);
        }
```
From `johannesPettersson80/trust-platform` (`Apache-2.0`, `crates/trust-runtime-core/src/{cycle.rs:12-44, watchdog.rs:13-22}`):
`CyclePhase::{BeforeInputSample -> TaskStart -> BeforeOutputSample -> AfterOutputSample -> CycleEnd}` + `WatchdogAction::{Halt, SafeHalt, Restart}`.
And `2oo3` TMR voting from `RWTH-EBC/AixOCAT` (`SEL2_OF_3.TcPOU:35-63`) & `iburres/otforge` (`example_2oo3_hpsd.st:64-99`) & `OpenUnit` (`MEDIAN3.st:8`):
```iecst
D12 := ABS(IN1-IN2) <= D; D23 := ABS(IN2-IN3) <= D; D31 := ABS(IN3-IN1) <= D;
IF (D12 AND D23) OR (D12 AND D31) OR (D23 AND D31) THEN
	Y := (IN1 + IN2 + IN3) * 0.333333333333; E := FALSE; W := 0;
ELSIF D12 THEN Y := (In1 + IN2) * 0.5; E := FALSE; W := 3;
...
ELSE E := TRUE; W := 4; (* fail-closed hold last valid Y *)
END_IF;
```

#### Exact Law-5 Mappings
1. **`HoloSphere-Razor` `30 kHz` Kernels (`Track S118`):** Each `N=256`-token epoch (`holosphere_razor_controller.py:1215-1288`) maps 1-to-1 to the PLC scan cycle: **Read-All** (`RazorCanary64` + `SiliSenseHealthSnapshotQ` latched atomically) $\to$ **Compute** (pure-$\mathbb{Q}$ state update, zero mid-scan side effects) $\to$ **Commit-All** (atomic `Weft 16 B` $\Pi_{t_0}$ commit or `TIER2_DED_ROLLBACK_LATCH64`), guarded by a deadline overrun watchdog (`WatchdogAction::SafeHalt` when $\tau_{\mathrm{cycle}} > T_{\mathrm{budget}}$).
2. **`aletheia` Multi-Family `SOP-11` Voting:** `SEL2_OF_3` / `VOTE2OO3` / `MEDIAN3` maps directly onto 3-family cross-continent verification (e.g., Qwen / Claude / Mistral-Grok-DeepSeek). Single-family disagreement sets warning `W in {1,2,3}` using the agreeing pair; 3-way disagreement sets `E=TRUE, W=4` (fail-closed `UNDETERMINABLE`).
3. **`SOP-21` Kaizen Fail-Closed Rollback:** Mirrors `beremiz` `plc_ios_main_head.c` atomic cycle-boundary `swap_pending` + `execute_save_ops` + `trust-platform` `SafeHalt`: Kaizen mutations execute in shadow state and commit only at validated cycle boundaries, reverting on any invariant/watchdog fault.
- **Explicit Obstruction (`O-SC1`):** `Read-All -> Compute -> Commit-All` enforces synchronous barrier latency $\ge 1$ scan period; `2oo3` TMR defeats single-sensor faults **only under independent channels** — common-mode monoculture breaks `2oo3` identically to shared-cause hardware failure (`SOP-11` anti-monoculture mandate).

---

## 4. Preregistered Stage-1 Velocity-Engine Kill Gates (`EXP-Q64a..b`, `< 10 min`)

1. **`EXP-Q64a` (`< 10 min`, `SiliQuant` Anti-Windup + `HYST` + Bumpless Override):**
   - **Test:** Replay/evaluate `SiliQuant` `Al-Kāshī` `Q=64` EF under `A_16^8` $R^2$ bounds (`651` / `5213`), MoE / `EXP-Q61b` noisy `draft_k` switching, and `EXP-Q62a` backpressure + override tracking (`< 0.2 s` CPU differential precheck + Stage-1 probe).
   - **Kill Gate:** `KILL` unless **(a)** `FT_PIWL`/tangential anti-windup cuts repeated OOB reverts by **`>= 80%`** vs. `s167_es_live_bench.py:1178` with `0` SECDED/OOB commits and preserved/improved task reward, **(b)** `HYST` + `MIN_ONTIME` cuts `draft_k`/route chatter switches by **`>= 75%`** at matched throughput, AND **(c)** tracked `LowSelect` override eliminates takeover jump spike vs. untracked control.
2. **`EXP-Q64b` (`< 10 min` CPU-only, `SiliSense`/`HoloSphere-Razor` Scan Cycle + Auctioneer + `FT_RMP` + `2oo3`):**
   - **Test:** Exact pure-$\mathbb{Q}$ (`Fraction`) 3-loop closed simulation uniting `OpenPLC`/`Beremiz` `Read-All -> Compute -> Commit-All` + `WatchdogAction::SafeHalt`, `trust-platform` `OverrideLoop` (`LowSelect` + `PIDMode#Track`), `FT_RMP` slew limiter on $k$-way fan-out $L\,\mathrm{d}i/\mathrm{d}t$ droop, and `SEL2_OF_3` / `2oo3` voting against `Track S118`/`S115` anomalies.
   - **Kill Gate:** `KILL` unless **(a)** tracked auctioneer maintains `0` `V_min`/BER violations with bumpless release step `<= 1` unit vs. untracked overshoot, **(b)** `FT_RMP` caps $k$-fanout Joukowsky droop `< V_min_margin` while executing instantaneous `rmp := FALSE` bypass on injected `DED` fault, **(c)** `SEL2_OF_3` isolates `1/3` corrupted channel and fails closed (`W=4`) on `3`-way divergence, AND **(d)** `3x -I` bit-identical + `aletheia audit-check --safety-scan PASS`.
