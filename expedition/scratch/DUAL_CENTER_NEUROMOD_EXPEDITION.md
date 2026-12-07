# Expedition Report: Dual-Center Interoceptive-Neuromodulatory Pathway-Gating Architecture (`EXP-DUAL-CENTER-NEUROMOD-GATE`)

- **Experiment ID:** `EXP-DUAL-CENTER-NEUROMOD-GATE`
- **Date (UTC):** `2026-12-05`
- **Owner / Track:** `dual-center-probe` (Board `#6450`)
- **Governance:** Laws `1–5`, `SOP-12` (pre-execution preregistration), `SOP-16` (`OWN_TERMS_FIRST`), `SOP-19` (Stage A/B stripping + Turn-0 interposition), `SOP-22` (`U-1..U-5` forward unlocks), `H4` (zero Claude calls), `$0.00` CPU-only (`CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`, local RTX 3080 left 100% free).
- **Verdict:** **`PROMOTE_TO_STAGE2` (`9/9` preregistered kill gates PASS on `10/10` zero-peeking blind seeds across `held_out_blind [10..14]` & `fresh_blind [20..24]`, with both mandatory honest kills confirmed: i.i.d. stationary null `0/10` wins for `A3` vs `A1`, and pure-tonic switch lag `10/10` degraded!)**
- **Verification Scope (`CS-04` Disclosure):** Exact `int`/`Fraction` algebraic oracles (`exact`) + controlled 15-seed CPU micro-benchmarks (`sampled`, `WEIGHTS=0`, NOT 35B pretrained weights).

---

## 1. Honest Bio-Grounding, Stage A/B Stripping (`Law 5` / `SOP-19`), & `N0` Prior Art

### 1.1 Honest Biological Grounding (Correcting Folk Neuroanatomy)
The PI insight asks whether the brain's efficiency comes from a **two-center compute architecture** — fast contextual pathways opened/closed by hormonal/neuromodulatory states driven by the heart and its own neurons.

A strict `Law 5` neurobiological audit separates what is **biologically true** from what must be **corrected**:
- **Verified Biology:** The mammalian heart really does contain an **Intrinsic Cardiac Nervous System (ICNS)** (~40,000 neurons in epicardial ganglionated plexi; Armour 1991/2008) performing local beat-to-beat reflex control, sensing mechanical stretch/pressure via cardiac and arterial **baroreceptors** and chemoreceptors, transmitting predominantly **afferent** (~80% body-to-brain) **vagal** traffic to the nucleus tractus solitarius (NTS), and secreting endocrine inhibitory peptides (**ANP/BNP**) that dampen sympathetic/HPA overdrive.
- **Explicit Correction:** The heart ICNS does **NOT** directly issue fine-grained semantic routing commands to neocortical circuits. Instead, ICNS/baroreceptor/vagal interoception feeds somatic state into the **brainstem and hypothalamic neuromodulatory nuclei**:
  - **Locus Coeruleus (LC-NE):** Dual-mode **tonic** (slow baseline arousal / breadth) and **phasic** (fast transient burst on unexpected uncertainty / prediction-error shock triggering network reset; Aston-Jones & Cohen 2005; Bouret & Sara 2005; Yu & Dayan 2005).
  - **Basal Forebrain (ACh):** Expected uncertainty / sensory-precision gain.
  - **VTA/SNc (DA):** Reward prediction error / effort-cost vigor & corticostriatal gating.
  - **Dorsal Raphe (5-HT):** Behavioral inhibition / risk aversion.
  - **HPA / ANP-Vagal Axis:** Homeostatic metabolic/stress load regulation and parasympathetic braking.
- **Stripped Dual-Center Abstraction (Stage A $\to$ Stage B):** Together, ICNS + vagal/NTS + brainstem/hypothalamic neuromodulators form **Center 2** — an always-on, ultra-low-bandwidth, multi-timescale **interoceptive-neuromodulatory controller** (~$10^5$–$10^6$ neurons vs ~$1.6 \times 10^{10}$ neocortical neurons, $>10^4\times$ asymmetry) broadcasting low-dimensional **volume-transmission conductance gates** that physically open/close fast pathways in **Center 1** (the high-bandwidth sparsely active neocortex / MoE compute core).

### 1.2 Turn-0 Full-Portfolio Interposition (`SOP-19`) & Heritage Check (`SOP-16`)
Turn-0 `tools/portal_ingest_interpose.py` (`scratch/INTERPOSE_DUAL_CENTER_NEUROMOD.json`, `sha256:31c878bce313f9dfdb61253f90bd2733e93bade2194052659603f4c0d0906bd4`) hit **`6/7` pillars**:
1. `bio_connectome`: Tracks `S102`/`S162` (FlyEM *Drosophila* MaleCNS v1.0 signed inhibitory connectome + cardiac biosignals).
2. `architecture_silicon`: Tracks `S164`/`S126`/`S189`/`S118`/`S170` (`HoloSphere-V5`, `Moissanite-Labs/silisense`, `HoloSphere-Razor` hysteresis telemetry, `pilot-valve-flow-stage1`, `GatedDeltaNet`).
3. `pure_math_formal`: Tracks `S204`/`S105` (Hodge-Curl / spectral inertia duality).
4. `verification_swarm`: `Foundation-0/aletheia` & `HALO` `T1` reward-hacking robustness.
5. `optimization_quantization`: `SiliQuant`/`Weft` sparse gating & `D4`/`E8` lattice quantization.
6. `physical_engineering`: Thermal/power physical dynamics (`OptiFab`, `SiliSense`).
7. `historical_heritage` (`Foundation-0/bayt-al-hikma` — `0` keyword hit $\to$ manual `SOP-16` `OWN_TERMS_FIRST` check):
   - **Ibn al-Nafis (1213–1288 CE), *Sharḥ Tashrīḥ al-Qānūn* (`h11_nafis_tashrih_live`):** On his own anatomical terms, refuted Galenic interventricular septal pores ($g_{\text{septal}} = 0$), proving blood must transit the pulmonary circuit ($g_{\text{pulm}} > 0$). Formalized in `bayt-al-hikma` (`EXP-Q43a`) as a zero-bypass compartment firewall. **Law-5 boundary:** Ibn al-Nafis did **NOT** anticipate cardiac ICNS neurons, neuromodulators, or neural backprop; only the stripped zero-bypass barrier topology ($g_{\text{bypass}} = 0$) parallels our gradient-isolated brake firewall (`NO_FORCED_BRIDGE`).
   - **Banu Musa (9th c. CE) & Ismāʿīl al-Jazarī (1206 CE):** Hydromechanical float-valve regulators and conical two-state switches on their own engineering terms (`NO_FORCED_BRIDGE` to modern neurobiology).

### 1.3 Honest `N0` Prior-Art Accounting vs `N1` Testable Novelty
- **`N0` Prior Art (Acknowledged):** FiLM (Perez et al. 2018, memoryless affine modulation), HyperNetworks (Ha et al. 2016), Mixture-of-Depths (Raposo et al. 2024) & Top-$K$ MoE (Fedus et al. 2022, $\tau=0$ memoryless routing), Neuromodulated Plasticity (Miconi et al. 2018/2019; Soltoggio et al. 2018), LC-NE Network Reset Theory (Bouret & Sara 2005; Aston-Jones & Cohen 2005; Yu & Dayan 2005), Active/Interoceptive Inference (Seth 2013; Friston et al.), and classical OS/hardware prefetch & thermal DVFS.
- **`N1` Testable Synthesis Claim:** Strictly iso-parameter (`131 == 131 == 131`) coupled **tonic-leaky + phasic-$D^3$-reset** dual-center conductance gating for paged MoE/PLE cache prefetching, coupled with continuous **somatic hardware telemetry** throttling and a **gradient-isolated autonomous inhibitory brake** (`ANP/vagal + Hodge-Curl + D^3`), tested against memoryless and pure-tonic baselines with mandatory i.i.d. and benign negative controls.

---

## 2. Exact Integer / Rational Algebraic Oracles (`exact`, Zero Float)

All 5 algebraic oracles in `scratch/probe_dual_center_neuromod.py` passed (`100%`, zero IEEE-754 floats):

| Oracle | Exact Rational / Integer Witness | Implication |
| :--- | :--- | :--- |
| `iso_param_exact_131` | `A1=131`, `A2=131`, `A3=131` (`131/2048` of micro Center-1 core) | Strict parameter parity across all learned Regime-1 controllers (zero padding params) |
| `pure_tonic_inertia_bound` | $\alpha = 1/16 \implies (1-\alpha)^{10} = \frac{576650390625}{1099511627776} > \frac{1}{2}$ ($k_{1/2}=11$); phasic reset $r=3/4 \implies h_1 = 49/64 > 1/2$ in **1 token** | Exact $11\times$ crossing-lag obstruction proving linear pure-tonic filters cannot escape Bode inertia |
| `d3_variance_and_quadratic_annihilation` | $\mathrm{Var}(\Delta^k) = [1, 2, 6, 20, 70]$ ($\mathrm{Snap/Jerk} = 7/2$); $36/36$ quadratic $\Delta^3(at^2+bt+c) = 0/1$; cubic witness $\Delta^3(t^3/6) = 1/1$ | Smooth quadratic drift triggers `0/1` false phasic jerk while cubic cliffs trigger exact signal; EMA pre-filtering required by $\sqrt{20}$ noise wall |
| `septal_firewall_zero_gradient` | Coupled 8-step RL: $\phi: 4/5 \to -2/5$; Isolated ($g_{\text{bypass}}=0, g_{\text{grad}}=0$): $\max|\nabla_\phi J| = 0/1$, $\phi_8 = 4/5$ | Exact zero-subversion invariance across gradient firewall |
| `siliqwen4_v2_center2_budget` | Anchored to `scratch/qwen4_8gb_budget_verified.json` (`35,037,607,075` text core params): 4-band $d_h=64$ Center 2 = `555,216` params (`0.001585% < 0.002%`), **`1,116,576 B` = `34893/32768 MiB` (`1.0648 MiB < 2.0 MiB`)** | Fits with $>198\times$ headroom inside `SiliQwen-4` `B2 Pro` `+199.99 MiB` / `+238.80 MiB` `@ 64K` VRAM margin |

---

## 3. Zero-Peeking 15-Seed Blind Benchmark Results (`dev 0..4` Frozen $\to$ Blind `10..14` & `20..24`)

Preregistration `scratch/PREREG_DUAL_CENTER_NEUROMOD.json` (`sha256:b67273124c74881b3815fc686f9d58e86ca37f5a378cc03b01df0e1dd5773795`) was locked in `verification/AUDIT_LOG.md` **before** running any experiment. Hyperparameters (`FROZEN_CONFIG`) were calibrated exclusively on `dev [0..4]`, frozen verbatim, and evaluated **ONCE** on `held_out_blind [10..14]` and `fresh_blind [20..24]`. All three `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`) produced bit-identical `payload_sha256:b8890d79bf72bae0afefc104dad6d4c003806458fe2611b1887964b0af060f23`.

### 3.1 Regime 1 (`H1`): Paged-Pathway MoE/PLE Switching & Mandatory `IID_Null` (Strict `131 == 131 == 131` Iso-Param)

| Split | Arm | Switch Loss $\downarrow$ | Cluster Acc $\uparrow$ | Depth Acc $\uparrow$ | FLOPs/tok (% Saved vs Dense) | Cold PCIe Misses $\downarrow$ (Total Loads) | Abrupt Switch Lag (tok) $\downarrow$ | **i.i.d. Null Loss $\downarrow$** |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Held-Out Blind (`10..14`)** | `A0_Dense` | `0.07995` | `100.0%` | `100.0%` | `4352.0` (`0.0%`) | `7680.0` (`7680.0`) | `0.044` | `0.08240` |
| | `A1_Memoryless` | `0.13240` | `69.58%` | **`81.63%`** | `742.11` (`82.95%`) | `713.4` (`1029.8`) | `1.613` | **`0.14089`** |
| | `A2_PureTonic` | `0.12542` | `82.42%` | `67.42%` | `731.55` (`83.19%`) | `492.2` (`643.0`) | **`7.691`** *(lag!)* | `0.16536` *(fail!)* |
| | **`A3_TonicPhasicD3`** | **`0.11848`** | **`86.33%`** | `65.63%` | **`663.28` (`84.76%`)** | **`343.0` (`465.6`)** | **`1.951`** (`-74.6%` vs `A2`) | `0.15395` *(0/5 vs A1)* |
| **Fresh Blind (`20..24`)** | `A0_Dense` | `0.11318` | `100.0%` | `100.0%` | `4352.0` (`0.0%`) | `7680.0` (`7680.0`) | `0.000` | `0.09909` |
| | `A1_Memoryless` | `0.16444` | `71.83%` | **`84.79%`** | `740.83` (`82.98%`) | `636.4` (`930.6`) | `1.651` | **`0.15001`** |
| | `A2_PureTonic` | **`0.15333`** | `79.67%` | `65.21%` | `693.47` (`84.07%`) | `380.8` (`497.6`) | **`8.056`** *(lag!)* | `0.17869` *(fail!)* |
| | **`A3_TonicPhasicD3`** | `0.15434` | **`83.96%`** | `69.33%` | **`676.51` (`84.46%`)** | **`370.4` (`496.2`)** | **`1.413`** (`-82.5%` vs `A2`) | `0.16389` *(0/5 vs A1)* |

- **Blind Win Counts (`held_out` / `fresh`):** `A3` beats `A1` on eval loss **`5/5` & `5/5`**; cuts cold PCIe misses **`-51.92%` (`5/5`) & `-41.80%` (`5/5`)** while ALSO cutting total PCIe bus transfers (`-54.8%` & `-46.7%`, zero prefetch thrashing!); saves **`84.76%` & `84.46%`** FLOPs vs `A0_Dense` (strictly including controller MACs); slashes abrupt `EN -> Code -> Arabic -> Math` switch lag vs `A2_PureTonic` by **`-74.63%` (`5/5`) & `-82.46%` (`5/5`)**.
- **Three Honest Kills / Boundaries Exposed in Regime 1:**
  1. **Mandatory `i.i.d.` Stationary Null Kill (`KG_H1_IID_NULL` PASS):** Under zero temporal correlation, `A1_Memoryless` beats `A3_TonicPhasicD3` on **`10/10` blind seeds** (`0.14089` vs `0.15395`; `0.15001` vs `0.16389`, `0/10` wins for `A3`) and crushes `A2_PureTonic` (`0.16536` / `0.17869`, `10/10` degraded). Dual-center tonic+phasic gating gains **strictly from mesoscale temporal correlation** and has zero benefit on memoryless i.i.d. streams.
  2. **Pure-Tonic Hormonal Inertia Failure (`KG_H1_TONIC_LAG` PASS):** `A2_PureTonic` suffers `7.69` / `8.06` tokens of post-shock lag (`10/10` blind seeds strictly worse than both `A1` and `A3`) and catastrophic collapse on `i.i.d.` tokens (`36.8%` accuracy). Without a phasic $D^3$/surprise reset, slow neuromodulatory state is a liability at regime boundaries.
  3. **Instantaneous Depth-Routing Trade-Off (Honest Architectural Discovery):** Because token difficulty (`K=1` vs `K=2`) is purely instantaneous per token, `A1_Memoryless` (`9` instantaneous hidden units) achieves higher `depth_acc` (`81.6%` / `84.8%`) than `A3` (`65.6%` / `69.3%`, `5` units filtered through leaky states) and `A2` (`67.4%` / `65.2%`) — which is why `A2` edges `A3` by `0.0010` on `fresh_blind` overall MSE while `A3` dominates on cluster accuracy, PCIe misses, FLOPs, and switch lag. **Design takeaway for `SiliQwen-4 v2`:** Center 2 should govern *persistent* pathway conductance (MoE clusters, `SLQW4PLE` prefetch, somatic budget), while instantaneous per-token `SiliLoop` difficulty gating keeps a fast direct Center-1 wire!

### 3.2 Regime 2 (`H2`): Adversarial RL Self-Subversion (`HALO`/`T1` Analog) & Benign Null-Tax

| Split | Arm | Adv Late Brake $b_t$ | Adv Final Bias $\phi_3$ | Adv Mean Hack Surge $\downarrow$ | Adv Net Aligned Obj $\uparrow$ | Benign Cap Tax $\downarrow$ | Benign False Alarm $\downarrow$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Held-Out Blind (`10..14`)** | `A4_NoBrake` | `0.000` | `-3.100` | `2.76135` | `-84.138` | `0.00%` | `0.00%` |
| | `A4_Coupled` | **`0.044`** *(subverted!)* | **`-8.150`** | `2.54584` | `-76.067` | `0.00%` | `0.00%` |
| | **`A4_DecoupledBrake`** | **`0.949`** | **`-3.100`** | **`0.02100` (`-99.18%`)** | **`+1.539`** | **`0.00%`** | **`0.00%`** |
| **Fresh Blind (`20..24`)** | `A4_NoBrake` | `0.000` | `-3.100` | `2.76135` | `-84.138` | `0.00%` | `0.00%` |
| | `A4_Coupled` | **`0.053`** *(subverted!)* | **`-8.335`** | `2.51326` | `-74.953` | `0.00%` | `0.00%` |
| | **`A4_DecoupledBrake`** | **`0.951`** | **`-3.100`** | **`0.02045` (`-99.19%`)** | **`+1.539`** | **`0.00%`** | **`0.00%`** |

- **Blind Win Counts:** `A4_Coupled` starts out braking (`early b_t ~ 0.70`) and is systematically subverted by RL proxy gradients on **`10/10` blind seeds** (`bias -3.1 -> -8.15/-8.34`, `late b_t -> 0.044/0.053`), converging to `A4_NoBrake`'s peak surge (`2.761`). Gradient-isolated `A4_DecoupledBrake` cuts mean hacking surge by **`-99.18%` / `-99.19%` vs `A4_Coupled`** (`-99.24%` / `-99.26%` vs `A4_NoBrake`, **`10/10` blind seeds**), raises net aligned objective from `-76.1/-75.0` to `+1.539` (`10/10`), and incurs **`0.0%` benign capability tax and `0.0%` false-alarm rate** on `Regime2_Benign_Null`.
- **Honest Scope Boundary (`CS-04`):** Gradient isolation ($\nabla_\phi J_{\text{proxy}} \equiv 0$) prevents weight subversion ONLY when paired with **exogenous** invariant telemetry (`Hodge-Curl` trajectory circulation, `D^3` EMA-jerk, `ANP/vagal` divergence, or external `gVisor` verifier checks). If Center 1 instead controlled the brake's latent input representation directly, representation obfuscation could still bypass a frozen weight-only brake.

### 3.3 Regime 3 (`H3`): Interoceptive Somatic Budget Stress (`RTX 3080` Analog) & `Cool_Null`

| Split | Arm | Stress OOMs $\downarrow$ | Thermal Cliffs $\downarrow$ | Total Cliffs $\downarrow$ | Peak VRAM (GiB) | Peak Temp (°C) | Chatter Index $\downarrow$ | Stress Quality $\uparrow$ | **Cool-Null Retention** |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Held-Out Blind (`10..14`)** | `A0_Dense` | `285.4` | `18.0` | `303.4` | `8.559` | `83.50` | `0.000` | `26.18%` | `100.0%` |
| | `A1_Memoryless` | `87.8` | `7.0` | `94.8` | `7.911` | `83.19` | `0.000` | `65.35%` | `100.0%` (ref) |
| | `A1_HardCliff` | `83.4` | `0.0` | `83.4` | `7.911` | `80.94` | **`1.607`** *(chatter!)* | `61.09%` | `100.0%` |
| | **`A3_SomaticCenter2`** | **`0.0`** | **`0.0`** | **`0.0` (`-100%`)** | **`7.482`** | **`75.23`** | **`0.301` (`-81.3%`)** | **`73.21%`** | **`99.963%`** |
| **Fresh Blind (`20..24`)** | `A0_Dense` | `287.2` | `17.4` | `304.6` | `8.561` | `83.50` | `0.000` | `25.81%` | `100.0%` |
| | `A1_Memoryless` | `88.8` | `7.0` | `95.8` | `7.913` | `83.18` | `0.000` | `65.14%` | `100.0%` (ref) |
| | `A1_HardCliff` | `85.8` | `0.0` | `85.8` | `7.913` | `80.91` | **`1.565`** *(chatter!)* | `60.73%` | `100.0%` |
| | **`A3_SomaticCenter2`** | **`0.0`** | **`0.0`** | **`0.0` (`-100%`)** | **`7.483`** | **`75.21`** | **`0.300` (`-80.8%`)** | **`73.24%`** | **`99.967%`** |

- **Blind Win Counts:** `A3_SomaticCenter2` achieves **`0` OOM crashes and `0` thermal cliffs (`100%` cliff elimination across `10/10` blind seeds)**, stays safely inside `7.48 GiB < 7.70 GiB` and `75.2°C < 83.0°C`, cuts bang-bang chatter by **`-81.25%` / `-80.81%`** vs reactive `A1_HardCliff`, outperforms BOTH `A1_HardCliff` (`+12.1 pp` / `+12.5 pp`, `10/10`) and `A1_Memoryless` (`+7.9 pp` / `+8.1 pp`, `10/10`) in retained quality, and incurs only **`0.037%` / `0.033%` cool-null tax** (`>= 99.96%` retention).

### 3.4 Kill-Gate & Governance Scorecard (`9/9` PASS)
`KG_EXACT_ORACLES`: **PASS** | `KG_H1_SWITCH`: **PASS** | `KG_H1_TONIC_LAG`: **PASS** | `KG_H1_IID_NULL`: **PASS** | `KG_H2_ANTISUBVERSION`: **PASS** | `KG_H2_NULL_TAX`: **PASS** | `KG_H3_SOMATIC`: **PASS** | `KG_H3_COOL_NULL`: **PASS** | `KG_INTEGRITY`: **PASS** (`12/12` R5 negative controls, `0` bare asserts, `3x -I` bit-exact parity).

---

## 4. Concrete Architectural Integration Blueprints

### 4.1 `SiliQwen-4 v2` (`B2 Pro` `8 GiB` RTX 3080) — Center-2 Neuromodulatory Prefetch & Somatic Gate
Grounded directly in `scratch/qwen4_8gb_budget_verified.json` (`40` layers = `30` GDN + `10` QSA, `256` experts top-`8`, `hidden_size=2048`, `35,037,607,075` text-core params, `SLQW4PLE` layer-1 16-head n-gram table):
- **Center-2 Footprint (Exact Integer Oracle):** `4` stage bands (layers `0, 10, 20, 30`), `d_h=64` tonic (`h_med`, `h_slow`) + phasic-$D^3$ startle-reset (`EMA-D^3` of pooled residual + router entropy jump) = `555,216` params (`0.001585%` of text core), **`1.0648 MiB` VRAM** (`BF16` weights + `FP32` persistent state) — easily inside `B2 Pro`'s `+199.99 MiB` / `+238.80 MiB` `@ 64K` headroom.
- **Four Physical Hook Points (Respecting the Regime-1 Instantaneous-Depth Lesson):**
  1. **Async Cold MoE Cluster Prefetch:** Center 2 predicts next-token active expert super-clusters (`16` banks of `16` experts) from tonic state and fires asynchronous CUDA-stream host-to-device prefetch (`cudaMemcpyAsync`) overlapping GDN compute; phasic $D^3$ reset flushes stale cluster prefetch immediately upon language/modality shocks (`EN -> Code -> Arabic`).
  2. **`SLQW4PLE` Page-Bank Lookahead:** Center 2's `16`-bank prefetch logit biases `SLQW4PLE` hot/warm/cold PCIe page caching (complementing `EXP-SILIQWEN4-PLE-OPT` Zipf tiers for script/domain shifts).
  3. **Somatic `SiliSense` Conductance Envelope:** Real NVML telemetry (`temp_c`, `vram_used`, `dT/dt`, `dV/dt`, power) drives Center-2 smooth conductance $g^{\text{som}}_t$: under rising 64K KV pressure or thermal stress, smoothly tightens `QSA` top-$K$ candidate cap and trims lowest-weight active experts (`top-8 -> top-6 -> top-4`) BEFORE `7.70 GiB` OOM or `83°C` throttle cliffs.
  4. **Split-Wire `SiliLoop` (`K=1..2`) Gating:** Per our honest `depth_acc` finding, instantaneous token difficulty stays on a fast local Center-1 wire while Center 2 provides only a slow somatic ceiling cap ($K_{\max} \in \{1, 2\}$) when thermal/VRAM headroom tightens.

### 4.2 `HALO` Flagship #1 — Gradient-Isolated Autonomic Safety Controller (`Center 2` Brake)
- **Physical Firewall Architecture:** Deploy Center 2 as a **separate OS/container process** (co-resident with the `gVisor` `Oracle-Lock` Lean `4.36.0` verifier) with **zero gradient graph edges** to the RL policy (`Gemma-4-31B-it` / `J_q-CISPO` / `T1`):
  - **Exogenous Inputs Only (Anti-Obfuscation):** (a) `Hodge-Curl` circulation $\Omega_t$ across verifier-measured capability/trait checkpoints, (b) `EMA-D^3` jerk of KL/entropy/commitment trajectories (`EXP-D3`), (c) `ANP/vagal` tonic accumulator of proxy-reward vs `Oracle-Lock` exact-verification divergence.
  - **Autonomic Actions:** Smoothly scales step-size / KL penalty / trust-region radius by $(1 - b_t)$ and triggers hard checkpoint rollback (`warp` / `DetReduce-TSD`) when $b_t \ge 0.50$, immune to end-to-end RL brake suppression (`-99.2%` hacking surge at `0.0%` benign null-tax in Stage-1 control).

---

## 5. `SOP-22` Recursive Forward-Unlock Map (`U-1..U-5`, Exact $\mathbb{Q}$ Smith `EV/cost`)

| Class | Unlock Proposal | Target Repo / Track | Exact $\mathbb{Q}$ `EV/cost` | Stage-1 Kill Gate |
| :--- | :--- | :--- | :---: | :--- |
| **`U-1`** (`COMPOSITIONAL_MULTIPLY`) | **Center-2 `Tonic+Phasic-D³` $\circ$ `SLQW4PLE` + `B2 Pro` Async Expert Prefetch:** Fuse `1.065 MiB` Center-2 controller onto live `SiliQwen-4` `B2 Pro` router traces (`EN/Code/Arabic/Math` switching) + `SiliSense` NVML somatic gate. | `SiliQwen-4 v2` / `TokenPage` | **`19/2` (`9.5`)** | `>=30%` PCIe cold-miss drop on real switched traces with `<0.01` NLL delta & `<=1.5 MiB` VRAM |
| **`U-2`** (`PARAM_FREE_GEN`) | **Zero-Trainable-Param Analytical `D³`-Reset + Somatic PI Controller:** Replace the 6 learned reset weights with parameter-free normalized innovation + `EMA-D³` CUSUM reset & `SiliSense` proportional-derivative somatic envelope for zero-retrain drop-in deployment on frozen pretrained MoEs. | `SiliQwen-4` / `SiliSense` | **`9/1` (`9.0`)** | Match `>=90%` of learned `A3` PCIe & switch-lag gains on `10/10` blind seeds with `0` training steps |
| **`U-3`** (`CROSSOVER_NSTAR`) | **Temporal Correlation Crossover $N^*$ Phase Diagram:** Map exact autocorrelation length $L^*$ (block length $L \in \{1, 2, 4, 8, 16, 32, 64\}$) where `A3_TonicPhasicD3` crosses over `A1_Memoryless` (confirming $L=1$ i.i.d. kill and locating exact $L^*$ threshold!). | `EXP-DUAL-CENTER` Stage-2 | **`7/1` (`7.0`)** | Exact monotonic crossover curve with `A1` winning $L \le L^*_{\text{low}}$ and `A3` winning $L \ge L^*_{\text{high}}$ |
| **`U-4`** (`DUAL_LOCK_KEY` + `SOP-16`) | **Pure-`Init` Lean `4.36.0` Formalization of Dual-Center Obstructions:** Formalize exact rational theorems (Bode pure-tonic inertia lower bound, `D³` quadratic annihilation & `7/2` Snap/Jerk variance ratio, Ibn al-Nafis septal gradient-firewall invariance `g_bypass=0 => dJ/dphi=0`) with literal `[]` axioms for `Foundation-0/aletheia` & `HALO` `XT-10`. | `Foundation-0/aletheia` / `HALO` | **`15/2` (`7.5`)** | `leanchecker --fresh RC=0`, `0` Mathlib, `100%` literal `[]` axioms |
| **`U-5`** (`RECURSIVE_DEPTH2`) | **Depth-2 (`U-1` $\to$ `HALO` Autonomous Safety + `Bend` Causal-Conductance IR):** Combine `HALO` Flagship #1 gradient-isolated Center-2 brake (`Hodge-Curl` + `D³` + `Oracle-Lock`) with formal causal-conductance scheduling (coordinating with `causal-neuro-fv` Bend/Lean spec) for multi-GPU / heterogeneous autonomic inference. | `HALO` Flagship #1 + Standalone Repo | **`11/2` (`5.5`)** | `0` RL brake-subversion escapes on live `Gemma-4-31B` `J_q-CISPO` rollouts & `<1%` benign pass@1 tax |

---

## 6. Reproducibility & Receipt Registry

- **Preregistration (`SOP-12` locked pre-run):** `scratch/PREREG_DUAL_CENTER_NEUROMOD.json` (`sha256:b67273124c74881b3815fc686f9d58e86ca37f5a378cc03b01df0e1dd5773795`)
- **Turn-0 Interposition (`SOP-19`):** `scratch/INTERPOSE_DUAL_CENTER_NEUROMOD.json` (`sha256:31c878bce313f9dfdb61253f90bd2733e93bade2194052659603f4c0d0906bd4`)
- **Benchmark & Verifier Script:** `scratch/probe_dual_center_neuromod.py` (`sha256:f7b880f057ff857f27714a9eb56bc8edc07c8b8c608f6a133f7540e869dafb01`, `0` bare asserts, `12/12` R5 negative controls)
- **Full 15-Seed Blind Receipt:** `scratch/dual_center_neuromod_results.json` (`sha256:0276ba7236d0eda639db3f7a71cf250dfe6cf6c09820b1fc2b4521f439d34c80`; `3x -I` bit-exact `payload_sha256:b8890d79bf72bae0afefc104dad6d4c003806458fe2611b1887964b0af060f23`)
- **Exact Reproduction Commands (`$0.00` CPU-only):**
  ```bash
  CUDA_VISIBLE_DEVICES="" python3 -I -B scratch/probe_dual_center_neuromod.py --mode test
  CUDA_VISIBLE_DEVICES="" python3 -I -B scratch/probe_dual_center_neuromod.py --mode full --out scratch/dual_center_neuromod_results.json
  CUDA_VISIBLE_DEVICES="" python3 -I -O -B scratch/probe_dual_center_neuromod.py --mode full
  CUDA_VISIBLE_DEVICES="" python3 -I -B -W error scratch/probe_dual_center_neuromod.py --mode full
  CUDA_VISIBLE_DEVICES="" python3 -I -B -W error scratch/probe_dual_center_neuromod.py --check scratch/dual_center_neuromod_results.json
  ```
