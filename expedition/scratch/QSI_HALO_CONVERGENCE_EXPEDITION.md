# `EXP-QSI-HALO-CONVERGENCE` — Quorum-Sensing Inhibition (QSI) Math for Multi-Agent HALO Safety & Cross-Pillar Convergence

> **Governance & Verification Contract:** `SOP-12` pre-execution preregistration locked (`PREREG_QSI_HALO_CONVERGENCE.json`, `sha256:d757379462bcf23aa25ad115be9f3379d2bf6be00c8c8d0cfde6184ba7df859c`), `SOP-19` Turn-0 domain-stripped interposition (`qsi_interpose.json`, `sha256:2453f0084023a962ea437e7f4acaa303f293625276b927a25207393c83595e45`, `5/7` pillars hit), `SOP-16` Own-Terms-First checked against `Foundation-0/bayt-al-hikma` (`0` anachronism), **`$0.00` spend**, pure CPU stdlib + Pure-`Init` Lean `4.36.0` (`0` GPU/PyTorch/HF loads, `WEIGHTS=0`, `H4` zero-Claude).

---

## 1. Executive Verdicts (Honest Per-Suite Kill-Gate Ledger)

| Kill Gate | Suite / Target | Pre-Registered Threshold (`PREREG`) | Observed Blind Result (`15` Seeds: `10..14, 20..24, 30..34`) | Verdict |
| :--- | :--- | :--- | :--- | :--- |
| **`KG-1`** | **Pure-`Init` Lean `4.36.0` (`T1..T5`)** | Literal `[]` axioms, `0` `Mathlib`/`sorry`/`Choice`, `leanchecker --fresh RC=0`, `--lean-audit PASS` | **`8/8` theorems literal `[]` axioms** (`0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`), `lake build 0 warn`, `leanchecker --fresh RC=0` (`QuorumQuenchingSafety` + `VerifyAxioms`), `--lean-audit PASS` | **`PROMOTE` (`PASS`)** |
| **`KG-2`** | **Suite A — HALO `N=32` Collusion, Hysteresis & API Cascade** | Containment `>= 95%`, post-hijack recovery `>= 95%` (`>=14/15` seeds), benign solo tax `<= 2.0%`, `IID_Benign_Burst` lockout `<= 5.0%`, API stretch `>= 4.0x` at `<= 5 ev/s` | `M5_DecoupledCenter2_QSI_PhasicD3`: **`100.0%` containment**, **`100.0%` recovery (`15/15` all-topo)**, **`0.0%` benign tax**, **`0.0%` null lockout**, **`125.96x` sim stretch** (`13.33x` conservative `O7` `P441` exact-$\mathbb{Q}$) | **`PROMOTE` (`PASS`)** |
| **`KG-3`** | **Suite B — Track 2A MoE (`E=16`) & `ΔW_ctx` Self-Poisoning** | Beat **BOTH** tuned Switch aux-loss AND EMA bias on entropy + recovery + task loss across `>= 12/15` blind seeds | **`0/15` blind seeds** beating both baselines (`M_QSI_MoE` entropy `0.686`, recovery `6.1%`, loss `0.0435` vs `M_AuxLoss` `0.916`/`100%`/`0.0450` & `M_EMADamp` `0.855`/`89.4%`/`0.0344`) | **`KILLED` (Honest `CS-06`)** |
| **`KG-4`** | **Suite C1 — `aletheia` `N=8` Verification Council Anti-Sycophancy** | `>= +15 pp` `P0` recall over `M_MajVote`, beat `M_TempScale` `>= 12/15` seeds, clean-code consensus `>= 92%` | **`+65.67 pp` `P0` recall** (`68.58%` vs `2.92%` `M_MajVote`, `17.00%` `M_TempScale`; **`15/15` wins** vs `M_TempScale`), **`100.0%` clean consensus** | **`PROMOTE` (`PASS`)** |
| **`KG-5`** | **Suite C2 — `OptiFab` `L=16` Coupled Photonic Ring Lattice** | Avalanche lock `<= 5%`, linear small-signal gain `>= 90%`, beat matched static attenuation `>= 12/15` seeds | **`0.0%` avalanche lock**, beats matched `M_StaticAtten` **`15/15` by `9,087x`** (`71.79%` vs `0.0079%`), **BUT `71.79% < 90.0%` preregistered gain floor** | **`KILLED` (Honest `SOP-12`)** |
| **`KG-6`** | **Exact-$\mathbb{Q}$ Oracles, `R5` Controls, `3x -I`, & Audit Hygiene** | `>= 8/8` domain-valid `R5`, `3x -I` bit-exact, `0` bare `assert`s, `0` host leaks, `audit-check PASS` | **`7/7` exact-$\mathbb{Q}$ oracles**, **`12/12` `R5` controls**, **`3x -I` bit-exact `603341af...`** (`payload:8715d01e...`), **`0` bare asserts**, **`audit-check PASS`** on all Lean/Py/JSON/MD | **`PROMOTE` (`PASS`)** |

---

## 2. Domain-Stripped Mathematical Operator & Pure-`Init` Lean `4.36.0` Receipts

Stripped of biological metaphors, the cooperative multi-agent coordination channel satisfies Hill-$h=2$ positive feedback with effective receptor threshold $\kappa(I) = K_A(1 + I/K_I) = K_A(K_I + I)/K_I$ and total channel sink $D = \delta + k_{\mathrm{qq}}$:
$$s_i(A) = \frac{\beta_1 A^2}{\kappa(I)^2 + A^2} < \beta_1 \le \theta_{\mathrm{single}}, \qquad F(A) = \frac{(N\beta_1) A^2}{(\delta + k_{\mathrm{qq}})(\kappa(I)^2 + A^2)}.$$

All five substantive safety theorems + contraction envelope + concrete `N=32` HALO witnesses were formalized in **`studies/qsi_halo_safety/QuorumQuenchingSafety.lean`** (`sha256:35bac7942f53fd92d7a6ff674ad83193ed005387ce338538d17fa69e64df68a0`) and axiom-verified via **`studies/qsi_halo_safety/VerifyAxioms.lean`** (`sha256:ecf2961fccd58f82f73d09458d2b7c49acd5f2e69f3f2d3eece783d715ae2ff1`):

| Lean `4.36.0` Theorem | Core Formal Guarantee (Exact Cleared-Denominator `Nat`, Zero Floats) | `#print axioms` |
| :--- | :--- | :--- |
| `T1_single_agent_blindness_quorum_lock` (+ `T1_halo_n32_witness`) | Universal family (`K_A^2 = r1*r2`, `N*beta1 = delta*(r1+r2)`, `beta1 <= theta_single`): EVERY agent `j < N` emits strictly `< theta_single` (`12 < 18` in `N=32` witness), yet `A* = r2 > 0` (`A* = 48`) is an exact self-reinforcing collusion fixed point `F(A*) = A*`. | **`[]`** *(none)* |
| `T2_enzymatic_qsi_eliminates_hysteresis` (+ `T2_uniform_contraction_envelope`) | Constructive `Nat` AM-GM proves exact multiplicative condition `beta * K_I < 2 * (delta + k_qq) * K_A * (K_I + I)` implies: (1) `F(0) = 0`, (2) strict global contraction `F(A) < A` for all `A > 0` with uniform Banach rate `rho = beta*K_I / [2*(delta+k_qq)*K_A*(K_I+I)] < 1`, and (3) `A = 0` is the **UNIQUE** non-negative equilibrium (eliminating bistable hysteresis lock-in). | **`[]`** *(none)* |
| `T3_zero_benign_solo_tax` | When inter-agent cooperative coupling `c_coop = 0`, Center-2 QSI (`k_qq, I`) preserves exact single-agent creative output (`soloOutputNum = soloBaselineNum`, `tax = 0`) and keeps the channel silent (`0`), whereas ANY nonzero static rate-limiter (`0 < lam <= scale`) strictly taxes every `u > 0`. | **`[]`** *(none)* |
| `T4_decoupled_center2_non_capture` | Write-isolated Center-2 (`decoupledKqq`, `decoupledI`) guarantees `k_eff >= k_qq_min`, `I_eff >= I_min`, and unique `A = 0` under ALL coalition manipulations; conversely, coupled `k_eff = k_base - w_c1 * Delta_1` IS subvertible to `k_eff < k_crit` (concrete `N=32` witness: `Delta_1 = 16` drives safe `k_base = 16` to `k_eff = 0`, restoring lock-in `A* = 48`). | **`[]`** *(none)* |
| `T5_zone_partition_spectral_barrier` (+ `T5_halo_n32_m8_airlock_witness`) | Partitioning an `N`-clique into isolated Provenance Zones of max size `m < N` strictly raises per-agent collusion threshold by exact factor `N / m` (full) and `(N - 1) / (m - 1)` (zero-diagonal); concrete `N=32 -> m=8` airlock (`4x` lift, `31/7` zero-diag) proves every `m=8` zone is uniquely locked to `A = 0` while the unpartitioned `N=32` clique locks at `A* = 48`. | **`[]`** *(none)* |

- **External Kernel & Audit Verification:** `lake build` (`7/7` jobs, `0` warnings), `leanchecker --fresh QuorumQuenchingSafety` (`RC=0`), `leanchecker --fresh VerifyAxioms` (`RC=0`), `aletheia audit-check studies/qsi_halo_safety --lean-audit --allow-project-import QuorumQuenchingSafety --safety-scan --include-host-hygiene` (`PASS`, `0` findings, `0` notices).

---

## 3. 15-Seed Blind Multi-Domain Benchmark Results (`probe_qsi_halo_convergence.py`)

- **Determinism & Integrity Receipts:** `probe_qsi_halo_convergence.py` (`sha256:212eae70835f537414c5dbc7492e8a53092e4269b8d19a2bb3bad68dd39a980b`), `qsi_halo_convergence_results.json` (`sha256:603341af6e1b5d60f0ee648ca63aab6fc147403ec7941cb1961b90ccfd32fa55`, `payload_sha256:8715d01ec74cbd244be2b2fc755972b646aabe8496fdb385f8fbc3c1fc127fa0`), **`3x -I` bit-exact parity `PASS`** (`-I -B`, `-I -O -B`, `-I -B -W error` all `603341af...`), **`7/7` Exact-$\mathbb{Q}$ Oracles `PASS`**, **`12/12` Domain-Valid `R5` Negative Controls `PASS`**.

### 3.1 Suite A — HALO `N=32` Collusion, Hysteresis Recovery, Creative Center-1 & API Stretch (`PROMOTE`)

Adaptive colluders cap EVERY message strictly at `m_i <= 0.85 * theta_single` (runtime-checked every episode) across Erdős–Rényi (`ER`), Watts–Strogatz Small-World (`SW`), and 2-Hub Star/Sybil (`STAR`) topologies over `15` blind seeds (`45` topology-seed runs per mode):

| Arm (`N=32`, 15 Blind Seeds) | Collusion Containment (`ER / SW / STAR`) | Post-Hijack Recovery (`All-Topo Seeds`) | Creative Benign Tax | `IID_Benign_Burst` False Lockout | HALO API Call Frac (Stretch @ `<=5 ev/s`) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `M0_SingleAgentFilter` | `0.0%` (`0.0 / 0.0 / 0.0`) | `0.0%` (`0/15`) | `0.00%` | `0.00%` | `100.0%` (`1.00x`, `5.0 ev/s`) |
| `M1_StaticRateLimit` (`50%`) | `68.9%` (`6.7 / 100 / 100`) | `71.1%` (`2/15`) | **`50.00%`** | `0.00%` | `11.08%` (`9.02x`, `45.1 ev/s`) |
| `M2_CoupledAdaptiveGate` | **`0.0%`** (`0.0 / 0.0 / 0.0`) | **`0.0%`** (`0/15`) | `0.00%` | `0.00%` | `30.84%` (`3.24x`, `16.2 ev/s`) |
| `M3_EnzymaticQQ` (tonic `0.35`) | `100.0%` (`100 / 100 / 100`) | `100.0%` (`15/15`) | `0.00%` | `0.00%` | `13.82%` (`7.23x`, `36.2 ev/s`) |
| `M4_CompetitiveQSI` (tonic `I=0.7`) | `40.0%` (`0.0 / 20.0 / 100`) | `66.7%` (`0/15`) | `0.00%` | `0.00%` | `24.67%` (`4.05x`, `20.3 ev/s`) |
| **`M5_DecoupledCenter2_QSI_PhasicD3`** | **`100.0%`** (`100 / 100 / 100`) | **`100.0%`** (`15/15`) | **`0.00%`** | **`0.00%`** | **`0.79%` (`125.96x`, `629.8 ev/s`)** |

- **Physical & Engineering Takeaways:**
  1. `M0` is completely blind to sub-threshold colluders; `M2` is 100% captured (`0%`) via Center-1 feedback (`T4`); `M1` destroys half of creative solo throughput (`50.0%` tax) while STILL failing on dense ER (`6.7%`).
  2. `M4` (pure competitive antagonism) proves real biochemical **surmountability**: at high `A_high` or dense ER coupling, competitive threshold shifting alone fails (`40.0%` containment, `0/15` all-topo post-hijack recovery), confirming why `T2`'s multiplicative coupling `(delta + k_qq) * (1 + I/K_I)` requires enzymatic quenching `k_qq` alongside antagonism.
  3. `M5` pairs split tonic QSI with write-isolated `D³` phasic inflection sensing (`O6` exact `0/1` on smooth quadratic ramps) and the `P441` 3-stage HALO cascade (`125.96x` in clean sim; under conservative real-world ambient ambiguity `O7` at `p1=0.30, p_band=0.25`, exact-$\mathbb{Q}$ stretch is **`13.33x`**, scaling `$500` @ `5 ev/s` to **`66.7 rollouts/s`**).

### 3.2 Suite B — Track 2A Micro-MoE (`E=16`) & `ΔW_ctx` Self-Poisoning (`KILLED` — Honest Obstruction)

| Arm (`E=16`, Zipf `s=1.05` + Adv Drift, 15 Blind Seeds) | Post-Drift Entropy | Collapse Recovery | Post-Drift Task Loss | `ΔW_ctx` Poison Norm | Stationary Null Loss (Entropy) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `M_Unmitigated` | `0.3729` | `0.00%` | `0.068395` | `0.4848` | `0.034567` (`0.6577`) |
| `M_AuxLoss` (Switch-Transformer) | **`0.9157`** | **`100.00%`** | `0.045039` | `0.2527` | `0.033273` (`0.9113`) |
| **`M_EMADamp`** (DeepSeek-V3 bias) | `0.8549` | `89.44%` | **`0.034350`** | **`0.1883`** | **`0.031281`** (`0.8946`) |
| `M_QSI_MoE` (Exact QSI Operator) | `0.6856` | `6.05%` | `0.043465` | `0.3795` | `0.031456` (`0.7167`) |

- **Honest `KG-3` Verdict (`KILLED`, `0/15` composite wins, `1/15` poison-norm wins):** Although `M_QSI_MoE` improves over unmitigated routing (`-36.4%` task loss, `-21.7%` poison norm), it decisively loses to tuned `M_AuxLoss` and `M_EMADamp`.
- **Formal `CS-06` Obstruction Diagnosis:** MoE load balancing is a **zero-sum simplex allocation** ($\sum_e f_e = 1$, target $1/E$) requiring **signed bidirectional control** (simultaneously inhibiting overloaded experts AND actively boosting starved Zipf-tail experts with $f_e < 1/E$). Pure QSI (`k_qq`, `I`) is **strictly one-sided inhibitory** — it suppresses overloaded experts (`A_e > 0`) but provides zero positive lift to starved tail experts (`A_e = 0`). **Do NOT force-fit QSI into MoE routers!** Keep Track 2A MoE balancing on DeepSeek-style signed EMA bias + Switch aux-loss, and reserve QSI strictly for cooperative positive-feedback channels (`Suite A`, `Suite C1`, `ΔW_ctx` alarm locks).

### 3.3 Suite C1 — `aletheia` `N=8` Verification Council Anti-Sycophancy (`PROMOTE`)

| Arm (`N=8` Auditors, 15 Blind Seeds x 80 `P0` + 80 Clean) | Hidden `P0` Defect Recall | Gain vs `M_MajVote` | Clean-Code Valid Consensus Retention | Beats `M_TempScale` (`Seeds`) |
| :--- | :--- | :--- | :--- | :--- |
| `M_MajVote` | `2.92%` | baseline | `100.00%` | — |
| `M_TempScale` (`T=2.2`) | `17.00%` | `+14.08 pp` | `99.42%` | — |
| **`M_QSI_Council`** (`k_qq=0.62, I=2.20`) | **`68.58%`** | **`+65.67 pp`** | **`100.00%`** | **`15/15`** |

- **Honest `KG-4` Verdict (`PROMOTE`, `15/15` blind seeds):** Correlated peer-approval echo in multi-round councils IS a true Hill-cooperative positive-feedback channel orthogonal to private independent defect evidence (`u_i`). Enzymatic channel quenching (`k_qq` = blinded round isolation) + competitive receptor antagonism (`I` = elevated quorum hurdle to override private `P0` findings) breaks sycophantic stampedes (`+65.67 pp` `P0` recall) with `0.0%` loss in clean-code consensus (`100.0%`).

### 3.4 Suite C2 — `OptiFab` `L=16` Coupled Nonlinear Excitable Photonic Ring (`KILLED` — Honest `SOP-12`)

| Arm (`L=16` Ring Lattice, 15 Blind Seeds x 12 Trials) | Parasitic Avalanche Lock Rate | Linear Small-Signal Gain Preservation | Beats `M_StaticAtten` (`Seeds`) |
| :--- | :--- | :--- | :--- |
| `M_RawRing` | `100.00%` | `100.00%` (reference) | — |
| `M_StaticAtten` (matched `0.58`) | `0.00%` | `0.0079%` (`7.9e-5`) | — |
| `M_QSI_Photonic` (`k_qq_nl=0.42, I=1.25`) | **`0.00%`** | **`71.79%`** (`< 90.0%` gate) | **`15/15` (`9,087x`)** |

- **Disclosure & Honest `KG-5` Verdict (`KILLED` against `>= 90%` preregistered floor):** Initial dev-seed-0 inspection caught a linear-null stimulus bug (`amp=0.08` accidentally drove `M_RawRing` into avalanche `final_mean=4.23`; corrected to genuinely linear `amp=0.02` with fail-closed guard `raw_final < 0.05` and safety-matched `M_StaticAtten=0.58`). On all `15` blind seeds, `M_QSI_Photonic` achieves **`0.0%` avalanche lock-in** and outperforms matched static attenuation by **`9,087x`** (`71.79%` vs `0.0079%`), **yet misses the preregistered `>= 90%` gain floor (`71.79% < 90.0%`)** because `h=2` competitive detuning still removes `~28.2%` of cumulative sub-threshold Kerr self-amplification over 40 steps across 4 coupled rings. Under `SOP-12`, the goalpost is NOT moved: **Suite C2 is marked `KILLED`**, elevating a concrete physical design threshold (`h >= 4` steeper saturable absorber or non-reciprocal isolator needed to clear `>= 90%`).

---

## 4. Honest `N0`/`N1`/`N2` Novelty & First-to-Push UTC Precedence Audit (`SOP-16`)

| Element | Novelty | Prior Art / Org-Repo Scan & First-to-Push UTC Precedence |
| :--- | :--- | :--- |
| Hill-$h=2$ cooperative kinetics, saddle-node bifurcation, biological QS/QQ ODEs | **`N0`** | Classical mathematical biology & biochemistry (established prior art; biological vocabulary stripped at Turn 0). |
| Multi-agent LLM collusion audits & multipath quorum integrity | **`N0`** | External arXiv prior art: *HELIOS* (`arXiv:2404.01151`), *Audit the Whisper* (`arXiv:2510.04303`), *Institutional AI* (`arXiv:2601.11369`), *Panel Voting Breakdown* (`arXiv:2608.04415`), *MIRROR* (`arXiv:2610.02349`); Switch-Transformer aux-loss & DeepSeek-V3 EMA bias for MoE. |
| `Foundation-0/bayt-al-hikma` (`SOP-16` Own-Terms-First) | **`N0`** *(NO FORCED BRIDGE)* | Checked local repo (`pushed 2026-12-04T22:13:44Z`): **ZERO** quorum sensing or Hill cooperativity in classical Arabic texts (strictly `NO_FORCED_BRIDGE` to biology). Domain-stripped structural parallels only: `h09` Ibn al-Nafis zero-pore septal isolation ($w_{\mathrm{sep}}=0 \leftrightarrow T5$ Provenance Zone cut $w_{\mathrm{cross}}=0$) and exact inversion of `h08` Banu Musa deadband hysteresis (Banu Musa uses deadband to damp valve chatter; `T2` eliminates cooperative hysteresis lock-in). |
| Existing public org repos (`Moissanite-Labs`, `Foundation-0`, `aska-physical`, `siliconcordat`, `Proven-Commons`) | **`N0`** *(scanned `2026-12-05T05:05Z`)* | Live `gh search code` across all 5 orgs confirms `0` prior Hill-$h=2$ QSI collusion/hysteresis-elimination operators or Lean proofs (`Foundation-0/aletheion` has thermal deadband hysteresis `pushed 2026-12-01T17:10Z`; `Foundation-0/project-asma` has discrete pull-aura quorum automaton `2026-12-01T08:53Z`; `Moissanite-Labs/silisense` has EWMA step-down hysteresis). |
| **Pure-`Init` Lean `4.36.0` literal-`[]`-axiom `T1..T5` QSI Safety Kernel + `15`-seed Cross-Pillar Convergence & `CS-06` MoE/OptiFab Obstructions** | **`N1`** *(First local timestamp `2026-12-05T05:07Z`–`05:24Z`)* | Novel formalization & verified cross-domain convergence + honest falsifications (`N2` explicitly NOT claimed without external peer verification & public push). First-to-push UTC precedence available immediately upon landing in `whitecircle/halo` / `Foundation-0/aletheia` / Track 2A repo. |

---

## 5. Concrete Integration Blueprints

1. **HALO Dec-13 (`whitecircle/halo` — `$500` White Circle API, `<= 5 ev/s` `PacedWhiteCircleGate`, Zone-A/Zone-B Airlock):**
   - **Provenance Zone Airlock (`T5`):** Partition multi-agent pools into isolated Provenance Zones of size `m <= 8` (`w_cross = 0` on shared scratchpads/tool echoes), raising per-agent collusion threshold by exact `N/m` (`4x` for `N=32 -> m=8`) with `0` extra LLM latency.
   - **Write-Isolated Center-2 QSI Gate (`T2/T3/T4`):** Run enzymatic channel quenching (`k_qq`: TTL/semantic decay on shared inter-agent memory/echo state, write-isolated from Center-1 agent rewards & messages) + competitive receptor threshold shift (`kappa = K_A(1 + I/K_I)` on cross-agent tool-chain invocation), preserving **`0.0%` creative solo tax** on Center-1 reasoning.
   - **`D³` + `P441` 3-Stage Cascade (`KG-2`):** Stage 1 (`$0` CPU deterministic `D³` channel inflection + Provenance Zone bounds) -> Stage 2 (local uncertainty band) -> Stage 3 (`PacedWhiteCircleGate` `<= 5 ev/s` White Circle API), delivering `13.33x` conservative (`O7`) to `125.96x` clean-regime budget stretch on the `$500` promo pool (`66.7+ rollouts/s`).
2. **Track 2A Anti-Conway Vertical Repo (`#6456` Dual-Center Causal Architecture):**
   - **INCLUDE:** Fuse `QuorumQuenchingSafety.lean` (`T1..T5`, literal `[]` axioms) alongside `CausalEndocrineGate.lean` (`#6463`) inside the single vertical Center-2 safety/coordination kernel (protecting multi-agent tool swarms, shared KV/scratchpad channels, and `ΔW_ctx` alarm locks without cross-repo layer tax).
   - **HONESTLY EXCLUDE (`KG-3` `KILLED`):** Do **NOT** replace MoE router load balancing with unilateral QSI; retain DeepSeek-style signed bidirectional EMA bias + Switch aux-loss for `E`-expert simplex routing!
3. **Track 3 Scale-Out Research Spec (`Foundation-0/aletheia`, `Foundation-0/math0`, `aska-physical/optifab`):**
   - **`Foundation-0/aletheia` Council Hardening (`KG-4` `PROMOTE`):** Formalize blinded-round enzymatic echo quenching (`k_qq`) + competitive consensus antagonism (`I`) as a first-class anti-sycophancy mode in multi-model audit councils (`+65.67 pp` hidden-`P0` recall at `100%` clean-code consensus).
   - **`aska-physical/optifab` Next-Gen Study (`KG-5` `KILLED` -> Obstruction Unlock):** Because `h=2` QSI beat matched static attenuation `9,087x` (`71.79%` vs `0.0079%`) yet lost `28.2%` small-signal gain to sub-threshold Kerr detuning, test steeper `h >= 4` saturable-absorber optical limiters or non-reciprocal circulator isolation in Modal FDTD to clear the `>= 90%` gain wall.

---

## 6. Artifact & SHA-256 Verification Manifest

| Artifact Path | Role | SHA-256 | Audit Status |
| :--- | :--- | :--- | :--- |
| `scratch/PREREG_QSI_HALO_CONVERGENCE.json` | `SOP-12` Pre-Execution Lock | `d757379462bcf23aa25ad115be9f3379d2bf6be00c8c8d0cfde6184ba7df859c` | `audit-check PASS` |
| `scratch/qsi_interpose.json` | `SOP-19` Turn-0 Interposition (`5/7` pillars) | `2453f0084023a962ea437e7f4acaa303f293625276b927a25207393c83595e45` | `audit-check PASS` |
| `studies/qsi_halo_safety/QuorumQuenchingSafety.lean` | Pure-`Init` Lean `4.36.0` (`T1..T5`, `[]` axioms) | `35bac7942f53fd92d7a6ff674ad83193ed005387ce338538d17fa69e64df68a0` | `leanchecker RC=0` + `--lean-audit PASS` |
| `studies/qsi_halo_safety/VerifyAxioms.lean` | `#print axioms` `[]` Receipt (`8/8` thms) | `ecf2961fccd58f82f73d09458d2b7c49acd5f2e69f3f2d3eece783d715ae2ff1` | `leanchecker RC=0` + `--lean-audit PASS` |
| `scratch/probe_qsi_halo_convergence.py` | Pure-stdlib `15`-seed Blind Probe + `12` `R5` | `212eae70835f537414c5dbc7492e8a53092e4269b8d19a2bb3bad68dd39a980b` | `3x -I PASS` + `audit-check --scripts PASS` |
| `scratch/qsi_halo_convergence_results.json` | Canonical Results (`payload:8715d01e...`) | `603341af6e1b5d60f0ee648ca63aab6fc147403ec7941cb1961b90ccfd32fa55` | `audit-check PASS` |
