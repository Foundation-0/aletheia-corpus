# REPORT W19-FLOW-SAVANT-ARCHAEOLOGY (`LPI-231`)

**4M-context excavation of every prior local exposition on flow, omnidirectional flow control, PLC logic, and neural mediums.**
Read-only throughout. No ledger, portal, repo or evidence file was modified. No weights were downloaded or loaded. Secrets (`chabi/*`, `.env`, SSH keys) and Meta private raw files were never read.

**Ground truth at time of excavation:** `cartography/PI_INBOX.jsonl` `231` lines; `cartography/PI_IDEAS_LEDGER.md` `1,556` lines; `cartography/epistemic_rag.sqlite` `1,846` archive nodes / `26,598` edges; `cartography/frontier_portals.md` `6,427` lines.

---

## 0. Search Ledger (what was actually swept, so nothing here is hand-waved)

| Root | How it was swept | Result |
|---|---|---|
| `cartography/` (`PI_IDEAS_LEDGER.md`, `PI_INBOX.jsonl`, `frontier_portals.md`, `UNLOCK_FRONTIER.md`, `EXPERIMENTATION_QUEUE.md`, `KAIZEN_CHANGELOG.md`, `CONVERGENCE_WEAVES.md`, `crystals/`, `dead_end_ledger.jsonl`) | `rg -i` per keyword cluster + section parser over `frontier_portals.md` + full read of every hit line | Genuine hits in all five target files (inventory §1A–B) |
| `epistemic_rag.sqlite` | `portal_ingest_interpose.py` with the full flow/PLC/diffusion paragraph; `epistemic_rag_graph.py --query` on 5 concept sentences | Top interpose hits: `track-s170-pilot-valve-flow-stage1`, `Portal 210`, `Portal 211`, `track-s173-plc-flow-stage1`; diffusion queries surface `Fokker-Planck`, `graph-flow-matching`, `diffusion-ddpm` certs + `SlimFlow`/`TR-LDM`/looped-LM portals |
| `scratch/` (all subdirs, incl. `wave22/`, `lpi206_ml_campaign/`) | Targeted `rg -i -l` per cluster; full reads of every first-party dossier/report hit | Portal 210 & 211 dossiers, `looped-flows` repo, OmniAct portal, `UNIVERSAL_JERK_PROBE.md` (inventory §1B–D) |
| `verification/AUDIT_LOG.md` (`2,438,045 B`, `7,387 L`) | targeted `rg -i` + surrounding context | Portals 208–211, S170/S172/S173/S177/S180c, horology, F1, omni-roller, `W6-K3` undamped inerter wall |
| `track-*` / `studies/` / `notes/` / `tools/` | `rg -i -l` then targeted reads | S118, S170, S172, S173, S177, S180c, S205, S211, S218, S109, S112, S37, S256, S258; horology, F1-hypercar, vehicle, aero-maritime, omni-roller studies |
| Sibling repos under `Projects/` (`continuum`, `bayt-al-hikma`, `transverse-interp`, `siliquant`, `holosphere`, `math0`, `weft`, `stack`, `aska-physical`, `verge`, `aletheia-corpus`, `ground0`, …) | per-repo `rg -i` | `bayt-al-hikma` 22 files (Socratic Seminar float-valve Lean), `continuum` 4, `math0` 8, `holosphere` 3, `siliquant` 1, `transverse-interp` 1, `verge` 0 |
| `Documents/aletheia/` | `rg -i` full cluster | **0 hits** (honest miss; only `resume.odt`, `setup`, `share`, `siliquant`) |
| `~/.gemini/antigravity-cli/brain/` (`12 GB`, `1,998` `transcript.jsonl`) | `rg --hidden -i` on the exact cluster (the first pass silently missed hidden `.system_generated/` dirs; corrected with `--hidden`) | `34` transcripts contain cluster terms (`hysteresis` 4,091, `horology` 1,549, `plc` 1,120, `interlock` 884, `backpressure` 557, `omnidirectional` 449, `scan cycle` 98, `flip-flop` 54, `ladder logic` 3, `control barrier` 8). **No `USER`-sourced message exists** in these logs (`MODEL`/`SYSTEM` only); every hit echoes the on-disk S170–S177 / Portal 210–211 work. No older lost PI brainstorm was recovered there. |
| Cert-operator repos under `Projects/` (`diffusion-ddpm-ddim-noise-schedule-certs`, `fokker-planck-langevin-fluctuation-certs`, `graph-flow-matching-certs`, `control-kalman-riccati-certs`, `circuit-kirchhoff-tellegen-certs`, `network-flow-maxflow-mincut-certs`, `heat-diffusion-cranknicolson-certs`) | directory + README inspection | Exact-operator libraries directly on the diffusion/flow bridge (inventory §1E) |

**Honest method note:** two unbounded `rg` sweeps over the entire `expedition/` tree (≈500k directory entries) were killed by the harness before completion. The sweep was therefore done area-by-area with the targeted searches above; every area named by the task was covered, but I cannot claim a single exhaustive byte-level pass over all 500k entries.

---

## 1. Inventory of Recovered Prior Expositions

Dates are UTC from file content. "Why paused" is reconstructed from the ledger/queue status where the file states it, and marked as inference where it does not.

### A. PI-thread layer (`cartography/`)

**A1. `LPI-01` — Classical Horology × Bayt al-Ḥikma exact operators**
`cartography/PI_IDEAS_LEDGER.md:11`, `cartography/PI_INBOX.jsonl:1`, `ts_utc 2026-12-06T11:25:00Z`, status `active`/`VERIFIED`, `studies/horology-operators-v1`.
> **H1 Tourbillon Orbit Average:** $\bar{e}_N(x) = \frac{1}{N}\sum_{k=0}^{N-1} e(x + k/N)$ annihilates non-$N\mathbb{Z}$ harmonics (`1e-15` residual, `0.0` 4b quant bias). **H2 Stern–Brocot Mediant:** $\frac{a+c}{b+d}$ exact-$\mathbb{Q}$ rational scale synthesis (`52.52×` error cut vs dyadic at $Q=256$). **H3 Airy Symmetrical $S^{d-1}$ Impulse:** phase-conjugate impulse about apex yields `0.0` phase drift (`3.52e13×` asym/sym ratio). **H4 Harrison Gridiron Compensation:** $\sum_{i=1}^m \alpha_i L_i \Delta T + \beta_i L_i \Delta T^2 = 0$ (`240/240` `[]`-axiom Lean `4.36.0` thms).

Why paused: not paused, but only the *quantization* transfer of `H2`/`H4` was pulled into `siliquant`; the escapement/phase-symmetry operators (`H3`) and orbit-averaging (`H1`) have no neural application yet.

**A2. `LPI-02` — F1 / hypercar optimal control & covering**
`PI_IDEAS_LEDGER.md:12`, `PI_INBOX.jsonl:2`, `ts_utc 2026-12-06T11:36:00Z`, `VERIFIED` (`aska-physical/optifab#39@b1b7022d`), `studies/f1-hypercar-operators-v1`.
> **F1 Multi-Jet Covering:** $M$ equi-spaced seeds shrink flame/search radius $R \mapsto \lceil R/M \rceil$ under knock deadline $\tau_{\mathrm{knock}}$. **F2 Freevalve Bang-Bang:** rectangular $u_t = H$ dominates cam profile modulo slew loss $\ge r H$. **F3 MGU-K/H Pontryagin Co-State:** KKT water-filling $u_i^* = \mathrm{clip}((g_i')^{-1}(\lambda^*), 0, C_i)$ with $\sum u_i^* = B$. **F4 Kamm Friction Circle:** coupled $u_x^2 + u_y^2 \le \mu^2 F_z^2$ (`6/6` kill gates `PASS`, `[]`-axiom Lean).

Why paused: "Ready to wire `F1`/`F3` into MoE/MTP routing" — the covering and co-state operators were formalized and shipped, but never applied to a *diffusion sampler* (where `F3` is literally a per-coordinate step budget).

**A3. `LPI-231` — this mission**
`PI_IDEAS_LEDGER.md:1549-1556`, `PI_INBOX.jsonl:231`, `ts_utc 2026-12-21T03:58:00Z`, status `ALIVE`.
> **PI insight & directive:** Recover and develop Raz's intuitive breakthrough linking **omnidirectional flow control systems** and **PLC controls / logic systems / gates / latches / interlocks / scan cycles** to neural networks, specifically **diffusion and flow-matching models** (where synchronous bidirectional scan cycles and continuous vector fields natively match closed-loop flow control, unlike irreversible causal AR LLMs).

Recorded bare operators (`PI_INBOX.jsonl:231`): `["synchronous scan-cycle diffusion", "SR-latch hysteresis anti-Zeno", "omnidirectional proportional flow valve", "Control-Barrier tangent-cone projection"]`. Pointers: the two W19 prompt files only. This is the PI-level statement; everything below is the older machinery it recalls.

**A4. `HWI-380.6` / `HWI-380.7` — diffusion-style weight operators & fluid hypersphere grid**
`PI_IDEAS_LEDGER.md:115-116`, status `PARTIAL` / `VERIFIED`.
> `380.6` … Alternatives to 2D weight matrices: higher-order tensors & diffusion-style operators | `Monarch-2`, Tensor-Train `TT` ($\chi=2$ Kronecker sum, `Track S211` `KG-1`), `FWHT` structured layers (`S156b/S157`) | … `S211` Lean proved; `S156b/S157/S159` GPU training curves stranded on disk (`unshipped_tracks`) — recover & publish!

> `380.7` … Flat silicon as a 2D grid of stateful cellular-automaton pixels projecting a fluid hypersphere | `Track S211` `KG-2` (`16×16` $(\mathbb{Z}/16)^2$ Verlet wave-grid, `0` energy drift, `duty_cycle = 373/8192`, `isotropy_gain = 2`) + `Track S218` (`MesaNetAnd2DCA.lean`) | …

Why paused: `PARTIAL`; GPU training curves stranded on disk, unshipped. The "diffusion-style operator" line was never developed into a diffusion model.

**A5. `HWI-609.1` — jerk ($\Delta^3$) minimization across architecture, routing and control** `[RESCUED]`
`PI_IDEAS_LEDGER.md:130`, `VERIFIED` via `Foundation-0/continuum#71@7e8e57d02412` (`+88/88 []` Lean).
> Residual depth-jerk $\|\Delta_\ell^3 h_\ell\|_2^2$ (allowing quadratic trajectory curvature across layers while suppressing odd-even layer ping-pong!), S-curve camless slew (`F2`), thermal governor (`S52`) …

Why paused: formalized as a residual regularizer, but the S-curve/slew (PLC motion-control) half was never connected to sampling schedules.

### B. Portal / dossier layer (`cartography/` → `scratch/wave22/`)

**B1. Portal 210 — Coupled Pilot-Valve Kirchhoff Network & Omnidirectional Flow Control**
`frontier_portals.md:3322-3324`; full dossier `scratch/wave22/portal_omnidirectional_flow/DOSSIER_FLOW_CONTROL.md` (`152 L`, `2026-11-27T04:51:30Z`), `PREREG_W22_FLOW_CONTROL.json` (`AMENDMENT-1-PI-PHYSICAL-CORRECTION-4364`, SHA `0e2ad6a2…`), `interpose.json` (`7/7` pillars), `rag_interpose.json`, `web_interpose.json`. Queue IDs `EXP-Q62a..c`.
Verbatim (§2.0, `DOSSIER_FLOW_CONTROL.md:40-48`):
> **Foundational Unification: The Coupled Pilot-Valve / Controlled-Conductance Kirchhoff Network ($B_{\mathrm{ext}}^\top I_{\mathrm{ext}} = 0$).** … The incoming logical signal acts as a **pilot valve (`V_GS`)** opening $k$ parallel MOSFET channels … Each downstream pulse draws **fresh conserved charge $Q_j = C_j V_{DD}$ from the $V_{DD}$ supply manifold to $\mathrm{GND}$** — **1-to-1 isomorphic to a hydraulic pilot-valve / fluidic amplifier manifold** drawing congruent downstream pulses from a constant-head supply reservoir!

Exact witness (`:50`): $p_{\mathrm{rail}}(k) = \frac{g_{\mathrm{rail}}}{g_{\mathrm{rail}} + k g_{\mathrm{eff}}} V_{DD}$ giving `k=1: 6/7`, `k=2: 3/4`, `k=3: 2/3`, `k=6: 1/2`, `k=16: 3/11` (from `S170`).

Backpressure/Hodge (`:68-70`):
> Splitting link channels into adaptive VCs $V_a$ and **escape VCs $V_e$** such that $\mathcal{F}_{\mathrm{cyc}}(G|_{V_e}) = \{0\}$ (acyclic escape subnetwork) guarantees omnidirectional deadlock freedom … Open-loop MoE `TopK(W_g x)` ignores both $Q(t)$ and the coupled $V_{DD}$ fan-out manifold impedance $Z_{\mathrm{rail}}$!

Telegrapher isomorphism (`:89`):
> $\text{Fluid Line:}\;\begin{cases}\partial_t p + \frac{1}{C_{\mathrm{hyd}}}\partial_x Q = 0\\ \partial_t Q + \frac{1}{L_{\mathrm{hyd}}}\partial_x p + R_h Q = 0\end{cases}\quad\Longleftrightarrow\quad\text{VRM/Rail Manifold:}\;\begin{cases}\partial_t v + \frac{1}{C'}\partial_x i = 0\\ \partial_t i + \frac{1}{L'}\partial_x v + R' i = 0\end{cases}$

Three-timescale control (`:103-108`): Tier-1 droop `30 kHz` ($\tau_1 = 100/3\,\mu s$), Tier-2 AGC EWMA ($\alpha=1/32$, $\tau_2 = 25{,}600/3\,\mu s$), Tier-3 OPF; exact ratios $f_{s,1}/f_{s,2} = 256/1$, $\tau_{\mathrm{NVML}}/\tau_1 = 3000/1$, $\tau_3/\tau_2 = 1875/16$.

Diodicity/float-valve/siphon (`:120-126`):
> $\mathrm{Di}(Q) := \frac{\Delta p_{\mathrm{rev}}(Q)}{\Delta p_{\mathrm{fwd}}(Q)}$, $\Delta p_{\mathrm{dir}}(Q) = r_0 |Q| + k_{\mathrm{dir}} Q^2$ … $\lim_{Q\to 0^+} \mathrm{Di}(Q) = \mathbf{1/1}$ (Stokes reversibility!), $\mathrm{Di}(1) = 7/3$, $\mathrm{Di}(2) = \mathbf{3/1}$

> $h_{t+1} = T(h_t) := h_t + \frac{\Delta t}{A_{\mathrm{tank}}}\left(q_{\mathrm{in}}\,\operatorname{clamp}_{[0,1]}\!\left(\frac{h_{\max} - h_t}{h_{\max} - h_{\min}}\right) - k_{\mathrm{out}} h_t\right)$ … $T(h) = \frac{1}{4}h + 3$ is an exact **Banach contraction (`L = 1/4`)** … converging to unique constant-head setpoint **$h^* = 4$** (`h_0=2 -> [2, 7/2, 31/8, 127/32, 511/128, 2047/512]`)

> **Concentric Siphon Hysteresis:** Latching state $s_{t+1} = 1$ iff $(h_t \ge h_{\mathrm{crit}}) \lor (s_t = 1 \land h_t > h_{\mathrm{break}})$ with exact gap $\Delta h = h_{\mathrm{crit}} - h_{\mathrm{break}} > 0$

Why paused: Stage-1 was promoted `3/3` (`track-s170`), then the thread only re-entered the RAG as `track-s173` / `track-s172` neighbours; the PI's physical correction (#4364) landed in the dossier but the *neural* side (backpressure as attention routing, valve as per-coordinate step) was never implemented.

**B2. Portal 211 — Open-Source Flow-Management PLC Code Excavation**
`frontier_portals.md:3326-3328`; dossier `scratch/wave22/portal_plc_flow_control/DOSSIER_PLC_FLOW_CODE.md` (`285 L`, `2026-11-27T05:06:00Z`), `PREREG_W22_PLC_FLOW.json`, cycle-safe link graph `31` nodes / `30` edges / `has_cycle=false`, queue IDs `EXP-Q64a/b`.
Verbatim anti-windup (§3 mechanism 1, `:66-84` from `AixOCAT FT_PIWL.TcPOU`):
```iecst
	IF Y >= LIM_H THEN
		Y := LIM_H;
		IF ki <> 0.0 THEN
			i := LIM_H - p;
		ELSE
			i := 0.0;
		END_IF;
		LIM := TRUE;
```
Scan cycle (`:233-243`, `OpenPLC_v3 main.cpp`):
```cpp
        updateBuffersIn(); //read input image
        ...
        config_run__(__tick++); // execute plc program logic
        updateBuffersOut_MB(); //update slave devices with data from the output image table
        ...
        sleep_until(&timer_start, common_ticktime__);
```
Hysteresis/slew (`:183-208`):
```iecst
(* HYST.TcPOU — asymmetric ON/OFF hysteresis + WIN inside-band indicator *)
IF ON >= OFF THEN
	IF IN < OFF THEN Q := FALSE; WIN := FALSE;
	ELSIF IN > ON THEN Q := TRUE; WIN := FALSE;
	ELSE WIN := TRUE;
```
Override tracking (`:172`):
> $u_t = \operatorname{LowSelect}(u^{\mathrm{thru}}_t, u^{\mathrm{safe}}_t) = \min(u^{\mathrm{thru}}_t, u^{\mathrm{safe}}_t), \qquad \text{inactive loop } \ell^* \leftarrow \operatorname{Track}(u_t)$.

Root-cause defect (`:116-122`): `s167_es_live_bench.py:1178` `ef_res[n] = (u_fixed - realized * ALKASHI_Q).clamp(-127, 127)` winds up because `realized = 0` on reverted blocks → `4,413,737` OOB reverts (1.5B) + `63,634,691` (0.5B).
Obstruction `O-SC1` (`:274`): "`Read-All -> Compute -> Commit-All` enforces synchronous barrier latency ≥ 1 scan period; `2oo3` TMR defeats single-sensor faults only under independent channels — common-mode monoculture breaks `2oo3` identically."

Why paused: promoted `2/2` (`track-s173`), then the anti-windup fix was applied to `SiliQuant` only; the scan-cycle/latch semantics were never lifted into a model architecture.

**B3. Portals 521–526 / 528–532 — the physical-mechanisms arc**
`frontend_portals.md:4892` (batch) and `:4904-4908` (528–532). `Portal 521` is categorical cybernetics:
> $\mathcal{M}$-actegories, bicategory $\mathbf{Para}_\bullet(\mathcal{C})$ (2-cells = reparametrization), coend optics $\mathbf{Optic}(\mathcal{C},\mathcal{D})$, $\mathbf{Para}(\mathbf{Optic})$ cybernetic systems, GD lens $gd_\alpha$, selection-relation functor $\mathbb{S}_\mathcal{M}$ with Nash laxator $\boxtimes$ & Grothendieck $\int\mathbb{S}$.

`Portal 528` horology `O1-O6`, `529` vehicle `V1-V6`, `530` F1 `F1-F6`, `531` aero-maritime `A1-A6`, `532` omni-roller `R1-R5`; `EXPERIMENTATION_QUEUE.md:281`: "`1,253` literal `[]` Pure-`Init` Lean `4.36.0` theorems (`Portals 528–532`), staged for `Foundation-0/ground0` drain."
Why paused: the arc was explicitly *physical mechanisms*, and each study's Stage B transfers went to quantization/optimization, not to a generative model. Nothing here was ever folded into diffusion.

**B4. Portal 4 — "The Latch"**
`frontier_portals.md:105-122`, Session-1 pairs 24/27/33, `siliconcordat/loom docs/09 Latch/Closure`.
> **Fable `docs/09` Claim 10 (The Latch):** Fitting a model inside $\operatorname{Col}(\Phi)$ forces *every* stationary audit inside $\operatorname{Col}(\Phi)$ to read zero—a **false null-equivalence**! Only outside-span probes ($\sin^2(w, \operatorname{Col}(\Phi)) > 0$) break the Latch.

**Honest disambiguation:** this "Latch" is an *epistemic-capture* latch (self-confirming null), a homonym of the PLC SR-latch. It is a genuine conceptual ancestor of the *contradiction-reset* problem (a latched state that cannot see its own error), but it is not a logic latch and I do not smuggle it as one.

**B5. Portal 630 — The Geometry of Reasoning: Flowing Logics in Representation Space** `frontier_portals.md:5480-5490` (`arXiv:2510.09782v2`, `LPI-75`, 2026-12-14).
> Context-cumulative step-mean pooled final-layer trajectory: $y_t=\frac{1}{|\mathcal{S}_t|}\sum_{i\in\mathcal{S}_t}h_i^{(L)}\in\mathbb{R}^d$. … 2nd-order 3-point **Menger curvature** $\kappa_t=c_M(y_{t-1},y_t,y_{t+1})=\frac{4\Delta}{abc}$ …

Why paused: this is "flowing logic" in the *reasoning trajectory* sense (curvature of hidden-state paths), and the excavation found the headline result partly confounded by surface string length. It remains the closest prior work on "logic as a geometric flow in representation space".

**B6. Portal 632 — FERN-Looped-LM** `frontier_portals.md:5515-5524` (`LPI-77`, 2026-12-14).
> Time-Homogeneous Zero-Anchor Recurrent LM & Exact $-\ln 2$ Dual-Bank $O(L+W)$ KV …
> Non-Abelian Group State Tracking ($D_4, S_4, A_5$): 50M FERN trained $L\le 8, T\le 4$ extrapolates on $L=16$ $S_4$ from `3.9%` ($T=4$) to `55.5%` ($T=16/32$, `+51.6 pp`) vs Dense 6L `1.6%`.
> Zero-homogeneity suppresses radial quantization error growth under $T\to 2^{15}$ unrolling.

Why paused: looped-LM efficiency thread; no diffusion framing.

**B7. Portals 289 / 290 / 216 / 550 / 602 — looped & diffusion-adjacent architectures**
`frontier_portals.md:3833` (SlimFlow), `:3837` (TR-LDM + TinyRecursiveModels), `:3410` (training-free looped transformers), `:5024` (scaling looped LMs), `:5310` (looped LLM = finite mixture).
> `TR-LDM` … Pairs `TRM` weight-tied `(z,y)` alternation (`<20M`) with masked-diffusion likelihood surrogates and **per-step deep supervision (`TR-LDM-DS`)** over denoising iterations … **Law-5 wall:** `TR-LDM` (`<20M`) remains unproven outside short fixed-grid algorithmic puzzles (`Sudoku-Extreme`/`Maze-Hard`).

Why paused: external portals; nothing first-party was built from them.

**B8. `W10-OBS-23` — Turing equal-diffusion symmetry-breaking impossibility**
`frontier_portals.md:2185`; formalized in `track-s112-natural-systems-stage-b-lean/REPORT.md:54-56` and `NaturalSystemsConservation.lean:459-500`.
> For any stable homogeneous reaction Jacobian ($\operatorname{tr} J < 0, \det J > 0$), scalar equal diffusion $D = dI$ satisfies $\operatorname{tr}(J - d\lambda I) < 0 \land \det(J - d\lambda I) > 0$ for all $\lambda, d \ge 0$ (`O2.1` — one shared scalar mixing rate can never differentiate symmetric MoE experts!)

Lean theorem names (verbatim): `p2_equal_diffusion_turing_impossible`, `p2_turing_trace_stays_negative`, `p2_turing_instability_necessity`. The necessity statement (`REPORT.md:56`):
> If stable `J` (`tr < 0`, `det > 0`) has `det(J - μD) < 0` for `du, dv, μ ≥ 0`, then necessarily `dv*j11 + du*j22 > 0`, `du ≠ dv`, and `j11 * j22 < 0`.

And from the false-bedrock audit (`scratch/lpi160_false_bedrock_audit/FALSE_BEDROCK_CANDIDATES.json`, rank 3):
> L3: The obstruction is commutativity $[J,D]=0$, not diffusion. L4: Matrix D with unequal entries breaks the commutator and opens a band where the dispersion is negative.

Why paused: the impossibility was *repaired* into the matrix-diffusion witness and then filed as a `Foundation-0/continuum` follow-up; it never met a diffusion model.

### C. First-party track / study layer (`track-*`, `studies/`)

**C1. `track-s170-pilot-valve-flow-stage1/STAGE1_REPORT.md` (`2026-11-26`, `3/3 PROMOTE_TO_STAGE2`)**
> `EXP-Q62a` … `B_ext^T I_ext` & closed-loop KCL hold identically for $k \in \{1,2,3,6,16\}$; unbuffered surge crosses $1/1$ at $k=6$ (`3/2`) & $k=16$ (`24/11`); `100%` (`1/1`) burst drop & lossless peak backlog cut (`9->0` finite, `254->0` / `48->0` lossless) …
> `EXP-Q62c` … Darcy–Forchheimer `Di > 1` (`205/201 -> 3/1 -> 251/51 < 5/1`) … conical float-valve Banach contraction `L = 1/4 -> h* = 4/1` … concentric siphon hysteresis $\Delta h = 4/1$.

Why paused: Stage-2 was Lean formalization + cross-repo integration into `holosphere/silikernels/silisense/optifab/continuum/bayt-al-hikma`; no neural-network consumer was specified.

**C2. `track-s173-plc-flow-stage1/STAGE1_REPORT.md` (`2026-11-26`, `2/2 PROMOTE_TO_STAGE2`)**
> `EXP-Q64a` … `FT_PIWL` / `PIDAntiWindup#Combined` vs `s167:1178` … Repeated OOB reverts cut `1/1` (`100.00%`, `4.5 bpw`) … `HYST_2`+`ACTUATOR_PUMP`, `OverrideLoop` … tracked override release jump `0/1`
> `EXP-Q64b` … `OpenPLC`/`Beremiz` Scan Cycle + `SafeHalt`, `OverrideLoop` (`30 kHz` SECDED / `SwPowerCap`), `FT_RMP` (`k=6,16`), `SEL2_OF_3` (`SOP-11`) …

Why paused: promoted, then folded into `S177` (governor) and `S180c` (kernel integrity).

**C3. `track-s172-laminar-data-flow-stage1/STAGE1_REPORT.md` (`2026-11-26`, `PARTIAL_PROMOTE_SELECTIVE`)**
> `HoloSphere-V4 15M` achieves **`8.87x`** lower Benamou–Brenier action ($\mathcal{E}_{\mathrm{BB}} = 3.161$ vs. `28.030`) … `EXP-Q63b`: `Re_sil`: `HoloSphere-V4 = 0/1` `< Spilled = 32/11` `< V3 = 195/44` `< RoPE-nGPT = 1184/33`

Why paused: `KG-A2` was honestly `KILL_FALSIFIED`; the laminarity metrics were promoted only as a quantization-sensitivity predictor.

**C4. `track-s177-aletheia-flow-stage1/STAGE1_REPORT.md` (`2026-11-27`, `PROMOTE_ALL_TO_STAGE2`)**
> `EXP-Q71b` (Kirchhoff + PLC Parity): Verified `B_ext^T I_ext = 0` on all `2486` governed scan cycles (`0` conservation errors, `0` cap violations …), reducing uncontrolled Wave-22 excess core-ticks `20,354 -> 0` …

Why paused: shipped as an operations governor for the swarm, not as a model component.

**C5. `track-s118-holosphere-silisense-razor-loop/REPORT_S118_HOLOSPHERE_RAZOR.md` (`2026-11-25`, `:39-46`)**
> **Tier 2 (`TIER2_DED_ROLLBACK_LATCH64`):** Any `ded_delta > 0` OR `non_lsb_delta > 0` -> executes `Weft` `16 B` $\Pi_{t_0}$ rollback … **latches recovery for `64` consecutive clean epochs (`16,384` tokens)** (any fault during latch resets the counter to `64`!).
> **Tier 1 Deadband (`TIER1_SEC_DEADBAND_HOLD`):** Single isolated SEC (`sec_delta == 1` and `e_k < 2/256`) -> resets clean streak and holds margin steady without oscillation.
> **Tier 0 Clean Descent (`TIER0_NOMINAL_RAZOR_DESCENT`):** Permitted **only** when `ded_latch_remaining == 0`, `hold_remaining == 0`, `clean_streak >= 16` …

Why paused: this is the *closest existing implementation of a PLC latch+deadband+scan in our stack*, and it is a hardware controller, never imported into a neural network.

**C6. `track-s180c-hoist-optimization-s1/STAGE1_REPORT.md` (+ `track-s180`)** `30 kHz` PLC `ScanCycle` (`33,333 ns`) with `FT_RMP` / `FT_PIWL` / `SafeHalt` around a zero-malloc decode loop. Why paused: kernel-integrity context only.

**C7. `studies/horology-operators-v1/STAGE1_REPORT.md` (`2026-12-06`, honest `PARTIAL`, `5/6` gates)**
> 2-term linear `0/1`, span `1/1`, quadratic MTE `51/8000000000` (`>0/1`), 3-term exact `0/1` across all `T` …
> … the **3-material Cramer nullspace** (`L1 + L2 + L3 = 1/1`) annihilates BOTH linear and quadratic terms identically (`0/1` drift at every temperature), and the **isomorphic `PC-WSC` quadratic-curvature check** proves that first-order benign-nullspace projection (`0/1` linear safety drift) still suffers strictly positive second-order curvature drift (`4087/128 > 0`) unless curvature-aware compensation is added.

Why paused: `KG-HO-5` magnitude fail; later rescued as `siliquant#192` Vandermonde-curvature compensation.

**C8. `studies/f1-hypercar-operators-v1/STAGE1_REPORT.md` (`2026-12-06`, `CONFIRMED`)**
> `KG-F1-4` … Exact-Q `F1+F2==0/1` & translation invariance `0/1`; TID peak drop `8.7904x`, 5% settling drop `7.6034x`, common-mode drift `0.00e+00` vs grounded `2.6277`
> `F4` … Force $F = b(\ddot{x}_1 - \ddot{x}_2)$ between two floating terminals obeys exact action-reaction conservation ($F_1 + F_2 = 0$) and **exact common-mode / rigid-body translation invariance** ($\ddot{x}_1 = \ddot{x}_2 \implies F = 0$, impossible for any nonzero grounded mass!)

Why paused: shipped to `optifab`; the inerter's common-mode invariance is *exactly* probability conservation, but that bridge was never drawn.

**C9. `studies/vehicle-operators-v1/STAGE1_REPORT.md` (`CONFIRMED`, `223/223` literal `[]`)**
> `V1` Watt–Maxwell Routh–Hurwitz stability margin $\Delta = a_1 a_2 - a_0 a_3 > 0$ …, cleared-denominator proportional steady-state droop identity $(1+K)e = d$, strict nonzero droop obstruction for finite $K > 0$ …

**C10. `studies/aero-maritime-operators-v1/PREREGISTRATION.md:45-49`**
> (a) Hard actuator-bandwidth cliff: when $\omega_a \le p$, $c_1 = \omega_a - p \le 0$, so NO proportional gain $K > 0$ can stabilize the system!
> (b) Bode waterbed sensitivity integral: $\int_0^\infty \ln|S(j\omega)|\,d\omega = \pi p > 0$, forcing peak sensitivity $\|S\|_\infty > 1$ …

**C11. `studies/omni-roller-operators-v1/` (`CONFIRMED`, `282` literal `[]` theorems)**
`PREREGISTRATION.md:14-48`:
> **`R1`** … rank-1 Pfaffian constraint $[-s, c] \cdot (v_x, v_y)^T = 0$ … A small-amplitude 4-step Lie-bracket commutator cycle … forcing $N \ge \delta / (\kappa \epsilon^2)$ cycles and path-length penalty ratio $L / \delta \ge 4 / (\kappa \epsilon) = \Theta(\epsilon^{-1})$.
> **`R2`** … the 1-D nullspace is spanned by $n_0 = (1, -1, -1, 1)^T$ … **Exact Pythagorean Minimum-Slip Energy Theorem:** $\|J^+ v + \alpha n_0\|^2 = \|J^+ v\|^2 + 4\alpha^2 \ge \|J^+ v\|^2$, with equality **if and only if** $\alpha = 0$!
> **Exact 1-D Kamm Window:** $\max_i |\alpha - c_i| \le F_{\max} \iff \alpha \in [\max_i c_i - F_{\max}, \; \min_i c_i + F_{\max}]$
> **`R4`** … Exact multi-payload superposition: for $K$ pairwise disjoint footprints … with `0` scrub and `0` cross-payload interference.

`STAGE1_REPORT.md:10-16`: `KG-OR-1` `PASS` (`282` literal `[]`), `KG-OR-3` exact Pythagorean residual `0/1`, `KG-OR-4` Kamm-safe deadzone.

Why paused: `CONFIRMED` and filed; the holonomic rank/nullspace structure is a ready-made diffusion-coordinate controller that nobody connected.

**C12. `track-s112-natural-systems-stage-b-lean/REPORT.md:50-60`** — Portal 2 Turing/parity (quoted in B8), Portal 3 Beltrami helicity `[C,K]=0`, Portal 1 homeostasis/ LIF. Why paused: natural-systems heritage study; no ML use.

**C13. `track-s37-entropy-smoothing-bulk-projection/ENTROPY_BULK_PROJECTION_REPORT.md`** — optimal transport / Wasserstein in a smoothing-bulk projection. (Second OT ancestor besides S172's Benamou–Brenier.)

**C14. `track-s256-resistance-solg-lean/` (Physarum / Wardrop–Braess)** and `track-s109-minimal-medium-terracore/REPORT_S109_GPU_EVAL.md` ("Minimal-Medium Core & Geodynamic TerraCore").

**C15. `track-s258-silicon-conductive-medium/STAGE1_SUMMARY.md:32`**
> … a single physical invariant governs computation on real silicon: **effective computation rate is determined by the impedance of the physical medium holding the state** …

Why paused: this is the best existing statement of "medium" as an operator; it stops at silicon impedance and never crosses into a generative medium.

**C16. `scratch/UNIVERSAL_JERK_PROBE.md:22` (5-seed `$0` CPU benchmark)** — the one first-party flow-matching experiment:
> **M3 — Min-Jerk Flow (`10t³−15t⁴+6t⁵`)** | `Linear_RF`, `VelReg`, `AccReg`, `Cubic_Hermite` (`3t²−2t³`), `MinJerk_Quintic` across 2D Rings, 2D Checker, 8D Shells | **4-Step Left-Euler (`3` active NFEs):** Unanimous **`5/5`** ($p=0.0625$) against **ALL 4 controls** on **ALL 3 benchmarks**

Why paused: the jerk probe was run as a universal regularization study; its `M3` flow-matching arm was a side experiment and was not followed up.

**C17. `track-s109-minimal-medium-terracore/`** and **`track-s205-silisense-clock/`** (`Law 5` timing boundary: host NVML ioctl `4.74–9.84 ms` vs `<= 50 us` hardware counter) round out the "medium" and "clock" threads.

### D. Ingested external corpus (but searched by us, verbatim on disk)

**D1. `looped-flows` (arXiv 2609.11801) — `scratch/wave22/pod_c/raw/repos/looped-flows/README.md`, TL;DR:**
> **Looped flows** train a looped model as a stateful denoiser with local denoising objectives at decreasing noise levels and a shared noise sample, so the recurrent state learns to carry computation across steps. Inference integrates the learned probability flow (ODE, or SDE) together with the recurrent state: more steps buy more computation, and different initial noise gives different valid solutions.

This is the exact "looped recurrent state = PLC memory across scan cycles" ancestor, found in our own wave-22 corpus.

**D2. OmniAct (arXiv 2611.33158) — `scratch/wave22/portal_batch_2611/2611.33158_meta.txt:2-3`**
> … a flow-matching policy predicts relative joint motions for each node, enabling control across robots with different degrees of freedom and kinematic configurations.

Omnidirectional/holonomic embodiment × flow-matching, as an external portal.

**D3. `bayt-al-hikma/socratic-operator-seminar/lean_pilot1_theorems/S150Pilot1Theorems/Topic2ValveKhipu.lean` (`Topic 2 (aletheion)`, Portal S150)**
Core definition (`:17-20`):
```lean
def valveStep (lo hi : Int) (cur : Bool) (v : Int) : Bool :=
  if v ≥ hi then true
  else if v ≤ lo then false
  else cur
```
Theorem names (verbatim): `t2_valve_bounded_chatter_tv_universal`, `t2_valve_zero_chatter_when_tv_lt_band`, `t2_valve_strict_deadband_zero_flips`, `t2_valve_flips_le_hi_plus_lo_hits`. Transcript (`pilot1_transcripts/topic2_aletheion_turns.json:256`):
> Passive float-valve hysteresis with exact band lo<hi yields the purely combinatorial chatter bound F <= H+L and F <= 2*min(H,L)+1 (flips …)

Why paused: pilot seminar; it treats hysteresis "only as a combinatorial dead-band automaton" with explicit no-energy-claims disclaimers.

### E. Cert-operator libraries (exact companions, under `Projects/` and staged in `scratch/`)

| Repo | Verbatim anchor | Why it matters here |
|---|---|---|
| `diffusion-ddpm-ddim-noise-schedule-certs` (`README.md`) | "At fixed noisy input the velocity MSE per unit clean MSE is $1+\mathrm{SNR}=1/s_t^2$. It diverges at the clean endpoint." | Exact DDPM/DDIM posterior algebra, 136 steps/4 schedules, 816 DDIM cases |
| `diffusion-ddim-noise-schedule-certs` (`scratch/pr_stage_w18gap3_stack/certs/diffusion/…`) | "checks Gaussian posterior algebra, deterministic oracle trajectories and the effect of residual terminal signal" | Same operator family, W18 staging |
| `fokker-planck-langevin-fluctuation-certs` (`README.md`) | "A stationary density can carry a persistent probability current. … the cycle ratio is $8$, and the entropy production rate is $\log 2$" | Non-reversible diffusion: stationary current + entropy production (Hodge cycle) |
| `graph-flow-matching-certs` | "A feasible flow proves a lower bound. A cut of the same value proves optimality." | Max-flow/min-cut witnesses, 89 examples |
| `network-flow-maxflow-mincut-certs`, `circuit-kirchhoff-tellegen-certs` | Kirchhoff/Tellegen conservation kernels | The conservation bedrock of Portal 210 |
| `control-kalman-riccati-certs` | Riccati/filter generators | Closed-loop control side |
| `heat-diffusion-cranknicolson-certs` | Heat equation CN scheme | Continuous diffusion side |

Why paused: these are operator libraries, each self-contained. None of them was ever composed with the PLC/latch layer.

---

## 2. Clustered Concept Map — What Raz Was Reaching For

**This section is reconstruction from the recovered fragments, not a verbatim PI statement.**

The recovered material coheres into one object: a **hybrid controlled-flow system on a graph, driven by a synchronous global scan clock, with memory.** Six threads:

1. **Flow is conserved and directionless before it is a pipeline.** Portal 210's `B_ext^T I_ext = 0` and S170's Kirchhoff witnesses say that copy/broadcast/fan-out is not creation; it is conserved charge drawn from a supply manifold. In neural terms: attention broadcast does not create information, it routes it under a conservation law. `omnidirectional` means the graph edges can carry flow *either way* depending on downstream pressure (backpressure), unlike the causal DAG of AR attention.

2. **Valves are per-edge/per-coordinate control authority.** The pilot-valve MOSFET, the conical float-valve, the Darwin–Forchheimer diode and the Tesla valve are all *local conductance* elements $g_e(t)$ with saturation and asymmetry. The neural counterpart is a per-coordinate gain $g_i(x,t)\in[0,1]$ on a vector field. The PI's "omnidirectional proportional flow valve" operator is exactly this.

3. **PLC logic is the discrete layer on top of the continuous flow.** The scan cycle `Read-All → Compute → Commit-All`, the SR latch, the `TON/TOF` timer, the interlock and the watchdog are a *state machine with memory* $(\ell_{k+1} = g(x_k,\ell_k))$ layered on $x_{k+1}=f_{\ell_k}(x_k)$. S173's scorecard is the fully worked-out instance (anti-windup, hysteresis + dwell, tracked override, `2oo3` voting, `SafeHalt`).

4. **Hysteresis is what makes a latch stable.** Every recovered ancestor independently converged on a deadband: the siphon latch ($\Delta h > 0$), `HYST_2` + `MIN_ONTIME` dwell, S118's `TIER1_SEC_DEADBAND_HOLD` + `64`-epoch latch, the Bayt al-Ḥikma bounded-chatter TV law $(F \le H+L,\ F \le 2\min(H,L)+1,\ (F-1)(hi-lo) \le TV)$, and the PI's own "SR-latch hysteresis anti-Zeno" operator. A latch without a band is a chatter oscillator (Zeno).

5. **Horology and optimal control are the same clock-and-budget story.** Horology contributes *timing* (escapement impulse, phase symmetry, orbit averaging, compensation); F1/vehicle contributes *budget allocation* (KKT co-state water-filling, covering radius, friction circle, inerter). Both are about *when* to inject energy and *how much* per cycle. The `H4` Harrison quadratic-compensation story and the `F3` co-state story are duals: a nullspace that cancels first order but not second, and a budget split by marginal cost.

6. **The "medium" is the substrate that carries the state.** `S258`'s "effective computation rate is determined by the impedance of the physical medium holding the state", `HWI-380.7`'s fluid hypersphere on a stateful CA grid, `HWI-380.6`'s diffusion-style operators, and `W10-OBS-23`'s "[J,D]=0, not diffusion, is the obstruction" all say: *the geometry of the medium (anisotropy, impedance, commutator) is the model*, not a container for it.

**The one-sentence reconstruction:** Raz was reaching for a **PLC-governed, omnidirectional, conserved flow medium** whose state is part-continuous (flow) and part-discrete (latched logic), clocked by a synchronous global scan, stabilized by hysteresis and hard interlocks, and budgeted by optimal-control co-states. The reason it fits diffusion is that diffusion's denoising loop *is already* the synchronous scan cycle over a global canvas, and its remaining deficiency is precisely the discrete logic layer.

---

## 3. Gap Analysis — Why Causal AR LLMs Blocked These Ideas, and What Changes in Diffusion / Flow-Matching

### 3.1 Structural roadblocks in causal AR LLMs (each traceable to a recovered operator)

| # | AR roadblock | Formal statement | Recovered ancestor it blocks |
|---|---|---|---|
| G1 | **Irreversible commit, no RESET coil** | The committed-prefix state $\ell_t$ is monotone: $\ell_{t+1}\succeq\ell_t$; no transition removes a commit. Errors are unreachable by later dynamics. | SR latch (S173), `TIER2_DED_ROLLBACK_LATCH64` (S118), contradiction reset (LPI-231 operator), Portal 4 "Latch" false null-equivalence |
| G2 | **No global scan cycle** | AR reads a causal prefix, not a simultaneous all-sensor snapshot; a global rung ("these 4 tokens satisfy an identity") can only be evaluated left-to-right, one token late. | `Read-All → Compute → Commit-All` (S173), scan cycle `33,333 ns` (S180c) |
| G3 | **One-way flow graph** | Attention mask is lower-triangular: information flows $i\to j$ only for $i<j$; the graph is a DAG with fixed edge directions. Omnidirectional routing (flow reverses when downstream pressure drops) is unrepresentable. | `B_ext^T I_ext` omnidirectional flow, backpressure (Portal 210), Hodge cycle space / Duato escape VC |
| G4 | **Fixed compute per token** | One forward pass per token regardless of convergence; no per-coordinate valve $g_i$. | Proportional valve (Portal 210/211), adaptive scan steps, S172 per-layer convergence speed |
| G5 | **Exposure bias** | Training never visits prefixes with errors; the field is undefined exactly on inference's post-mistake states. | Watchdog / SafeHalt / tracked override (S173) |
| G6 | **No physical interlock inside the tick** | Constraints are soft losses, enforced one token late and leaking at inference. | Hard interlock / CBF projection (PI operator), `SEL2_OF_3` fail-closed (S173) |

### 3.2 Which roadblocks vanish (or shift) in diffusion / flow-matching

| Roadblock | In diffusion / flow-matching | Evidence from the corpus |
|---|---|---|
| G1 irreversible commit | **Vanishes in principle, reappears by design choice.** Masked diffusion can re-mask (LLaDA/MDLM remasking), and continuous flow is a reversible ODE. But naive unmasking policies re-impose G1. This is exactly where a *latched* commit with a *reset coil* is needed. | `TR-LDM` per-cycle masked-diffusion supervision; `looped-flows` "stateful denoiser … recurrent state learns to carry computation across steps"; S118 latch |
| G2 no global scan | **Vanishes.** Denoising $t_K\to t_0$ is a synchronous map on the full canvas, exactly the PLC scan. | Portal 290/289, DDPM/DDIM certs |
| G3 one-way flow | **Vanishes.** Bidirectional attention and the score/velocity field are functions of the whole state; probability mass can move both ways along the continuity equation. | Portal 210 continuity $\partial_t\rho + \nabla\cdot(\rho v)=0$; Fokker–Planck stationary current |
| G4 fixed compute | **Vanishes.** Test-time steps $K$ are adaptive; per-coordinate convergence speeds differ. | `looped-flows` "more steps buy more computation"; S172 per-layer laminarity spread |
| G5 exposure bias | **Shifts.** The training objective is a denoising regression on a designed forward process, so all intermediate states are visited. But discretization error and schedule mismatch replace it. | DDPM/DDIM certs: "Rounding $1-\beta$ to binary32 … gives $2^{-23}$ at $\beta=10^{-7}$ and zero at $10^{-8}$"; the terminal-SNR obstruction |
| G6 no interlock | **Shifts to geometry.** A hard interlock becomes a projection onto $\{h(x)\ge 0\}$ or a tangent-cone constraint at every step; the remaining problem is non-differentiability and Zeno. | PI operator "Control-Barrier tangent-cone projection"; omni-roller Kamm window; RMSNorm radial projector $I-\hat x\hat x^\top$ |

### 3.3 The precise opening

The AR model has a **monotone latch with no reset** (G1) and **no global snapshot** (G2). Diffusion supplies G2 for free and supplies reversibility, but it currently ships **without G1's logic layer**: its commit is either continuous (no latch) or naive unmasking (irreversible latch). The recovered corpus contains *every* component of that missing layer already verified separately:

- latch + hysteresis + dwell + watchdog: **S118 + S173**
- hard interlock / projection: **PI CBF operator + omni-roller Kamm + RMSNorm radial projector**
- omnidirectional flow with backpressure and conservation: **Portal 210 / S170**
- anisotropic per-coordinate diffusion necessity: **W10-OBS-23**
- scan-cycle scheduling across timescales: **Portal 210 Mechanism C**
- min-jerk flow schedule: **M3**

That is why the PI's intuition clicks now and did not before: each half existed, but no model had both halves.

---

## 4. Top Unpulled Gems Ready to Braid With `W19-FLOW-FLASH-FRESH` and `W19-DIFFUSION-PORTAL`

Ranked by (a) exactness already verified, (b) directness of the bridge, (c) how unpulled it is.

1. **SR-latch hysteresis anti-Zeno with the exact bounded-chatter TV law.**
   Sources: S118 `TIER1_SEC_DEADBAND_HOLD`/`TIER2_DED_ROLLBACK_LATCH64` (`REPORT_S118…:39-46`) + Bayt al-Ḥikma `t2_valve_bounded_chatter_tv_universal` (`Topic2ValveKhipu.lean:146`) + PI operator `SR-latch hysteresis anti-Zeno`.
   Braid: Flash's **Architecture A** confidence-latch coil $L_i^{(k)}$ with $(\theta_{\text{set}},\theta_{\text{reset}})$ and dwell $\tau$ gets an *exact* anti-chatter guarantee: $(F-1)(\theta_{\text{set}}-\theta_{\text{reset}}) \le TV$, $F \le H+L$, $F \le 2\min(H,L)+1$. This is the missing theorem for reversible unmasking.

2. **Scan-cycle semantics with watchdog, tracked override, slew limit and `2oo3` voting.**
   Sources: S173 (`FT_PIWL`, `HYST_2`+`ACTUATOR_PUMP`, `OverrideLoop`, `FT_RMP`, `SEL2_OF_3`, `SafeHalt`) + S180c `ScanCycle` `33,333 ns`.
   Braid: the exact `Read-All → Compute → Commit-All` contract and its obstruction `O-SC1` (TMR fails under common-mode monoculture) is the safety envelope for any diffusion scan loop; `FT_RMP`'s $K_R \le \Delta V_{\max}/L_{\mathrm{rail}}$ is the step-size bound for DiT integration.

3. **Tangential anti-windup on a norm ball ↔ radial annihilation ↔ control-barrier projection.**
   Sources: `Φ_AW` in `DOSSIER_PLC_FLOW_CODE.md:119-126` + RMSNorm resolvent $I-\hat x\hat x^\top$ (Flash's grounding receipt) + PI operator `Control-Barrier tangent-cone projection`.
   Braid: one exact operator family — project the update onto the tangent cone, freeze outward radial accumulation on saturation, keep tangential optimization. It simultaneously solves latch windup, CBF safety and RMSNorm radial geometry.

4. **Coupled pilot-valve Kirchhoff flow with backpressure and a Hodge/Braess cycle guard.**
   Sources: `DOSSIER_FLOW_CONTROL.md:40-81`, S170.
   Braid: Flash's **Architecture B** valve matrix $G_\phi$ driven by curvature/SNR backpressure; the Čech holonomy $\omega(c)=c^\top R f$ is a *divergence-free guard* on the velocity field, and Braess unmasking ($3/2\to2/1$) is the exact statement that adding a shortcut can slow the flow — a cautionary theorem for extra attention edges.

5. **Anisotropic (matrix) diffusion is mandatory; equal diffusion cannot break symmetry.**
   Sources: `W10-OBS-23`, `p2_equal_diffusion_turing_impossible`, `p2_turing_instability_necessity`.
   Braid: per-coordinate valve/noise schedule $D=\mathrm{diag}(d_i)$ must **not commute** with the score Jacobian $J$. Exact necessity: $d_v j_{11} + d_u j_{22} > 0$, $d_u \ne d_v$, $j_{11}j_{22}<0$. This is the precise reason an isotropic diffusion schedule is provably unable to differentiate symmetric experts/coordinates.

6. **Conical float-valve Banach contraction + concentric-siphon hysteresis latch.**
   Sources: `DOSSIER_FLOW_CONTROL.md:125-126`, S170 `EXP-Q62c`.
   Braid: a level governor with exact contraction $L=1/4$ to $h^*=4$ and a latch with exact gap $\Delta h = h_{\text{crit}} - h_{\text{break}}$. This is a ready-made *stable* latch/reservoir primitive with both a limit-cycle obstruction ($|T'|=2$) and a hysteresis obstruction.

7. **Minimum-jerk quintic flow schedule.**
   Source: `UNIVERSAL_JERK_PROBE.md:22,145-168` (`M3` unanimous `5/5` over `Linear_RF`, `VelReg`, `AccReg`, `Cubic_Hermite` on 2D Rings/Checker/8D Shells).
   Braid: replace the linear rectified-flow time map with $s(t)=10t^3-15t^4+6t^5$; it is the PLC motion-control S-curve applied to the probability path, with exact Euler–Lagrange conservation in Lean.

8. **Smith inerter: relative-acceleration damping with exact common-mode invariance.**
   Sources: `studies/f1-hypercar-operators-v1` `F4` (`KG-F1-4` `8.79x` peak drop, `0` common-mode drift), `PORTAL_GW_QHW_DEC06.md`.
   Braid: in a flow model, damping must act on the *relative* velocity $v-v_{\text{ref}}$ and leave the common mode (total probability) invariant: $F=b(\ddot x_1-\ddot x_2)$, $F_1+F_2=0$. That is exactly a conservative damping term for diffusion that cannot leak mass.

9. **Three-timescale decoupled control with exact separation ratios.**
   Source: `DOSSIER_FLOW_CONTROL.md:100-112` ($256/1$, $3000/1$, $1875/16$; `OBS-S115-01` cured by $f_c\tau<1/6$).
   Braid: diffusion scan tiers — inner denoise tick, epoch latch/EWMA, outer schedule/OPF. The exact failure mode (sampling a fast loop too slowly injects a blind window) is a design theorem for adaptive-step diffusion with a controller.

10. **Horology `O1`–`O6` and `H1`–`H4` as schedule/compensation operators.**
    Sources: `studies/horology-operators-v1`, `PI_IDEAS_LEDGER.md:11`.
    Braid: `H1` orbit averaging = group averaging over a symmetry orbit (exact harmonic annihilation); `H2` Stern–Brocot = exact rational step-size synthesis (better than dyadic at equal budget); `H3` Airy phase symmetry = symmetric impulse about the apex; `H4` Harrison 3-term = curvature-aware compensation (the third material annihilates the quadratic term that the second cannot). `H2` and `H4` are directly useful for diffusion noise schedules; `H1` for equivariant denoisers.

11. **Holonomic full-rank actuation: nullspace projector, minimum-slip, Kamm window.**
    Sources: `studies/omni-roller-operators-v1` `R1`–`R4`, `282 []` Lean.
    Braid: per-coordinate diffusion control with an exact nullspace decomposition $P_{\text{row}}\oplus P_{\text{ker}}$, a minimum-slip energy theorem ($\|J^+v+\alpha n_0\|^2 = \|J^+v\|^2+4\alpha^2$), and a hard Kamm feasible window for step sizes.

12. **Looped recurrent state as scan memory.**
    Sources: `looped-flows` (stateful denoiser, shared noise), FERN zero-anchor looped LM, TR-LDM weight-tied $(z,y)$ alternation, Portal 602 "Looped LLM = Finite Mixture".
    Braid: carry $\ell_k$ (the latch/summary state) across scan cycles rather than re-deriving it; this is the PLC memory table.

13. **Categorical cybernetics as the typed language.**
    Source: Portal 521 (`Para(Optic)`, GD lens, selection relations, Nash laxator).
    Braid: gives a compositional type theory for bidirectional controllers with parameterization and feedback, which is exactly the wiring diagram of a PLC-governed flow model.

14. **Fokker–Planck stationary current / entropy production as the cycle diagnostic.**
    Source: `fokker-planck-langevin-fluctuation-certs` (uniform stationary density with persistent current $1/3$ per clockwise edge, cycle ratio $8$, entropy production $\log 2$).
    Braid: a diffusion with a latch cycle can carry persistent probability current even at stationarity; Hodge decomposition separates gradient flow from cyclic circulation, matching Portal 210's $\omega\ne0$ holonomy.

15. **Benamou–Brenier action as the flow-matching metric.**
    Sources: S172 `E_BB` (`8.87x` lower for HoloSphere), `track-s37` OT.

---

## 5. Honest Gaps

1. **`ladder logic` (PLC sense): ZERO prior literal hits.** The only pre-W19 occurrence of the phrase on disk is `publish/aletheia-corpus/transcripts/peer-weaver/transcript_full.jsonl:3408`, where it is a code-review phrase ("surviving-ladder logic") about a Python conditional, not PLC ladder logic. The remaining hits are the current W19 prompt/log echoes (`w19_lpi232_interpose_nano.log`, `w19_flow_savant_archaeology.log`). Closest genuine ancestor: the IEC 61131-3 Structured Text rungs quoted in `DOSSIER_PLC_FLOW_CODE.md` §3 and the `valveStep` hysteresis automaton in `Topic2ValveKhipu.lean`.
2. **`flip-flop` (logic-latch sense): essentially ZERO.** One incidental comment, `track-s118-holosphere-silisense-razor-loop/test_holosphere_razor_r5.py:175` ("R1 anti-flip-flop"). The genuine latch expositions are `TIER2_DED_ROLLBACK_LATCH64` (S118) and the sr-latch mechanics in the PLC dossier; the word itself was rarely used.
3. **`omnidirectional flow`:** literal phrase exists only in the Portal 210 dossier/PREREG title and its echoes ("Automated Omnidirectional Flow Control Systems", `DOSSIER_FLOW_CONTROL.md:1`), plus `omnidirectional` holonomic wheels in the omni-roller study. There is no earlier full theory under that name; Portal 210 *is* the first.
4. **`scan cycle`:** literal hits are confined to the PLC flow work (Portal 211, S173, S177, S180c). The deep statement is in `DOSSIER_PLC_FLOW_CODE.md` §3 Mechanism 4.
5. **`escapement`:** genuine but thin — `LPI-01` "Airy $S^{d-1}$ escapement", `HorologyOperators.lean:2082` ("Section 4 (O4): Airy's Escapement Phase-Symmetry Theorem"), `horology_benchmarks.py:525`. No other escapement exposition was found.
6. **`Documents/aletheia/`: 0 hits** for the entire cluster. Nothing was buried there.
7. **Gemini brain archive:** `1,998` `transcript.jsonl` scanned. `34` contain cluster terms, but they contain **no `USER`-sourced messages at all** (only `MODEL` and `SYSTEM`), and every hit is worker traffic about the S170–S177 / Portal 210–211 work. **No older, lost PI brainstorm was recovered.** If the original conversation happened before this workspace, it is not in this archive.
8. **`PLC` literal-hit false positives, explicitly excluded:** `PaperLib/Analysis/AlmostPeriodic/PiecewiseLeftCont.lean` (PLC = piecewise left-continuous function space), the TFNP complexity class in `portal_lsernau_abc_lean/.../plc-contains-ppp-and-ramsey.md` (PLC = polynomial long choice), and tokenizer-vocabulary hits. These are not programmable logic controllers and are not counted as hits.
9. **`hysteresis` is abundant but almost never neural:** `4,091` occurrences in the brain archive and many on disk (Schmitt triggers, quantization deadbands, thermal governors, `HYST_2`). The recovered neural uses are: S118's razor latch, the Bayt al-Ḥikma automaton, and the Turing matrix-diffusion parity theorems. No prior file applies hysteresis to a diffusion sampler's commit rule.
10. **No prior file combines `diffusion model` with `latch` / `hysteresis` / `scan cycle` as a synthesis.** The nearest are `HWI-380.6` (diffusion-style weight operators), `W10-OBS-23` (matrix diffusion), the `looped-flows`/`TR-LDM`/`SlimFlow` portals, and the diffusion cert repos. The PLC-latched diffusion synthesis is genuinely new at `LPI-231`.
11. **Homonym warning (anti-smuggling):** Portal 4's "Latch" is an epistemic-capture latch, not a logic latch. "Governor" appears in several unrelated senses (Watt governor, thermal governor, `aletheia_flow_governor.py`, `langchain-knowledge-factory-governor`). "Flow" spans probability flow, network flow, laminar/optimal-transport flow and reasoning flow. I have kept them distinct above rather than merging them.
12. **`cybernetics`:** genuine hit is Portal 521 (categorical cybernetics) plus `3` brain-archive echoes. No first-party cybernetic model was found.

---

## 6. Bottom Line

The PI's memory is substantiated, but not under the literal words. On disk there is a **complete, separately verified toolkit** for a PLC-governed omnidirectional flow medium: the flow/backpressure/Kirchhoff theory (Portal 210, S170), the PLC scan/latch/hysteresis/interlock/override/voting layer (Portal 211, S173, S118), the clock/compensation/optimal-budget layer (Horology `LPI-01`, F1 `LPI-02`, vehicle/aero/omni-roller), the anisotropic-medium necessity theorem (`W10-OBS-23`), and the diffusion-side exact operator libraries (DDPM/DDIM, Fokker–Planck, flow-matching, Kirchhoff, max-flow). What is missing is the **join**: nobody had yet put the discrete latch layer on top of the diffusion scan cycle. That join is exactly `LPI-231`.
