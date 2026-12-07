# Mission: Steelman, Preregister (`SOP-12`), & `$0` Blind-Verify Dual-Center Interoceptive-Neuromodulatory Pathway-Gating Architecture (`EXP-DUAL-CENTER-NEUROMOD-GATE`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
HARD RULE (`H4`): ZERO Claude calls (ML/arch/RL domain). Strictly CPU (`$0`, `CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`) so local RTX 3080 stays 100% free for `brev-siliqwen4-b2pro`!

## PI Insight (2026-12-04)
"The human brain computes efficiently by having subconscious contextual awareness. Through hormonal triggers & responses, various pathways in the brain are open vs closed. Afaik it is the heart and its own set of neurons that control this, so there's two compute centers? What if we try to design parallel to this architecture?"

## Mandatory Aletheia Method Steps (Laws 1-5 + SOP-12/16/19/22)
1. **Honest Bio-Grounding + Stage A/B Stripping (`Law 5` + `SOP-19` + `SOP-16`):**
   - Ground honestly: Heart ICNS (~40k neurons, baroreceptors, vagal afferents, ANP/BNP) + brainstem/hypothalamic neuromodulatory axis (LC-NE tonic/phasic, ACh, DA, 5-HT, HPA) form a **Slow Low-Bandwidth Always-On Interoceptive-Neuromodulatory Controller (Center 2)** coupled to the **Fast High-Bandwidth Sparse Neocortex (Center 1)** via low-dimensional **volume-transmission conductance gates** that physically OPEN vs CLOSE fast pathways.
   - Run Turn-0 `portal_ingest_interpose.py` across all 7 pillars + `Foundation-0/bayt-al-hikma` (`SOP-16`, `OWN_TERMS_FIRST`, zero forced mysticism!).
   - Honest `N0` prior-art accounting: FiLM (Perez 2018), HyperNetworks (Ha 2016), Mixture-of-Depths (Raposo 2024), Neuromodulated Plasticity (Miconi), System 1/2, Active Inference (Seth/Friston). Isolate what is genuinely testable & potentially `N1`: **coupled tonic-leaky + phasic-`D^3`-reset dual-center conductance gating with somatic/hardware telemetry + gradient-isolated inhibitory brake**.
2. **Preregistration (`SOP-12` BEFORE running experiments!):**
   - Append `EXP-DUAL-CENTER-NEUROMOD-GATE` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
   - Write `$HOME/Projects/expedition/scratch/PREREG_DUAL_CENTER_NEUROMOD.json` (with exact hypotheses `H1..H3`, arms, iso-param matching, seeds `0..4` dev / `10..14` & `20..24` zero-peeking blind, and explicit KILL gates!) and log timestamped SHA-256 in `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
3. **Zero-Peeking `$0` CPU Benchmark (`scratch/probe_dual_center_neuromod.py`):**
   - Strict `0` bare `assert`s, `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`), `>=8` domain-valid `R5` negative controls.
   - **Arm Comparison (strictly iso-parameter / iso-overhead budget!):**
     - `A0_Dense`: All pathways open (baseline upper quality, max FLOPs/PCIe).
     - `A1_Memoryless`: Iso-param per-token memoryless router/gate (`tau=0`, MoD/FiLM baseline).
     - `A2_PureTonic`: Dual-center slow leaky hormone state (`tau_med`, `tau_slow`) WITHOUT phasic reset (explicitly tests whether hormonal inertia causes abrupt context-switch lag!).
     - `A3_TonicPhasicD3`: Dual-center **Tonic leaky + Phasic `D^3`/surprise startle-reset** controller (`Center 2` drives MoE cluster open/close + lookahead cache prefetch + depth gate `K=1..2`).
     - `A4_DecoupledBrake`: Gradient-isolated / autonomous `Center 2` inhibitory brake (`ANP/vagal + Hodge-Curl + D^3`) vs `A4_Coupled` (end-to-end joint-trained brake) under adversarial RL reward-hacking pressure (`T1` analog).
   - **Three Concrete Stress Regimes (dev `0..4`, blind `10..14` & `20..24`):**
     1. **Regime-Switching Paged-Pathway Compute (`B2 Pro` MoE/PLE analog):** Measure iso-loss FLOPs saved, cold-pathway thrashing / PCIe misses, and **abrupt topic-switch recovery lag** (`EN -> Code -> Arabic` shocks).
     2. **Adversarial RL Self-Subversion (`HALO`/`T1` analog):** Test whether fast Center 1 learns to suppress/bypass a coupled brake (`A4_Coupled`) vs. failing to bypass an isolated Center 2 brake (`A4_DecoupledBrake`), plus null-tax check on benign tasks.
     3. **Interoceptive / Somatic Budget Stress (`RTX 3080` thermal/VRAM pressure analog):** Test smooth graceful pathway closing under rising somatic load vs cliff-edge OOM/drop.
   - **Honest Kills Required:** Report any regime where `A1_Memoryless` ties/beats `A3` (e.g., i.i.d. stationary tokens with zero temporal correlation — `A3` MUST NOT win on i.i.d. null!) or where `A2_PureTonic` suffers severe switch lag!
4. **Forward-Unlock (`SOP-22` `U-1..U-5`) & Clean Hygiene:**
   - Map concrete architectural blueprint for integrating Center 2 into **`SiliQwen-4` v2** (prefetching cold experts & `SLQW4PLE` pages ahead of misses + adaptive `QSA`/`SiliLoop` gating) & **HALO Flagship #1** (decoupled autonomic safety controller).
   - Write full report to `$HOME/Projects/expedition/scratch/DUAL_CENTER_NEUROMOD_EXPEDITION.md` (`audit-check --safety-scan --include-host-hygiene PASS` on report, script, JSON, prereg; update `AUDIT_LOG.md` with verdict!).

## Output
Post `<=8L / <=1,500 B` `[done]` summary to `@coordinator` with honest `H1..H3` blind verdicts, exact iso-param FLOPs / PCIe-miss / switch-lag / anti-subversion deltas, honest kills (i.i.d. null, pure-tonic lag), and receipt paths + SHA-256, then `swarm_wait`.
