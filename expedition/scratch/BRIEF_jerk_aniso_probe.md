# Brief: SOP-12 Auto-Dispatched Probe — Jerk-Smoothed Anisotropic Friction (JSAF-Opt) & Multi-Part Bio-Coupling

**Role:** Higher-Order Geometric Optimizer Engineer (`jerk-aniso-probe`)
**Output Report:** `$HOME/Projects/expedition/scratch/JERK_ANISO_PROBE.md`
**Script:** `$HOME/Projects/expedition/scratch/probe_jerk_aniso_opt.py`

## PI Hypotheses (SOP-12 Auto-Dispatched — Zero Confirmation Wait!)
1. **Jerk-Smoothed Anisotropic Friction (`d³x/dt³`):** In `scratch/probe_bio_locomotion_opt.py`, `OpA` (Anisotropic Snake `μ_⊥ ≫ μ_∥`) crushed rotated valleys (`L1`) and hit `#1` `93.2%` `val_acc` on `L3B` Mini-MLP, **yet failed `L3A` (`117°` sharp turn)** because anchoring friction to velocity `v_t` suffers infinite jerk (`d³x/dt³`) at sharp corners. **Hypothesis:** Allow sharp vector turns in velocity `v` and acceleration `a`, while **smoothing/bounding JERK (`j = da/dt = d³x/dt³`)** to pre-rotate & adapt the anisotropic glide frame (`C²` clothoid / Flash-Hogan minimum-jerk steering) — making anisotropic friction gains **stick across sharp corners**!
2. **Multi-Part Coupled Bio-Dynamics (Anti-Oversimplification):** Real biological mechanisms are ensembles of coupled moving parts (not 1 isolated equation). Test whether **multi-part coupling** (e.g. `JSAF` anisotropic friction + `Strouhal` transverse-energy thermostat + `Sidewinder` yield guard) strictly beats isolated single-equation versions across ALL regimes (`L1` ravine, `L2` noisy saddle, `L3A` `117°` sharp corner, `L3B` `626p` Mini-MLP, and `A2` Yielding media)!

## Objectives (Laws 2, 2b, 3, 4, 5 — Exact Parity with `probe_bio_locomotion_opt.py`!)
1. **Inspect `scratch/probe_bio_locomotion_opt.py` (`<=120L` slices)** to match the **EXACT** `L1` (`κ=10⁴` rotated ravine), `L2` (noisy saddle), **`L3A` (`117°` sharp shift)**, and **`L3B` (`626p` Mini-MLP)** problems, seeds (`0..4`), and gradient-call budgets — ZERO moving the goalposts!
2. **Design & Benchmark 6 Fairly Tuned Arms (`5` seeds, identical grad-eval budget, fair LR grid, `O(d)` rotation-invariance check!):**
   - **Arm 1 (`OpA_Vel_Snake`):** Original velocity-anchored Anisotropic Snake (reproduce its `L3A` failure + `L1`/`L3B` strength!).
   - **Arm 2 (`OpA_Acc2_Control` — 2nd-Order Ablation Control!):** Acceleration-smoothed anisotropic frame (`2nd` derivative only — isolates whether **3rd-order Jerk** specifically beats 2nd-order Acceleration!).
   - **Arm 3 (`JSAF_Opt` — PI's 3rd-Order Jerk-Smoothed Anisotropic Friction):** Track `(x, v, a, j)` with **exact minimum-jerk / `C²` clothoid frame adaptation**:
     - Allow rapid angular rotation of `v` & `a` while clamping/smoothing jerk `j_t = a_t − a_{t-1}` (`||j_t|| <= J_max` or exponential minimum-jerk filter) AND **dynamically relaxing transverse drag `μ_⊥` proportionally to predicted jerk/curvature impulse** (so the glide frame swings cleanly through `117°` turns and immediately re-locks anisotropic thrust on exit!).
     - Verify `O(d)` rotational invariance (`<= 1e-13`) so it stays **immune to `bent_4` orthogonal gauge rotations**!
   - **Arm 4 (`Coupled_BioEnsemble` — Multi-Part Coupling!):** Couple `JSAF_Opt` + Strouhal oscillation-to-progress lock + `Sidewinder` yield-stress gate (testing PI Insight #2: does multi-part coupling cure single-mechanism failure modes across `L1 + L2 + L3A + L3B + A2 Yielding`?!).
   - **Arm 5 (`OpC_Shark`):** Existing best PI locomotion operator from `#6292`.
   - **Arm 6 (`Tuned AdamW` + `Tuned Nesterov`):** Gold-standard baselines!
3. **Honest Kill Gates:**
   - **Gate 1 (Corner Rescue on `L3A` `117°` Shift):** Does `JSAF_Opt` strictly rescue `OpA_Vel_Snake` on `L3A` (`5/5` seeds) AND beat `OpA_Acc2_Control` (proving jerk > accel) AND beat/match `Tuned AdamW` & `Nesterov`?
   - **Gate 2 (Zero Regression on `L1` & `L3B`):** Does `JSAF_Opt` KEEP `OpA`'s `L1` rotated-ravine speed AND `L3B` `93.2%+` Mini-MLP accuracy?
   - **Gate 3 (All-Terrain Champion):** Does `Coupled_BioEnsemble` achieve the highest geometric-mean / cross-arena win rate across ALL 5 regimes (`L1`, `L2`, `L3A`, `L3B`, `A2 Yielding`)?
   - Report exact numbers & honest `PASS` / `PARTIAL` / `FALSIFIED` verdicts!

## Constraints
- Strict CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU (`K-06`), **DO NOT edit `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, or `AUDIT_LOG.md`**.
- Clean script passing `python3 -W error -I -B` (`0` bare asserts, `0` warnings).
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/JERK_ANISO_PROBE.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with path, SHA-256, exact `L1/L2/L3A/L3B/A2` scoreboard for `JSAF_Opt` vs `OpA_Vel` vs `OpA_Acc2` vs `Coupled_BioEnsemble` vs `AdamW/Nesterov`) + `swarm_wait(since=6292)` in the same turn.
