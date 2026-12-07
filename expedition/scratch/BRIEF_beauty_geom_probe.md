# Brief: SOP-12 Exact-Operator Probes — Molecular/Sensory Geometry & "Beautiful" Neural Network Shapes

**Role:** Exact Biophysical & Neural Geometry Probe Engineer (`beauty-geom-probe`)
**Output Report:** `$HOME/Projects/expedition/scratch/BEAUTY_MOL_NET_PROBE.md`
**Scripts:** `$HOME/Projects/expedition/scratch/probe_mol_geom_oracle.py` & `$HOME/Projects/expedition/scratch/probe_aesthetic_net_shape.py`

## PI Hypothesis (SOP-12 — Steelman Before Falsifying, Law 2 + Law 5)
> Applying the perceptual/biophysical invariants of human-perceived "beauty" & satisfaction — spanning taste, smell, touch, neuromodulators (dopamine, oxytocin, adrenaline), honey bioactives, and THC vs cocaine vs caffeine — directly to **interaction physics, technical architecture, and the physical shape of the neural network itself** improves measurable functional performance.

## Objective 1 — `EXP-MOL-GEOM-ORACLE` (Honest Molecular-Geometry Stress Test, `$0` CPU)
Compute exact coordinate-free molecular graph & 3D/topological invariants (using pure Python SMILES/graph parsing or RDKit if installed in `$HOME/.venvs/aletheia-gpu` — check cleanly, fallback to exact molecular graph invariants computed from canonical SMILES/connectivity tables with zero external APIs!) across a **balanced 20-molecule set**:
- **PI Focus Set:** Dopamine, Adrenaline (Epinephrine), Oxytocin (macrocyclic disulfide ring + 3-res tail), Caffeine (planar rigid xanthine), Δ9-THC, Cocaine (bridged `[3.2.1]` tropane, 4 stereocenters), Honey bioactives (Methylglyoxal MGO, Pinocembrin, Chrysin, Quercetin).
- **Mandatory Adversarial Counterexamples (Law 3/5 — NO cherry-picking!):**
  - *Visually neat / ultra-symmetric LETHAL toxins:* Hydrogen Cyanide (`HCN`), Carbon Monoxide (`CO`), Benzene (`C6H6`), MPTP (rigid symmetric neurotoxin).
  - *Visually complex / asymmetric / high-chiral LIFE-SAVING medicines:* Paclitaxel (Taxol), Penicillin G, Morphine, Vitamin C (Ascorbic acid), GABA, Serotonin.
- Compute exact coordinate-free invariants for every molecule:
  1. Topological complexity (ring count, bridged/spiro ring flag, chiral centers, `Fsp3`, Wiener/Bertz-like branching entropy, rotatable bond fraction `f_rot`).
  2. **Conformational Pre-Organization (`1 - f_rot` + cyclization/rigidity)** vs **Planarity/Conjugation (`π`-fraction)**.
  3. **Receptor Kinetic Regime (literature biophysical ground truth — clearly tagged `anchor`):** reversible transient clearance (`k_off` fast / homeostatic) vs transporter jamming / covalent lock / toxic inhibition.
- **Honest Kill Gate:**
  - Test Hypothesis H1a (*naive visual simplicity/symmetry predicts beneficial bioactivity*): expect **FALSIFIED** by symmetric toxins (`HCN`, `CO`, `MPTP`) & asymmetric medicines (`Oxytocin`, `Paclitaxel`, `Penicillin`).
  - Test Hypothesis H1b (*exact structural-dynamical invariants: conformational pre-organization + targeted allosteric tail + self-clearing reversible kinetics vs jamming*): identify WHICH exact coordinate-free invariant actually explains the PI's intuition (e.g., why cocaine's bridged `[3.2.1]` tropane looks geometrically "strained/jagged" AND jams DAT outward-open, vs caffeine's rigid planar lock, oxytocin's entropic macrocycle, and honey flavonoids' planar `π`-resonance!).

## Objective 2 — `EXP-AESTHETIC-NET-SHAPE` (Live Neural-Network-Shape Controlled Experiment, `$0` CPU)
Design a clean, parameter-matched (`±2%` params!), seed-replicated (`seeds=0..4`, zero cherry-picking) CPU NumPy/PyTorch (`CUDA_VISIBLE_DEVICES=""`) benchmark testing whether **encoding the exact geometric beauty invariants directly into the SHAPE of a neural network** improves measurable function (generalization loss, OOD shift robustness, quantization resilience, and activation-collapse resistance) on a multi-frequency / compositional synthetic benchmark (e.g., modular arithmetic + multi-scale sensory signal reconstruction):
- **Arm 1 (`Standard Uniform`):** Plain uniform MLP/Transformer residual stack (baseline).
- **Arm 2 (`Anti-Beauty` negative control):** High-condition-number jagged width/layer scaling, non-reversible, unconstrained spectrum (verifies the metric responds to structural ugliness!).
- **Arm 3 (`Pre-Organized Core + Allosteric Tail` — Oxytocin/Caffeine + Cayley/Tight-Frame):** Orthogonal/Cayley energy-conserving core layers (zero entropic gauge waste) + low-rank sparse allosteric residual branches + `bent_4` isotropic basis mixing.
- **Arm 4 (`C² Smooth Depth + Self-Clearing Homeostatic Shape`):** Smooth `C²` spectral curvature across depth (penalizing layer-to-layer conditioning cliffs like benign `L20`) + multi-scale sensory filterbank input (`Merkel/Pacinian` frequency bands) + self-clearing homeostatic excitation-inhibition normalization (preventing "DAT-jamming" logit/activation saturation).
- **Honest Kill Gates:**
  - Compare across `5` seeds (`mean ± std`, paired Wilcoxon / win-rate): (a) held-out test loss, (b) OOD noise/shift robustness, (c) `INT4`/`NVFP4` post-training quantization `ΔLoss`, (d) effective rank / activation-jamming index.
  - Report honestly (`PASS` / `PARTIAL` / `FALSIFIED`) with exact numbers!

## Constraints
- Strict CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero local GPU touch (`K-06`), **DO NOT edit `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, or `AUDIT_LOG.md`** (avoid racing `neo-lab-ic-synthesizer`!).
- Clean scripts passing `python3 -I -B` (`0` bare `assert`s, `0` warnings).
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/BEAUTY_MOL_NET_PROBE.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with path, SHA-256, honest verdicts for H1a/H1b & Arms 1–4) + `swarm_wait(since=6278)` in the same turn.
