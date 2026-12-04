# Brief: SOP-12 Exact-Operator Probe — Harmonic Gauge Fixing (G_free Minimum-Strain "Beauty Projection")

**Role:** Gauge Geometry & Optimization Probe Engineer (`harmonic-gauge-probe`)
**Output Report:** `$HOME/Projects/expedition/scratch/HARMONIC_GAUGE_PROBE.md`
**Script:** `$HOME/Projects/expedition/scratch/probe_harmonic_gauge_fix.py`

## PI Hypothesis (SOP-12 — Exact Operator Formulation)
> Using geometric "beauty" principles (isotropy, balanced norms, `C²` depth smoothness, minimal internal strain) to smooth out internal geometrical inefficiencies in a neural network yields unexpected functional gains.

## Exact Mathematical Test (`EXP-HARMONIC-GAUGE-PRECOND`, `$0` CPU, 5 Seeds)
Exploit a rigorous mathematical fact: **a neural network's forward pass is invariant (`|Δf| < 1e-13` FP64) to its exact symmetry group `G_free` (positive diagonal rescaling across homogeneous/ReLU/SwiGLU/RMSNorm pairs + orthogonal basis rotations across residual/linear streams), WHEREAS downstream `NVFP4`/INT4 quantization, AdamW/SGD/LoRA fine-tuning, and pruning are NOT gauge-invariant!**

Build a clean, deterministic CPU-only Python/NumPy (`python3 -W error -I -B`, `0` bare asserts, `CUDA_VISIBLE_DEVICES=""`) experiment across **`5` seeds (`0..4`)** on a multi-layer network with realistic pretrained-like gauge imbalance (e.g., 4-layer ReLU/ReLU² + RMSNorm/residual MLP or mini-Transformer pre-trained on Task A, then adapted to shifted Task B via AdamW & LoRA + evaluated under `NVFP4`/INT4 PTQ):

At Step 0 of Task B, construct **4 STRICTLY FUNCTION-IDENTICAL arms** (verify `max |f_arm(x) - f_base(x)| < 1e-12` on held-out probes — hard fail if violated!):
1. **Arm A (`Raw Pretrained Gauge` `θ_0`):** Unmodified trained weights.
2. **Arm B (`High-Strain Ugly Gauge Control` `g_ugly · θ_0`):** Same exact function (`<1e-12`), perturbed along `G_free` to higher layer-norm imbalance & non-isotropic channel spikes.
3. **Arm C (`Harmonic Diagonal + Orthogonal Beauty Gauge` `g* · θ_0`):** Exact same function (`<1e-12`), projected strictly along `G_free` to minimize internal geometric strain:
   - Exact geometric-mean / Sinkhorn diagonal norm balancing across every coupled `(W_in, W_out)` pair (eliminating layer-to-layer conditioning cliffs & scale shear), PLUS
   - Orthogonal `bent_4` / Walsh-Hadamard / Procrustes inter-layer basis smoothing (eliminating channel PAR outliers & aligning adjacent layer spectra!).
4. **Arm D (`Random Orthogonal/Diagonal Null` `g_rand · θ_0`):** Matched `G_free` random transform (isolates deliberate minimum-strain smoothing from mere random basis change!).

## Measurements & Honest Kill Gates (5 Seeds, Paired Win-Rate + Mean ± Std)
1. **Exact Function Preservation Check:** `max |Δf_0| < 1e-12` across ALL 4 arms (hard gate).
2. **PTQ Gain (`NVFP4` / `INT4` `ΔLoss`):** Does Arm C strictly beat Arm A, Arm B, and Arm D across `>=4/5` seeds?
3. **Unexpected Downstream Adaptation Gain (AdamW Fine-Tuning AND Rank-4 LoRA Fine-Tuning on Shifted Task B):**
   - Same optimizer, same learning rate grid (`test 3 LRs` so results aren't a single-LR artifact!), same batch order.
   - Measure: (a) steps to target loss (convergence speedup), (b) final held-out Task B loss, (c) gradient conditioning / curvature smoothness (`C²` step stability), (d) forgetting on Task A!
4. **Honest Reporting:** Report exact numbers & `PASS` / `PARTIAL` / `FALSIFIED` honestly! Note specifically whether AdamW's adaptive normalization cancels diagonal scaling (while SGD/LoRA/quantization retain huge gains) or whether orthogonal/PAR + diagonal smoothing beats AdamW too!

## Constraints
- Strict CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU (`K-06`), **DO NOT touch `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, or `AUDIT_LOG.md`** (avoid racing `#6278`).
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/HARMONIC_GAUGE_PROBE.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with path, SHA-256, `max |Δf_0|`, and honest PTQ / LoRA / AdamW / SGD verdicts across 5 seeds) + `swarm_wait(since=6279)` in the same turn.
