# Blinded Pre-GPU Adversarial Audit & Timing-Invariant Check (`FC-Net v1` Stage 1)

## Role & Constraints
- **Read-only audit** (DO NOT edit repo/source files; write ONLY your audit verdict to stdout).
- Inspect ONLY:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/FINAL_V1_ARCHITECTURE_SPEC.md`
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage1_genesis/architecture.py`
  3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage1_genesis/train_and_falsify_stage1.py`
  4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage1_genesis/run_stage1_gpu.sh`
  5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/ROUND2_UNIFIED_SYNTHESIS.md` (Section on `FC-Net v1` slow-clock prefetch `B >= ceil((L+1)/R)` & port-saturation `H = N(B/P-1)` and PTE degree-2 moment collisions)
- **DO NOT run GPU code or touch `door2_zeta_record`.** Pure static code inspection + exact mathematical/symbolic checks only.

## Audit Checklist (Adversarial — Find Every Real Defect Before a 40-min GPU Run!)
1. **Strict Baseline Parity & Anti-Cheat:**
   - Are `llama`, `qwen4_mini`, `fc_net`, `fc_rigid`, `fc_k1`, `fc_static` strictly iso-parameter, iso-optimizer, iso-data-order, iso-eval, and fair on wall-clock `slot_seconds=140`? Could `fc_net` cheat via hidden token lookahead, label leakage, teacher forcing misalignment, different loss normalization, or uncounted parameters/buffers?
2. **Causality, Train-vs-Stream Equivalence & Numerical Stability:**
   - Verify causality across every layer: fast `Householder-Delta` (`beta in (0,2)`), learned surprise clock (`C=4`), `R=16` batched frame compiler (4 local + 12 semantic views), double-Householder braked equilibrium (`jac_norm < 0.75`), and `CertifiedBlockArchive`.
   - Any risk of BF16/FP16 NaN, gradient vanishing/explosion, `autograd` in-place modification crash, OOM (`>7.5 GiB` VRAM on 8 GiB GPU at `B=16, T=256`), or silent dead branch on real GPU training?
3. **Timing & Moment-Collision Convergences (from `ROUND2_UNIFIED_SYNTHESIS.md`):**
   - Check whether `FC-Net v1`'s slow-clock prefetch / frame pipeline respects the exact stall-free buffer bound $B \ge \lceil (L+1)/R \rceil$ and port-saturation holding-time penalty $H = N(B/P - 1)$ (or specify the exact 1-line Stage-1/Stage-2 diagnostic to log).
   - Check whether `CertifiedBlockArchive` / fast-memory summaries avoid degree-2 moment non-uniqueness collisions (like PTE `{-3,1,2}` vs `{-2,-1,3}`) or whether a sound enclosure check catches them.
4. **Kill-Gate Sharpness (`KG-V1-1..6`):**
   - Are the kill gates in `train_and_falsify_stage1.py` genuinely falsifiable and logged cleanly into `stage1_gpu_results.json`, including `EXIT_VRAM_MIB < 50` / zero VRAM leak?

## Output Format (Concise, <= 60 lines)
- **VERDICT:** `PASS` | `PASS_WITH_MINOR_FIXES` | `BLOCK_PRE_GPU`
- **BLOCKERS** (exact `file:line`, minimal concrete fix, why it would invalidate or crash the GPU run)
- **NON-BLOCKING IMPROVEMENTS** (exact `file:line`, e.g. Stage-2 timing invariant / PTE diagnostic)
- **FAIRNESS & CAUSALITY PROOF SKETCH** (1-line verification per arm)
