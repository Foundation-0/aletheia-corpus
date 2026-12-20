You are executing Strike W5-A (LPI-207 / LPI-209): From-Scratch Controlled 2x2 Causal Disentanglement Experiment Testing Our W4-A Bedrock Discoveries + Architectural Primitive Payoff!

CRITICAL CONSTRAINTS:
- STRICTLY CPU-ONLY & OFFLINE (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`). Never touch GPU0.
- Wrap PyTorch runs in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- ...` (do NOT pass `--require-gpu-idle`).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
- ZERO bare `assert` statements in any Python code.
- Full 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical canonical JSON across all 3 runs!
- Keep wall time fast (~25-45s per full script run on CPU so 3x R4 runs finish in <2.5 min total!).

SCIENTIFIC QUESTION (DIRECTLY FROM `W4-A` OPEN BOUNDARIES):
In `W4-A` (`SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md`), we proved on pretrained models (`Qwen2.5-0.5B`, `SmolLM2-360M` vs `Hone-0-v2-600Cell-Muon-125M`) three dramatic differences:
1. **Entry Norm Ignition:** AdamW models start at tiny embedding radius (`||h_0|| = 0.43-3.29`) and suffer `13.8x-20.6x` Pythagorean inflation at `L0` (`sphere-lock` KL = `2.33-3.79 nats`), whereas `Hone-Muon` starts at `||h_0|| = 32.08` with `1.126x` inflation (`sphere-lock` KL = `0.0031 nats`).
2. **`W_O W_V` Distributed Symmetry:** AdamW models learn strong symmetric bias (`skew = 0.412-0.424`, `Re/Im = 4.1x-5.3x` vs fresh `0.4995`), whereas `Hone-Muon` stays nearly balanced (`skew = 0.4927`, `Re/Im = 1.88x`).
3. **Attn-MLP Radial Cross-Interference Sign Flip:** Trained AdamW models learn negative Attn-MLP radial cancellation (`-0.083 / -0.101`), whereas `Hone-Muon` learns POSITIVE radial reinforcement (`+0.235`), while all three learn negative write cosine (`-0.154 / -0.128 / -0.065` vs fresh `~0.000`).

**OPEN CAUSAL QUESTION:** On pretrained models, optimizer (`AdamW` vs `Muon`), embedding radius (`tiny` vs `shell-matched`), architecture, and training corpus are confounded! We now **causally disentangle** them in an exact controlled 2x2 factorial training experiment from scratch!

EXPERIMENTAL DESIGN (`scripts/probe_w5a_2x2_causal_arrangement.py`):
- **Model:** Clean Pre-RMSNorm causal Transformer (`4` layers, `d_model = 64`, `4` heads, `d_ff = 192`, RoPE or learned positional embedding, `vocab = 64`, tied or untied lm_head — document exact choice!).
- **Task:** Deterministic, non-trivial structured language task with real long-range copy/induction + hierarchical bracket/state structure (e.g., mixed induction-copy + parity/Dyck-2/modular-transition sequence generator with separate held-out validation split and fixed seeds `s in {0, 1, 2}` — 3 full seeds per cell = 12 trained models + 3 untrained fresh-init baselines!). Ensure every trained model genuinely learns the task (val loss drops strongly from `ln(64) ~ 4.16` down to well below `1.5`!).
- **2x2 Factorial Cells (EXACTLY matched architecture, data, batch order, steps, and seed):**
  - `A_std`: **AdamW** + Standard small embedding init (`std = 0.02`, so `||h_0|| ~ 0.16`).
  - `A_shell`: **AdamW** + **Shell-Matched Embedding Ignition** (`||h_0||` initialized/scaled to `sqrt(d) = 8.0`, matching the operating shell!).
  - `M_std`: **Muon** (exact 5-step Newton-Schulz orthogonalized momentum on all 2D attention & MLP matrices, AdamW on embeddings/norms/lm_head) + Standard small embedding init (`std = 0.02`).
  - `M_shell`: **Muon** + **Shell-Matched Embedding Ignition** (`||h_0|| = sqrt(d) = 8.0`).
  *(Verify learning rates cleanly so AdamW and Muon achieve comparable, genuinely strong held-out validation loss — report exact val loss & accuracy for every cell so no comparison is confounded by under-training!)*

MEASUREMENTS ON EVERY TRAINED MODEL (3 seeds x 4 cells + fresh init baseline):
1. **Validation Quality:** Held-out cross-entropy loss & next-token accuracy (FP32).
2. **`L0` Entry Norm Ignition & Causal Surgery:** `||h_0||`, transverse ratio `||Δh_⊥||/||h_0||`, Pythagorean inflation `||h_0 + Δh_⊥||/||h_0||`, and exact `L0 sphere-lock` KL vs `L0 radial-zero` KL!
3. **`W_O W_V` Cartan Symmetry:** Head skew fraction (vs `0.50` fresh-init control) and `Re/Im` eigenvalue ratio!
4. **Attn-MLP Homeostasis:** Write cosine `cos(Δh_attn, Δh_mlp)`, radial correlation, and **radial cross-interference sign** (negative cancellation vs positive reinforcement)!
5. **Direct Architectural Payoff — 4-Bit PTQ Robustness:** Apply identical uniform per-channel/per-group 4-bit quantization (all linear layers, AND `L0`-only vs full-model) and measure **4-bit PTQ forward KL vs FP32** and **accuracy drop** across all 4 cells! Does **Shell-Matched Embedding Ignition** (`A_shell`, `M_shell`) dramatically slash `L0` and full-model 4-bit quantization KL?!
6. **Mandatory `SOP-25 x SOP-27` Recursive Layer-Peel (`T1-T4`):** Peel EVERY unexpected outcome from the 2x2 factorial table (main effects of Optimizer vs Shell vs Interaction, any sign reversal, any surprise!).

OUTPUTS (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):
1. `scripts/probe_w5a_2x2_causal_arrangement.py` (3x R4 verified, 0 bare asserts) + `w5a_results.json`
2. `REPORT_W5A_2X2_CAUSAL_ARRANGEMENT.md` (complete factorial tables, seed means & stds, 4-bit PTQ payoff, AND full `SOP-27` T1-T4 peel!)
3. `RECEIPT_W5A.md` (STRICTLY <= 25 lines: 4-cell factorial summary table across all 5 metrics + 3-seed mean±std, exact causal disentanglement verdicts [Optimizer vs Shell vs Interaction], 4-bit PTQ payoff, R4 PASS status, SHA-256 hashes).
