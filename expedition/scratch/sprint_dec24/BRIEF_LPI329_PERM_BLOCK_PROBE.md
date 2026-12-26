# Probe `LPI-329`: Exact Co-Activation Permutation Pi for Block-MoE Upcycling on Real Qwen2.5-1.5B (`$0.00` Local Diagnostic)

## Scientific Hypothesis (Direct Pushforward From Track B SOP-27 Why-Peel `#8243`)
Track B's Why-Peel (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalline_context_s1/SOP27_WHY_PEEL_CRYSTALLINE_S1.md`) proved on real `Qwen2.5-1.5B` C4 activations (`L6/L9/L13`):
- Static `25/35` (`6,400` fixed channels): `RSE = 0.201 - 0.229`
- Dynamic **unclustered** `25/35` blocks (`256`-wide): `RSE = 0.143 - 0.187`
- Dynamic `25/35` individual neurons (`6,400`): `RSE = 0.0024 - 0.0026` (`84x-88x` lower than static; `60x-78x` lower than unclustered blocks!)
- V5 Dynamic `41%` individual neurons (`3,674`): `RSE = 0.037 - 0.039`

Because FFN channel permutation `W_down @ Pi^T @ (Pi @ (silu(W_gate x) * (W_up x)))` is an **exact mathematical symmetry** (`0.0` full-model error!), test whether permuting the `8,960` FFN channels via co-activation clustering on non-sink (`t >= 1`) tokens collapses the `60x-78x` unclustered-block gap into hardware-native contiguous W4 tiles (`block_size in {256, 128, 64}`) — BOTH per-token AND per-document (for batch-`B=8,32` alignment!).

## Execution Constraints (`$0.00` Local — Strict Host Guard & Zero Thermal Stress)
- **ZERO cloud spend.** Local offline only (`HF_HUB_OFFLINE=1`), using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.
- Wrap any GPU work with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 240 -- ...` (or check `scripts/host_resource_guard.py` exact path first!), keep GPU short (`<= 60 s` total forward pass to harvest activations; do all clustering & block-RSE evaluation on CPU or fast batched ops so GPU stays `< 70 C` and exits `0 B` allocated / `< 50 MiB` post-exit!).
- **DO NOT touch `publish/aletheia-corpus/` or `cartography/`.**
- Zero bare `assert`s (`Assert = 0`).

## Experimental Protocol (Seed `329`, Disjoint Fit vs Held-Out C4 Docs)
Use `Qwen/Qwen2.5-1.5B` from local HF cache and C4 docs from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalline_context_s1/manifest_b.json`:
1. **Activation Harvest (`t >= 1` ONLY — strictly exclude token-0 attention sink!):**
   - Representative layers: `L1, L2, L6, L9, L13, L18, L24` (7 layers spanning early/mid/late).
   - **Fit split:** `32` C4 docs x `255` non-sink tokens (`t = 1..255`, `8,160` tokens) -> per-channel contribution magnitudes `s_{t,j} = |silu(W_gate x_t)_j * (W_up x_t)_j| * ||W_down[:,j]||_2` and output vectors `y_t`.
   - **Held-out Eval split (strictly disjoint):** `32` held-out C4 docs x `255` non-sink tokens (`8,160` tokens).
2. **Exact Lossless Permutations `Pi` (fit ONLY on Fit split, evaluated on Held-Out split!):**
   Compare 5 channel orderings on exact per-token AND per-document block-selection RSE (`||y - y_hat||_2^2 / ||y||_2^2`, averaged over held-out tokens `t >= 1`):
   - `identity`: original pretrained channel order (reproduces Track B's unclustered baseline!)
   - `random_perm`: 3-seed random permutation null (matched null control!)
   - `energy_sorted`: sorted by global non-sink `E[s_{t,j}^2]` (isolates static importance ordering vs true co-activation clustering!)
   - `coact_kmeans`: balanced spherical k-means / greedy-balanced cosine co-activation clustering of normalized channel firing profiles `s_{:,j} / ||s_{:,j}||_2` into `E = 8960 / B_blk` equal blocks (zero dead-block collapse!)
   - `coact_spectral_or_doc`: balanced co-activation clustering on **doc-level** channel energies (tests whether docs activate coherent domain-specific blocks for batch-`B=32` routing!)
   - Plus `neuron_oracle` (exact per-token top-`k` individual neurons) as the theoretical lower bound!
3. **Swept Hardware-Native Block Sizes & Active Widths:**
   - Block sizes: `B_blk in {256 (E=35), 128 (E=70), 64 (E=140)}`.
   - Active widths: **`50%`** (`4,480` channels) and **`40%`** (`~3,584` channels — matching V5's `3.0x-3.5x` speed regime!) and **`71.4%`** (`25/35 = 6,400` channels — exact Track B parity!).
   - Evaluate BOTH **per-token top-k blocks** AND **per-document top-k blocks** (1 mask shared across all `255` tokens in a doc!) AND report **batch union active fraction at `B=8` and `B=32`** (cross-doc batches) to test directly against V5's Beta-Binomial Coupon-Collector Law!
4. **Exact Permutation Invariance Check:** Verify full-width permuted FFN matches unpermuted FFN to `<= 1e-5` rel-L2 (`0.0` exact symmetry).

## Kill / Promote Gates (Preregistered)
- **PROMOTE_TO_MODAL_DESIGN:** `coact_kmeans` (or `coact_spectral_or_doc`) cuts held-out `50%` or `40%` block RSE by **`>= 2.0x` vs BOTH `identity` AND `energy_sorted`** on `>= 5/7` layers AND achieves `<= 0.08` mean RSE at `50%` width (or `<= 0.05` at `25/35` width), proving genuine pretrained co-activation modularity ready for Modal H200 W4 Block-MoE upcycling + Nebius TF KD!
- **ISOTROPIC_NEGATIVE:** If `coact_kmeans` beats `energy_sorted` by `< 1.3x` (showing pretrained FFN co-activations are isotropic/dense without training), report honestly so we skip zero-shot permutation and design from first principles!

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi329_perm_block_probe/`)
1. `probe_perm_blocks.py` + `verify_perm_blocks.py` (`0` bare asserts, `>= 10` planted faults, 3-mode R4 identical CPU replay on saved `results.json`).
2. `LPI329_PERM_BLOCK_REPORT.md` (full layer x block-size x width table + batch union `B=8/32` table + exact verdict).
3. Concise `<=25L` executive receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_LPI329_PERM_BLOCK_PROBE.md` with exact numbers, verdict, and SHA-256s.
