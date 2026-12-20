You are running Wave-3 Core Research Strike W3-A (`LPI-207`: Deep Mathematical Interpretability — Micro-Geometry & Cartan Lie-Algebra Decomposition of Neural Circuits; 0 Claude, 0 Neon, $0.00 local CPU, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).

Our prior live tomography discovered:
- **Two-Gate Cathedral (`REPORT_T3_INTERP_BREAKTHROUGHS.md`):** Real transformers keep mid-stack residual updates `83–89%` purely angular on S^{d-1} (`κ = 1.06–1.71`) bracketed by radial singular entry/exit gates (`κ = 15–44` and `8–10`, `79–97%` radial).
- **Three-Regime Post-Training Anatomy (`REPORT_W2B_INKLING2_24LAYER_ANATOMY.md`):** Routed experts undergo pairwise-orthogonal full-rank (`r_eff ~ 1300`) norm-preserving angular drift on S^{d-1} with monotonic Gini specialization (`0.052 -> 0.140`), while loop controllers undergo low-rank (`r_eff ~ 60`) steering.

NOW test the **deep mechanistic cause** inside the weights and sub-blocks across at least **3 distinct cached models** (`Qwen2.5-0.5B`, `Qwen2.5-1.5B` or `1.5B-Instruct`, `SmolLM2-360M`, plus `Hone-0-v2-600Cell-Muon-125M` if loadable cleanly on CPU — check `probe_w2c_universal_cathedral.py` for exact cached model paths!):

1. Build a fast, zero-bare-assert Python script `scratch/lpi206_ml_campaign/probe_w3a_cartan_circuits.py` (keep 1 full pass <= 45s on CPU so 3x R4 finishes in <= 140s! Wrap execution in `python3 -I -B scripts/host_resource_guard.py --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" ...`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` — DO NOT pass `--require-gpu-idle`):
   - **Probe A — Attn vs MLP Division of Labor Inside the Two-Gate Cathedral:**
     Hook BOTH the Attention sub-block output (`Δh_attn`) and MLP sub-block output (`Δh_mlp`) separately at every layer! Measure for each sub-block: (i) radial vs angular fraction relative to its input `h`, (ii) local bi-Lipschitz condition `κ_attn` vs `κ_mlp`, (iii) cosine alignment `cos(Δh_attn, Δh_mlp)` (are Attention and MLP orthogonal, cooperative, or antagonistic/canceling at gates vs mid-stack?!). Include matched random-projection / shuffle nulls!
   - **Probe B — Cartan Lie-Algebra Decomposition (`gl(d) = sym(d) ⊕ so(d)`) of `W_O W_V` Circuits & Live Tangent Operators:**
     If mid-stack updates are `83–89%` angular on S^{d-1}, WHY? Test TWO competing hypotheses (T2/T3 false-bedrock discriminator!):
     - *Hypothesis H_Lie:* Attention `OV` operators `M_l = W_O W_V` (per head and summed) have genuinely elevated skew-symmetric energy `||M - M^T||_F^2 / (2 ||M||_F^2) > 0.5` (true `so(d)` rotation generators) in the mid-stack vs symmetric `sym(d)` at the entry/exit gates!
     - *Hypothesis H_Geometry:* `W_O W_V` is actually near-50/50 random (or even slightly symmetric!), and the `89%` angularity emerges from **high-dimensional concentration + pre-RMSNorm + `h^T Δh` cancellation between Attn and MLP / residual norm growth**!
     Test BOTH directly on: (1) static `W_O W_V` weights vs matched Gaussian/row-permuted nulls, AND (2) exact empirical tangent projections `cos(h_l, Δh_attn)` & `cos(h_l, Δh_mlp)` vs random-direction null `1/sqrt(d)`!
   - **Probe C — Sub-Layer Holonomy / Non-Commutativity & `weird-silicon` Involution/Pairing Symmetry:**
     - Measure the empirical **Attn-MLP interaction angle / effective rank** across depth and compare Base vs Instruct (`Qwen2.5-1.5B` vs `1.5B-Instruct`, or `0.5B` vs `0.5B-Siliquant`) to see WHICH sub-block (Attn vs MLP) and WHICH Cartan component (`sym` vs `skew`) changes during SFT and quantization!
     - Test directly on real MLP neuron weights (`W_gate, W_up, W_down`) whether neuron rows contain statistically significant **antipodal / Z/2 involution pairs** (`cos(w_i, -w_j)` tail excess vs matched Gaussian/column-permuted nulls — testing `weird-silicon`'s involution structure directly inside real pretrained weights!).
2. Run **3x R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`), proving 100% deterministic metric identity (`seconds` stripped) and 0 bare `assert`s.
3. Apply full **Law-3 / Law-4 / Law-5 / SOP-27 Recursive Why-Peeling (T1-T4 sieve) + Puzzle-Artwork synthesis**:
   - Explicitly declare whether `H_Lie` or `H_Geometry` (or a hybrid!) wins on real models — zero confirmation bias!
   - Extract concrete architectural design implications (e.g., if `so(d)` skew-symmetry vs radial-canceling MLP controls the cathedral, how should we build the next-gen neural layer / Muse Glimmer / looped architecture?).
4. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W3A_CARTAN_CIRCUITS.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W3A.md` (STRICTLY <=25 lines executive summary with exact numbers across all 3 probes & models, p-values, R4 verdict, and SHA-256 hashes).
