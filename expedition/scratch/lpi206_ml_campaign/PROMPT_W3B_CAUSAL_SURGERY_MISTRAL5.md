You are running Wave-3 Core Research Strike W3-B (`LPI-207`: Causal Interventional Surgery on the Neural Cathedral — Proving Causal Mechanism Beyond Observational Tomography; 0 Claude, 0 Neon, $0.00 local CPU, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).

So far our observational tomography (`REPORT_T3_INTERP_BREAKTHROUGHS.md` & `REPORT_W2C_UNIVERSAL_CATHEDRAL_INTERP.md`) discovered:
- Layer-to-layer updates `Δh_l = h_{l+1} - h_l` are `79–96%` purely angular on S^{d-1} across `Qwen2.5-0.5B`, `Qwen2.5-1.5B`, `SmolLM2-360M`, and `Hone-0-v2-600Cell-Muon-125M`, with an asymmetric entry-dominant bi-Lipschitz distortion peak (`T1/T2`, `κ = 6.7–24.9`) and tiny Gromov hyperbolicity `δ ≈ 0.014–0.020`.
- NOW we perform **CAUSAL SURGICAL ABLATIONS** on real live forward passes across **3 distinct model lineages** (`Qwen2.5-0.5B`, `SmolLM2-360M`, and `Hone-0-v2-600Cell-Muon-125M` — check exact cached model loading code in `scratch/lpi206_ml_campaign/probe_w2c_universal_cathedral.py`!).

Your exact mission (work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition`):
1. Write a clean, fast, zero-bare-assert Python script `scratch/lpi206_ml_campaign/probe_w3b_causal_cathedral_surgery.py` (keep 1 full pass <= 45s on CPU by using a clean deterministic corpus of ~16–24 diverse prompts / ~256 tokens so 3x R4 finishes cleanly in <= 140s! Wrap execution in `python3 -I -B scripts/host_resource_guard.py --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" ...`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, DO NOT pass `--require-gpu-idle`):
   - **Causal Experiment 1 — Exact Radial vs Angular Surgical Ablation (`Δh = Δh_rad + Δh_ang`):**
     At every layer `l`, decompose the layer residual update `Δh_l = h_{l+1} - h_l` into:
     - `Δh_rad = ((Δh_l · h_hat) h_hat)` (purely radial component along `h_hat = h_l / ||h_l||`)
     - `Δh_ang = Δh_l - Δh_rad` (purely tangent/angular component perpendicular to `h_l`)
     Run THREE exact single-layer interventions at each layer `l` (plus an **energy-matched random-direction control** ablating a random 1D direction orthogonal to `h_hat`, AND a **norm-preserving pure-spherical projection `||h_{l+1}|| := ||h_l||`** intervention!!), measuring exact next-token **forward KL divergence `D_KL(p_orig || p_intervened)`** and **top-1 argmax flip rate**:
     - (i) **Radial-Zero (`h_{l+1} = h_l + Δh_ang`)**: kills ONLY the radial update.
     - (ii) **Pure-Sphere-Lock (`h_{l+1} = ||h_l|| * (h_l + Δh_l) / ||h_l + Δh_l||`)**: preserves exact angle of `h_{l+1}` while freezing sphere radius `||h||`!
     - (iii) **Angular-Zero (`h_{l+1} = h_l + Δh_rad`)**: kills ALL angular motion (pure radial scaling only).
     - (iv) **Matched 1D Random-Tangent-Zero Control**: kills a random 1D tangent direction with matched norm (`||Δh_rad||` or unit projection) so we test whether the 1D radial axis is causally *more* or *less* sensitive than a generic 1D tangent axis (`KL_rad / KL_rand1D`)!!
     **TEST THE CORE CAUSAL PREDICTION:**
     - Does `KL(Radial-Zero)` and `KL(Pure-Sphere-Lock)` spike sharply at the **Entry Gate (`L0–L2`)** and/or **Exit Gate** while collapsing to near-zero in the **Mid-Stack**?
     - Even more critically: compare `KL(Radial-Zero)` vs `KL(1D-Random-Tangent-Zero)` (same 1D codimension!) — is the **radial 1D axis** causally *privileged* at the gates and *inert/redundant* in the mid-stack (or the opposite — what if mid-stack radial growth secretly drives RMSNorm gain/temperature)?!
   - **Causal Experiment 2 — Spectral / SVD Band Surgery (`Macro-Scaffold` vs `Mid-Manifold` vs `Fine-Tail`):**
     At representative layers (Entry `L0/L1`, Early-Mid, Mid-Stack, Late-Mid, Exit `L_{N-1}`), project the layer update `Δh_l` across the batch onto its top-`r` SVD subspace (`r ∈ {1, 4, 8, 16, 32, 64}`) vs residual tail `> r`, and measure exact causal `D_KL` when keeping ONLY top-`r` vs ablating ONLY top-`r`!
     - Directly tests our `W2-C` `muat` finding (`r=16–32+` token rank) CAUSALLY: how many singular dimensions of `Δh_l` are causally required to preserve `< 0.05` nats KL at the Entry Gate vs Mid-Stack vs Exit Gate?!
   - **Causal Experiment 3 — Analytic Prediction of Causal Sensitivity (`Spearman ρ` with 500-Perm Nulls):**
     Test whether our purely observational geometric metrics (`κ_l`, `radial_frac_l`, `dyadic_H_l`, `||Δh_l|| / ||h_l||`) analytically predict the **causal `D_KL` profiles** across all layers of all 3 models (`Qwen2.5-0.5B`, `SmolLM2-360M`, `Hone-0-v2-600Cell-Muon-125M`) — AND test whether **zeroing ALL mid-stack radial updates simultaneously** (multi-layer cumulative surgery!) keeps next-token predictions intact!
2. Run **3x R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming 100% deterministic metric identity (`seconds`/`__debug__` stripped) and 0 bare `assert`s.
3. Apply full **Law-3 / Law-4 / Law-5 / SOP-27 Recursive Why-Peeling (T1-T4 false-bedrock sieve) + Puzzle-Artwork synthesis** — honestly reporting every causal confirmation AND every causal surprise (especially if radial updates turn out causally stronger or weaker than expected, or if `Hone-0-v2-Muon` behaves radically differently under radial surgery!).
4. Derive concrete **Next-Gen Architecture Design Laws ("Cathedral Transformer" / "S^{d-1} Mid-Stack + Radial Metric Gates")** directly from the causal curves!
5. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W3B_CAUSAL_CATHEDRAL_SURGERY.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W3B.md` (STRICTLY <=25 lines executive summary with exact causal KL numbers across Entry/Mid/Exit for all 3 models, cumulative mid-stack radial-zero KL, spectral rank needed for KL<0.05, p-values, R4 verdict, and SHA-256 hashes).
