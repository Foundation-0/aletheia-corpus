You are executing **Phase 1 of `LPI-299`**: building and benchmarking the **internal live interpretability telemetry backend** that exposes maximal, granular, structured data from a real local neural network so a human-facing live 3D GUI visualization (to be built collaboratively with the PI in Phase 2) can render data flowing through the model and activation patterns lighting up across the weight cloud's geometry.

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi299_live_flow_viz/` (create it).
Runtime rules (STRICT — Host Guard `K-06` & `H4`):
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` (CPU-only, offline, zero GPU contention, RAM `< 3 GiB`!).
- Pick a REAL small cached local Transformer model already in `$HOME/.cache/huggingface/hub/` (check `Qwen--Qwen2.5-0.5B*`, `HuggingFaceTB--SmolLM2*`, `models--ahrazzle--Qwen2.5-0.5B-Aletheia-Weaver-merged-mlabs`, `models--ahrazzle--Hone-0-v2-600Cell-Muon-125M-mlabs`, etc. — pick the cleanest standard HuggingFace CausalLM with `< 600M` params that loads cleanly offline in `< 10s` on CPU!).
- Write clean, zero-bare-assert, 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) verified code.

### Goal: Build & Benchmark a Real Live Telemetry Engine + Complete Data-Modality Census

Build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi299_live_flow_viz/telemetry_engine.py` (clean, modular, read-only PyTorch forward-hook engine + weight-cloud geometry precomputer + multi-zoom frame serializer + MoE-ready hook interface) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi299_live_flow_viz/bench_telemetry_formats.py`.

Capture and expose **ALL 7 distinct observability lenses / data modalities** on a real forward pass (test on **3 contrasting prompts**: e.g., (1) factual recall `"The capital of France is"`, (2) arithmetic/multi-step `"If 3x + 5 = 20, then x ="`, (3) syntactic/semantic twist `"The horse raced past the barn"`):

1. **Lens 1 — Static Weight-Cloud 3D Geometry (precomputed once per model, saved as `weight_cloud_geometry.json`):**
   - For each layer $\ell$, extract real deterministic 3D coordinates $(x,y,z)$ for:
     - **Attention heads** (via SVD/PCA on flattened $W_O^{(h)}$ / $W_V^{(h)}$ or pairwise cosine-similarity spectral embedding),
     - **Top-$R$ SVD weight-space modes ("spectral filaments")** of $W_Q, W_K, W_V, W_O, W_{\text{gate}}, W_{\text{up}}, W_{\text{down}}$ (singular values $\sigma_r$, effective rank, energy concentration, principal angles to adjacent layers),
     - **MLP neuron cloud** (3D deterministic SVD/PCA projection of $W_{\text{down}}^\top$ columns or $(W_{\text{gate}}, W_{\text{up}}, W_{\text{down}})$ concatenated normalized profiles — plus spatial cluster IDs so firing patterns light up coherent geometric regions in 3D!).
2. **Lens 2 — Residual Stream Trajectory & Logit Lens (`Zoom 0` Macro — live 60 FPS target):**
   - Per layer $\ell$ & token $t$: $\|h_\ell\|_2$, attention write norm $\|a_\ell\|_2$, MLP write norm $\|m_\ell\|_2$, angular turn $\cos(h_\ell, h_{\ell-1})$, alignment $\cos(a_\ell, m_\ell)$ (constructive vs destructive interference!), **logit-lens** top-5 predicted tokens + probabilities, Shannon entropy $H(p_\ell)$, top-1 vs top-2 logit margin, and layer-to-layer KL divergence $\mathrm{KL}(p_\ell \| p_{\ell-1})$.
3. **Lens 3 — Attention Head Writes & Token-to-Token Arcs (`Zoom 1` Meso):**
   - Per layer $\ell$, head $h$: head write norm $\|a_{\ell,h}\|_2$, signed alignment with residual $\langle a_{\ell,h}, \hat h_\ell \rangle$, **direct logit attribution (DLA)** onto the final predicted token ($a_{\ell,h}^\top W_U[:, y^*]$), attention entropy, and sparse top-$k$ source->target attention edges $(s \to t, w_{s,t})$.
4. **Lens 4 — SwiGLU Gate/Value Activation & Reactive Damping (`Zoom 2` Micro — bridges our `interp#35/#36` `W6-B`/`W7-A/B` exact math!):**
   - Pre-gate $g = W_{\text{gate}} u$, $\mathrm{SiLU}(g)$, value $v = W_{\text{up}} u$, product $z = \mathrm{SiLU}(g) \odot v$; active sparsity stats (`L0`/Gini/kurtosis/top-1%/top-64 active neuron indices + values mapped straight onto the 3D MLP neuron cloud!).
   - **Exact signed attention-to-MLP reactive gain** $\gamma_\ell = a_\ell^\top [f_\ell(h_\ell + a_\ell) - f_\ell(h_\ell)] / \|a_\ell\|^2$ (with exact finite gate-vs-value decomposition $\Delta s \odot \bar v$ vs $\bar s \odot \Delta v$, verifying exact algebraic closure residual `< 1e-5` in fp32 / `< 1e-12` in fp64!).
5. **Lens 5 — True Weight-Space Activation ("Which Weight Filaments Actually Fired"):**
   - Not just neuron scalars, but **projected weight activations**: sparse top-$k$ active $W_{\text{down}}$ column vectors weighted by firing amplitude ($z_j \|W_{\text{down}}[:, j]\|_2$ + cosine push toward target logit) AND **SVD weight-mode firing amplitudes** $\alpha_{\ell,r} = \sigma_r (v_r^\top u)$ across all 7 projections ($Q,K,V,O,\text{gate},\text{up},\text{down}$), so the GUI can literally illuminate weight filaments inside the cloud!
6. **Lens 6 — Cross-Layer Circuit Flow Graph (Signal Propagation Edges):**
   - Lightweight live edge weights linking active head $h$ at layer $\ell$ to active MLP clusters/modes at layer $\ell$ (via $|a_{\ell,h}^\top W_{\text{gate}/\text{up}}|$ projection onto active neurons) and to active heads at layer $\ell+1$ (via OV->Q/K projection), yielding a live sparse directed flow graph across the full depth of the network!
7. **Lens 7 — On-Demand Counterfactual / Shockwave Microscope (`Zoom 3` Forensic):**
   - Run 1 real live counterfactual diff on the factual prompt (e.g., ablating the single highest-DLA attention head at its peak layer OR toggling `h` vs `h+a` at the strongest damping layer) and capture the **layer-by-layer downstream delta shockwave** ($\|\Delta h_{\ell'}\|$, $\Delta \text{margin}$, $\Delta \text{top-1 token}$)!
   - Also document the clean **MoE extension schema** (router logits, top-$k$ expert IDs, router stability margin / box radius) so the exact same wire protocol scales transparently to MoE models like Qwen4-35B-A3B without changing the GUI contract.

### Exact Empirical Measurements Required
Run `bench_telemetry_formats.py` on the real cached model and measure:
- Baseline forward latency (`ms/token`) vs telemetry overhead at **Zoom 0**, **Zoom 1**, **Zoom 2**, and **Zoom 3**.
- Exact tensor shapes, element counts, and **wire size (`bytes/token`)** across:
  - Raw dense FP32 vs Sparse top-$k$ JSON vs Binary packed FP16/INT8 + delta encoding (so we know exact streaming FPS / WebSocket bandwidth budgets!).
- Verify exact algebraic invariants (`W6-B` gate+value split closure residual, residual-stream exact telescoping identity $h_L = h_0 + \sum_\ell (a_\ell + m_\ell)$ to machine precision, logit-lens consistency at final layer `L` matching exact model logits!).
- Save:
  1. `TELEMETRY_SCHEMA_V1.json` (clean, model-agnostic JSON Schema for the GUI frontend contract — pure geometry/graph/scalar/trajectory frames, zero PyTorch coupling!)
  2. `sample_capture_3prompts.json` (real captured Zoom 0 + Zoom 1 + sparse Zoom 2 + Zoom 3 shockwave data from the 3 prompts, kept compact `< 500 KB` so Phase 2 GUI prototyping can replay real data immediately!)
  3. `TELEMETRY_GRANULARITY_REPORT.md` (clear, human-readable breakdown for Raz: every lens, exact shapes & types, exact measured ms & KB/token budgets across Zoom 0–3, concrete surprising things ALREADY visible in the 3 real prompts — e.g., exact layer where factual recall locks in, where arithmetic flips, which layers damp vs amplify attention writes, and concrete visual-mapping options to discuss collaboratively with Raz in Phase 2!).
  4. `RECEIPT_LPI299_PHASE1.md` (**STRICTLY `<= 25` lines!**): model used, exact verification residuals (telescoping & W6-B closure), measured Zoom 0–3 latency & bytes/token table, top 3 live phenomena observed across the 3 prompts, and SHA-256 of deliverables.

Work cleanly and thoroughly (target 4–6 minutes).
