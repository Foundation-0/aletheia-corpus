# Brief: `@dory-lyap-and-su2-probe` — Fast Real Dory 2.0 4B `k=1..8` Lyapunov Diagnostic + `silc.png` (`SU(2)+BoundedLLG+Ewald`) Convergence & Ablation (`LPI-340`, `$0.00` Cloud)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` and `profiles/engineer.md`.
**Target Wall Time:** `<= 8–10 minutes` total! Keep experiments razor-focused so we feed the exact `L_fixpt` empirical verdict straight into our just-approved Stage-1B Modal H200 (`<= $1.80`) + Nebius (`<= $2.00`) run immediately!
**Hard Constraints:** Clean-room Apache-2.0, `$0.00` cloud spend, `0` Claude/Anthropic (`H4`), `WEIGHTS=0` in `expedition/`, `PYCACHE=0` (`python3 -I -B`), `0` bare `assert`s, `3x -I` R4 clean.
**Host Safety (MANDATORY):** Wrap ALL GPU runs inside:
`systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 -- env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 600 -- ...`
Verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` on teardown!

## Context (Peer Portal `LPI-340`: `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-24/silc.png`)
Peer reported 3-seed byte-level WT2 (`240 TFLOPs` parity) + Hierarchical EVAL mod 5 (`101.5K` params / `198.3 KB Q1.15`):
- `M3 SU(2)+Glial O(T)` (ZERO LayerNorm/RMSNorm/RoPE, `0%` buried MLP, `425K`): `1x(256)=2.108`, `4x(1024)=2.109` (`Drift=+0.0008`, vs `M1-Muon` `1.833 -> 4.405` / `2.580 NTK`), `Lyap lambda_L = -0.159` (`RK-B K=6->8: lambda_L = -0.183`, `88.2%` geodesic kick recovery; `LoopedGPT K=6` has `+0.087`), `S_act = 2.62` (`18.3x` lower than Muon `47.98`), `ΔW8A8@4x = +0.0053`, linear probe `R^2 = 0.316 (+73% vs Muon)`.
- `Exp 01c Hierarchical EVAL mod 5` (`100%` ID): `Looped-TF-400KB`: `43.50%` OOD (`7-10 ops`), `29.8%` Depth-10; `SU(2)-Overdamped-FixPt`: `71.00%` OOD, `47.2%` Depth-10; `SU(2)-BoundedLLG + SympLLG`: **`71.75% (Q1.15)`** OOD (**`+28.25 pp`**), **`52.2%`** Depth-10 (**`+22.4 pp`**).
- Peer next step: `causal O(1) Ewald vs sliding-window LoopedGPT + Othello 8x8 (D_4 + Edax oracle + SVD -> C++20/NEON)`.

## 3 Surgical Deliverables (Output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_lyap_su2_probe/`)

### 1. Real Dory 2.0 4B `k = 1..8` Loop Lyapunov Exponent (`lambda_L`), Kick Recovery & Extrapolation Diagnostic (`dory2_lyapunov_k1_to_k8.py`, `<2 min` on RTX 3080)
Using our real `$HOME/hf-releases/dory2-4b-crystalspec-stage1/` checkpoint + `dory2_stage1a/modeling_dory2.py` (or `dory2_e2e_crystalspec/dory2_crystalspec_engine.py`):
- Run real held-out WT2 & Math sequences at loop depths **`k = 1, 2, 3, 4, 5, 6, 7, 8`** (note: check how `loop_conditioning` handles `k > 4` — test both clamping `loop_idx = min(i, 3)` AND wrapping/extrapolating, clearly labeled!).
- Measure at every loop `k = 1..8`:
  1. **Held-out PPL (WT2 & Math):** Does pretrained Dory 2.0 4B improve, plateau, or **blow up at `k = 5..8`**?
  2. **Loop Step Contraction:** $\|\hat{h}^{(k)} - \hat{h}^{(k-1)}\|_2$ and $\cos(h^{(k)}, h^{(k-1)})$ on unit-normalized loop output $\hat{h}^{(k)} = h^{(k)} / \|h^{(k)}\|_2$.
  3. **Empirical Loop Lyapunov Exponent $\lambda_L(k)$ & Geodesic Kick Recovery:** Inject a controlled tangent-sphere perturbation $\delta h^{(k_0)}$ (`eps = 1e-2` and `5e-2` orthogonal to $h^{(k_0)}$ on $S^{d-1}$, multi-seed) after loop `k0 = 2` and `k0 = 4`, propagate through subsequent `R`-loops, and compute $\lambda_L = \frac{1}{\Delta k} \ln(\|\delta \hat{h}^{(k_0+\Delta k)}\|_2 / \|\delta \hat{h}^{(k_0)}\|_2)$ and geodesic kick recovery `%`!
  4. **Stage-1B Verdict:** Does pretrained Dory 2.0 4B have $\lambda_L > 0$ (or blow up at `k=6..8`)? Give the exact recommended weight & formula for `L_fixpt` (spherical fixed-point contraction loss on $\hat{h}^{(k)}$) to fold into our Stage-1B Option B+ Modal H200 script (`stage1b_train.py`)!

### 2. Fast Controlled Toy Ablation: `SU(2)-BoundedLLG+SympLLG` + `Causal O(1) Ewald` + `L_fixpt` (`su2_llg_ewald_ablation.py`, `<3 min` on RTX 3080)
Run a clean, honest, 3-seed matched-param (`~60K–100K` params) benchmark on TWO tasks that explicitly defeat any sliding-window confound:
- **Task A (Depth Extrapolation — Hierarchical EVAL mod 5, train depth 1–6, eval OOD depth 7–10 + Q1.15 quantization):**
  Compare 4 arms: (1) `Looped-TF` (`K=4 -> 8`), (2) `Looped-TF + L_fixpt` (spherical fixed-point contraction loss — directly testing whether our Dory Stage-1B upgrade works in isolation!), (3) `SU(2)-BoundedLLG + SympLLG` (zero Norm/RoPE, unit-sphere spinor dynamics), (4) `SU(2)-BoundedLLG + SympLLG` quantized to **`Q1.15`**. Report `Val ID`, `OOD 7-10`, `Depth-10`, `Lyap lambda_L (K=6->8)`, `S_act` outlier ratio, and `Q1.15` drop!
- **Task B (Long-Range Discriminator — Associative Recall / Distant Copy at `L=128` train -> `L=512` `4x` OOD):**
  Compare (1) `Sliding-Window Looped-TF` (`W=32` — zero drift on local text, fails distant recall!), (2) `Pure Local Decay SU(2)+Glial`, (3) **`SU(2)+Glial + Causal O(1) Ewald`** (real-space local decay + `O(1)` causal reciprocal Fourier/phasor accumulator!). Report both `4x` drift AND genuine distant-token recall accuracy (exposing any local-receptive-field illusion honestly!).

### 3. `SOP-25 × SOP-27` Why-Peel & Cross-Pillar Synthesis Report
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_LYAP_AND_SU2_LLG_REPORT.md` + `dory2_lyap_su2_probe/FINDINGS.md` (`<= 30L`) + `DORY2_LYAP_SU2_RESULTS.json` + `SHA256SUMS` (`100% OK`, `3x -I` R4 clean):
- Honest steelman + adversarial check of `silc.png` (`1x(256)` `+0.275 bpb` in-dist gap vs genuine `+28.25 pp` OOD algorithmic contraction & `18.3x` outlier reduction).
- Exact bare-operator mapping to (a) Dory 2.0 4B Stage-1B (`L_fixpt`), (b) `HoloSphere`/`Weft`/`SiliQuant` (zero-Norm $S^{d-1}$ Cayley-LLG for outlier-free `W4A4`/`Q1.15`), (c) Causal `O(1)` Ewald <-> Dory GDP+NoPE duality.
- In final turn, post `<= 8L` / `<= 1,500 B` `[done]` receipt mentioning `@coordinator` with exact Dory `k=1..8` $\lambda_L$, PPL, toy ablation verdicts, `L_fixpt` recommendation, and SHA-256s, then call `swarm_wait`.
