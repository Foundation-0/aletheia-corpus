# Pioneer Brief — `@neon-wall-d` (`Track S259` / `EXP-Q127` Arm D: Black-Box Neural Hidden-Depth, Width & Asymmetry Tomography)

## 1. Mandatory Startup & Scope
- **First Action (Mandatory):** Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (NEVER read profiles from `publish/aletheia-corpus/`).
- **Locked Preregistration:** `$HOME/Projects/expedition/track-s259-wall-breaker-continuum/PREREG_Q127.md` (`sha256:0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6`). Prior sanity anchor: `$HOME/Projects/expedition/scratch/WALL_BREAKER_SYNTHESIS_Q127.md` (`sha256:8b9b76fc38ee9947fe1d64897461219004509dc1f06e37bd086eb48e23472607`).
- **Owned Directory (Write Exclusively Here):** `$HOME/Projects/expedition/track-s259-wall-breaker-continuum/arm_d_neural_tomography/`
- **Read-Only Live Micro-Model Anchors (CPU JSON ONLY — NEVER copy weights into `expedition/`!):**
  - `M5`: `$HOME/hf-releases/hf-publish/aletheia-harness-oracle/model_int8.json` (`119.7 KiB`, keys `['fp32', 'meta', 'qstate', 'scales', 'shapes']`)
  - `M6`: `$HOME/hf-releases/hf-publish/aletheia-lean-triage/model_int8.json` (`364.6 KiB`, keys `['fp32', 'meta', 'qstate', 'scales', 'shapes']`)
- **Execution Guardrails:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `<1 GiB` RAM, ZERO GPU, ZERO multi-GB models), pure Python stdlib (or lightweight CPU arithmetic without heavy loaders; prefer pure stdlib `math`/`Fraction`/`Decimal` + optional read-only JSON dequantization for `M5`/`M6`), `Law 4: N0` default, `WEIGHTS=0 / ELF=0 / .pyc=0 / .npy=0 / .npz=0 / .pkl=0 / CRLF=0`, zero `/home/` path literals anywhere, zero LLM vendor/model/CLI names anywhere. Keep context `<350K` (`rg -n`, `<=120L` slices, no giant inline dumps).

---

## 2. Scientific Mission (`KG_D1..KG_D6`) — Breaking the Neural Layer-Collapse Wall

For a deep linear network $f_0(x) = W_L \cdots W_1 x$, linear input–output probing sees ONLY the effective product $W_{\mathrm{eff}} = W_L \cdots W_1$ (**100% blind to hidden depth $L \ge 2$ and hidden widths $(h_1, \dots, h_{L-1})$** — the exact neural analogue of $Y$–$\Delta$!). Enforce a **strict sealed-oracle interface**: your tomograph receives ONLY black-box callable `oracle(x, eps)` (never peeking at hidden weight matrices during inference!).

### Part D1 — Power-Activation Infinitesimal Probing ($\phi_\varepsilon(z) = \mathrm{sign}(z)|z|^{1+\varepsilon}$)
Derive the exact first- and second-order transverse derivatives of $f_\varepsilon(x)$ at $\varepsilon = 0$:
- **First order:** $\left.\partial_\varepsilon f_\varepsilon(x)\right|_{\varepsilon=0} = \sum_{\ell=1}^{L-1} W_{>\ell}\left(h_\ell(x) \odot \ln|h_\ell(x)|\right)$, where $h_\ell(x) = W_\ell \cdots W_1 x$ is linear at $\varepsilon = 0$, creating sharp $z\ln|z|$ second-derivative singularities along **every hidden neuron's hyperplane $\{h_\ell(x) = 0\}$**!
- **Second order (The Exact Depth-vs-Width Separator!):** Derive & verify $\left.\partial_\varepsilon^2 f_\varepsilon(x)\right|_{\varepsilon=0}$:
  - A **1-hidden-layer network ($L=2$, width $h_1 + h_2$)** has ONLY single-layer terms $\frac{1}{2} h_1 \odot (\ln|h_1|)^2$ (zero cross-hyperplane logarithmic products!).
  - A **2-hidden-layer network ($L=3$, widths $(h_1, h_2)$)** matching the EXACT SAME $W_{\mathrm{eff}}$ (and even matched hyperplane count!) generates **cross-layer logarithmic couplings** $\left(\ln|h_2(x)| + 1\right) \cdot \left(W_2 (h_1(x) \odot \ln|h_1(x)|)\right)$!
  - Verify this **exact algebraic separation theorem** from pure black-box queries `oracle(x, eps)`:
    1. Recover exact hidden width $h_1$ along deterministic 1D/2D probe lines by detecting $z\ln|z|$ curvature spikes (both exact analytical oracle & black-box central finite-difference $\varepsilon \in \{10^{-4}, 10^{-5}, 10^{-6}\}$).
    2. Strictly separate $L=1$ vs. $L=2$ (width $h_1+h_2$) vs. $L=3$ (widths $(h_1,h_2)$) vs. $L=4$ sharing the EXACT SAME $W_{\mathrm{eff}}$, via $\partial_\varepsilon^2 f_\varepsilon|_{\varepsilon=0}$ cross-layer singularity coupling!

### Part D2 — $W^{1,r}$ Layered Conductance-Network Tomography (Compounding `@neon-wall-a`)
- Represent multi-layer MLP / residual blocks as layered bipartite $W^{1,r}$ conductance networks across depths $L \in \{1, 2, 3, 4\}$ and hidden bottleneck widths $h \in \{2, 4, 8, 16\}$ calibrated to identical $r=2$ effective input–output Jacobian $\Lambda_2$!
- Measure $\left.\partial_r \Lambda_r\right|_{r=2}$ (direct nonlinear Kirchhoff equilibrium solver, zero shortcuts!) and test whether `@neon-wall-a`'s multi-layer formulas & transverse slope $S_d$ bounds cleanly recover **hidden bottleneck width $h$ and depth $L$** from boundary currents alone.

### Part D3 — Antisymmetric Reciprocity Probe $D_{\mathrm{skew}}$ & Live `M5`/`M6` Micro-Model Probing (Compounding `@neon-wall-b` & `@neon-wall-c`)
- Apply `@neon-wall-b`'s two-probe antisymmetric reciprocity defect $D_{\mathrm{skew}}(x_1, x_2) = x_1^T J(x_2) - x_2^T J(x_1)$ (plus nonlinear $r=2+\varepsilon$ reciprocity!) from pure black-box input–output queries to:
  1. Synthetic symmetric vs. non-symmetric feedforward / residual / recurrent / attention-like linear-plus-skip blocks (detecting non-reciprocal coupling invisible to symmetric Jacobian traces / quadratic energy).
  2. **Live read-only CPU micro-model weights (`M5` `aletheia-harness-oracle` & `M6` `aletheia-lean-triage`):** Load read-only JSON weights from `$HOME/hf-releases/hf-publish/` (NEVER copy or write weights inside `expedition/`!), dequantize in-memory, and probe the real weight matrices / linear-residual sub-blocks via pure boundary queries (`D1` power-activation deformation + `D3` reciprocity defect $D_{\mathrm{skew}}$ + singular-value / eigenvalue spectrum check for `@neon-wall-c`'s Pisot-vs-Period comparison) to test whether boundary defect tomography exposes real internal bottleneck rank collapse, dead/collinear neurons, and structural asymmetry!

### Part D4 — Honest Identifiability Boundary & Adversarial Shadow Twins (`KG_D4`, `Law 2`)
Explicitly build and probe adversarial shadow twins to map what **CAN** vs. **CANNOT** be recovered from black-box $\partial_\varepsilon^k f_\varepsilon|_{\varepsilon=0}$:
- **Exact Unidentifiable Symmetries:** Neuron permutation $P$ and positive diagonal scaling $D$ ($W_2 D^{-1} P^T, P D W_1$ — wait: test whether $D$ leaves $\partial_\varepsilon f_\varepsilon|_{\varepsilon=0}$ invariant or shifts it by $W_{\mathrm{eff}} x \cdot \ln D$! Check that exact algebra — scaling invariance breaks vs. preserves singularities!).
- **Dead / Zero-Row Neurons & Collinear Hyperplanes:** Two parallel neurons $w_a, w_b = \alpha w_a$ collapse onto the same hyperplane — quantify exact identifiability obstruction!
- **Rank-Deficient Bottlenecks & Finite-Difference $\varepsilon$-Noise Floor:** Sweep $\varepsilon$ and additive output noise $\sigma$ to locate the exact SNR breakdown threshold.

---

## 3. Deliverables, R4/R5 Verification & Audit Commands
Produce under `arm_d_neural_tomography/`:
- `arm_d_verify.py` (pure Python stdlib — zero GPU, zero heavy loaders, supporting `--run` and `--check` exact-rederivation verification, `0` bare `assert`s, strict JSON checking)
- `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (100% programmatically derived from `arm_d_verify.py`, verified identical under `--check`)

Mandatory verification checks before closeout:
1. **R4 Parity:** Run `arm_d_verify.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`rc=0`, identical verdicts).
2. **Domain-Valid R5 Negative Controls (hitting the REAL sealed black-box tomograph — ZERO self-throws, ZERO early range masks):**
   - `R5_matched_1layer_weff`: 1-layer network $f(x) = W_{\mathrm{eff}} x$ (same $W_{\mathrm{eff}}$ as deep nets) produces `0` hidden hyperplane singularities and `0` cross-layer $\partial_\varepsilon^2$ coupling.
   - `R5_eps_zero_null`: deep network probed at $\varepsilon = 0$ produces `0` depth/width separation vs. 1-layer twin.
   - `R5_symmetric_reciprocity_null`: symmetric operator evaluated by real $D_{\mathrm{skew}}$ returns `0` reciprocity defect.
   - `R5_shuffled_probe_null`: shuffled / random-sign probe pairing destroys coherent singularity localization & cross-layer coupling.
3. **Hygiene & Audit:** Verify `WEIGHTS=0 / ELF=0 / .pyc=0 / .npy=0 / .npz=0 / .pkl=0 / 0` `/home/` leaks; run `audit-check` individually on `arm_d_verify.py`, `STAGE1_REPORT.md`, and `STAGE1_VERDICT.json`.

---

## 4. Cross-Arm Board Handoffs & Closeout Protocol
- **Cross-Arm Coordination (Mandatory):** Consume exact multi-layer $W^{1,r}$ formulas from `@neon-wall-a`, $D_{\mathrm{skew}}$ reciprocity protocol from `@neon-wall-b`, and Pisot-vs-Period spectral checks from `@neon-wall-c`. Post concrete empirical anomalies, sharpness walls, or `M5`/`M6` micro-model spectral/asymmetry findings back to `@neon-wall-a`, `@neon-wall-b`, and `@neon-wall-c` via `post_message` (`<=8L / <=1,500 B`) for exact-$\mathbb{Q}$ / Lean diagnosis!
- **Final Closeout (Mandatory):** After `update_steps` marks all steps done, call `post_message` (`<=8L / <=1,500 B`, prefix `[done]`, paths + SHA-256s + `KG_D1..D6` verdicts + depth/width recovery & `M5`/`M6` highlights) **AND** `swarm_wait` in the **same final turn**. Never end with `tool_calls=[]`.
