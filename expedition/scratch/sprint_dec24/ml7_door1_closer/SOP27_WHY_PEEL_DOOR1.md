# SOP-25 × SOP-27 Why-Peel & Door 1B (`ML-7-CLOSE`) Design — RTX 3080 Door 1 (`ML-7`)

**Scope & Provenance:** Strictly CPU-only forensic audit of `$HOME/Projects/expedition/scratch/sprint_dec24/ml7_door1_closer/` (`door1_ml7_closer.py`, `cycle1.json`, `cycle2.json`, `output.json`, `worked.json`, `DOOR1_ML7_REPORT.md`), `$HOME/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml6_factored_gauge/results_ml6.json`, plus safetensors headers / `config.json` / `chat_template.jinja` of `Dory 2.0-4B-BF16@d6a003a0` and `Inkling-2-Mini@c9d02830`. Zero GPU execution, zero Lean builds, zero external network calls.

---

## 1. Executive Verdict (`T1–T4` False-Bedrock Sieve Summary)

| Mystery / Failure | Apparent Cause (False Bedrock) | Sieve | Verified Bare Operator & Exact Witness |
|---|---|---|---|
| **M1:** Passive `W_in` SSE (`71.05%` in `ML-6`) vs live `ML-7B` losing 5/5 seeds to ALL 3 nulls (`KL 0.11189 > 0.11113`), while `RESTORE_O` cuts KL **`-35.97%`** & `C2_O` wins ALL metrics (`KL -19.77%`, `NLL 2.09206`, `Top-1 87.59%`) | "Weight-space SSE ranks downstream sensitivity; `W_in` dominates quantization error; `ML-7B` trace failed because MLP has noise" | **`T1` Proxy Inversion + `T2` Domain/Exponent Bug + `T3` Budget Leverage** | **Four compounding operators:** (i) `O` (`273.68M` = **`8.70%`** mixer params, `10.90%` passive SSE) writes **directly linearly** into the residual stream across **`4` recurrent passes** (`124` layer visits, `99.12%` of `C2_O` rows land in `L14..37`, **`94.51%`** of looped GDP `out_proj`!), yielding **`4.521×` higher KL-cut per param than `W_in`** (`+0.1461` vs `+0.0323` KL/B-param); (ii) `W_in` (`868.22M` = `27.61%`) sits behind sparse `ReLU²` masking (`z<=0` annihilates $\delta W_{\text{in}} u$) and `12,288 -> 3,072` averaging; (iii) `ML-7B` spent `56.5%` (`13/23` layers) of its uniform `1/8`-per-layer quota on `1×`-visited pre/post layers; (iv) **`door1_ml7_closer.py:372` contains an exact derivative-exponent bug (`4 * a.square()` = $4 z_+^4$ instead of $\left(\frac{d}{dz}z_+^2\right)^2 = 4 z_+^2 = 4 a$!) AND omits $\Delta W^2$**, creating a verified **`1024×`** rank inversion (Witness C) that hyper-overfits single calibration spikes and actively anti-selects high-error rows (`TRACE_0625` KL `0.11962` worse than `W4_RTN`!). |
| **M2:** `C2_DIAG_O` cuts KL **`-29.13%`** (`0.07876`) yet **raises held-out NLL `+0.0423` vs `W4_RTN` (`+0.0448` vs `C2_O`)** and **drops Top-1 `-1.20 pp` (`86.39% < 87.59%`)** | "KL and NLL trade off inherently under W4 scale clipping" | **`T1` First- vs Second-Order Metric Asymmetry + `T2` Rank-Deficient `λ=0` OOD Amputation** | **Exact two-part bare cause:** (i) **`door1_ml7_closer.py:109–115`** minimizes **undamped (`λ=0`)** calibration loss $\sum_{j\in g} H_{jj}(w_j-q_j)^2$ over **downward-only** multipliers `f ∈ [0.70, 1.00]` on **`575` STEM/code-only `CAL` tokens** (zero prose!). On sparse `ReLU²` `W_down` (`75%+` dead on `CAL`) and heavy-tailed channels, **`28.0%` of real Dory `L24 down_proj` groups slam into `f = 0.70`**, amputating `30%` off OOD/narrative weights with `H_{jj} ≈ 0` and contracting row norms to `0.9829` across `124` visits; (ii) By exact identity $\nabla_z(\mathrm{NLL} - D_{\mathrm{KL}})\big|_{q=p} = p - e_{y_t}$, **KL is 2nd-order Fisher ($\frac{1}{2}\operatorname{Var}_p(\delta z)$ weighted by high-$p$ syntax tokens)** whereas **NLL has a 1st-order linear bias $\mathbb{E}_p[\delta z] - \delta z(y_t)$ weighted `1.0` on rare OOD content tokens $y_t$**. Smoking gun: the 2 OOD literary prose blocks (`Blk0` Lighthouse `+0.1182`, `Blk3` Railway `+0.0941`; only `31.8%` of tokens) produce **`75.3%` (`+0.03376/+0.04483`) of `C2_DIAG_O`'s NLL damage**, while in-domain Python `Blk5` **improves BOTH NLL (`-0.0082`) and KL (`-0.0142`)**! |
| **M3 (`KG-D1C`):** `BF16_REF` scores `0/6` exact (`worked.json`: `1/6`, `5/6` truncated) | "4B looped model cannot solve elementary arithmetic/Python" | **`T4` Harness Floor Artifact** | `door1_ml7_closer.py:92` hardcoded `<think></think>` (`enable_thinking=False` from `chat_template.jinja`) with `16`-token limit (`worked.json` still disabled `<think>` and truncated at `48` tokens!). Enabling native `<think>\n` (`chat_template.jinja`) with `1024`-token EOS budget restores the BF16 baseline before quant comparison. |

---

## 2. Deep Why-Peel — Mystery 1: Passive `W_in` SSE (`71.05%`) vs Live `O` Dominance (`-35.97%` KL)

### 2.1 Parameter-Normalized Live KL Leverage vs Passive Weight-Space SSE
Direct header audit of `Dory 2.0-4B-BF16@d6a003a0` (`52` unique layers: `14` pre `L0..13` + `24` looped `4×` `L14..37` + `14` post `L38..51` = **`124` layer visits**; `3,144,548,352` total mixer weights) juxtaposed against `ML-6` identity-arm passive W4 SSE (`results_ml6.json`, `sI[1]`) and `ML-7` Cycle 2 leave-one-family-out restoration (`cycle2.json`, baseline `W4_RTN` KL = `0.111132`):

| Family | Matrices & Shapes | Mixer Params (%) | `ML-6` Passive W4 SSE Share | Live `RESTORE` KL (`ΔKL`, `%`) | Live NLL (`BF16 = 2.0861`) | **KL-Cut per B-Param** | Leverage vs `W_in` |
|---|---|---:|---:|---:|---:|---:|---:|
| **`O` (`o`, `out`)** | `6` GQA `(3072,3072)` + `23` GDP `(3072,3072)` | **`273.68M` (`8.70%`)** | **`10.90%`** (`out 9.89% + o 1.01%`) | **`0.071158` (`-0.039973`, `-35.97%`)** | **`2.078581`** (`< BF16`) | **`+0.146060`** | **`4.521×`** |
| **`W_in` (`up`)** | `23` MLP `(12288,3072)` | `868.22M` (`27.61%`) | `19.90%` (`69.4%–71.05%` all input-side `v,up,z,k,q,a,b`) | `0.083079` (`-0.028053`, `-25.24%`) | `2.078612` (`< BF16`) | `+0.032310` | `1.000×` |
| **`QKV` (`q,k,v`)** | `87` mats (`v 9216/1024`, `k 1536/1024`, `q 3072/512`) | `890.24M` (`28.31%`) | `38.18%` (`v 30.16 + k 5.45 + q 2.57`) | `0.088091` (`-0.023041`, `-20.73%`) | `2.118490` | `+0.025882` | `0.801×` |
| **`W_down` (`down`)** | `23` MLP `(3072,12288)` | `868.22M` (`27.61%`) | `19.69%` | `0.091535` (`-0.019597`, `-17.63%`) | `2.102255` | `+0.022572` | `0.699×` |
| **`GDP_gate` (`z,a,b`)** | `69` mats (`z 3072`, `b 288`, `a 96`) | `244.19M` (`7.77%`) | `11.31%` (`z 9.94 + b 1.00 + a 0.37`) | `0.121820` (`+0.010688`, **`+9.62%` worse**) | `2.098727` | `-0.043769` | `-1.355×` |

### 2.2 The Bare Operator: Loop-Amplified Residual-Injection Pullback vs Sparse-Gate Filtering
In Dory 2.0-4B (`door1_ml7_closer.py:350–442`), each layer visit $v$ executes $x^{(v+1)} = x^{(v)} + G_v M_v(\mathrm{RMSNorm}(x^{(v)}))$ with loop post-gate $G_v = \operatorname{diag}(1 + \text{gate\_head}_v)$ and recurrent seam update $s_{j+1} = s_j + (\mathbf{1}_{j=0} + g_{\text{exit},j})\,\alpha_j(x_j - s_j)$ across $J = 4$ passes over `L14..37`. Let $\Phi_{v \to \text{out}} = \frac{\partial z_{\text{logits}}}{\partial x^{(v+1)}}$ be the downstream Jacobian pullback.

1. **Direct Linear Residual Injection + 4-Loop State Feedback on `O`:**
   For any `o_proj` or `out_proj` (`29` matrices, all `3072 × 3072`), a weight quantization error $\delta O_l$ injects **ungated, linearly, and at full rank** directly into the residual stream:
   $$\delta x^{(v+1)} = G_v (\delta O_l)\, y_l^{(v)}, \qquad \mathbb{E}\big[\|\delta z_{\text{logits}}\|_F^2\big] \approx \sum_{v \in \mathcal{V}(l)} \operatorname{tr}\!\Big(\Phi_{v\to\text{out}} G_v (\delta O_l) \Sigma_{y_l}^{(v)} (\delta O_l)^\top G_v^\top \Phi_{v\to\text{out}}^\top\Big).$$
   For the `14` looped `O` layers (`11` GDP `out_proj` + `3` GQA `o_proj` in `L14..37`, ONLY `132.12M` params = **`4.20%`** of mixer weights!), three amplifiers stack multiplicatively:
   - **4× Multiplicity:** $|\mathcal{V}(l)| = 4$ passes per token (`self.h[i, typ]` sums `d` 4 times in `door1_ml7_closer.py:356`),
   - **Loop-Jacobian Compounding:** Pass-$j$ error feeds through `state_update` and `loop_seam` into passes $j+1, \dots, 3$ (`\prod_{j'=j}^{3} J_{\text{loop}}^{(j')}`),
   - **Recurrent GDP State Contamination:** In `11` looped GDP layers, `out_proj` maps the normalized 3-step Householder state readout `norm(y * silu(z)) * norm.weight` into the residual stream, which feeds subsequent layers' `k, v, a, b` writes into the persistent `(96, 64, 32)` state matrix $S_t$ across the entire sequence!
   **Empirical Proof in `output.json` (`C2_O` row allocation):** Global saved-diagonal-loss ranking (`select_outputs()`, `35,328` `W6` rows = **`23/58 = 39.66%`** of all `89,088` `O` rows, `+0.25 bpw` rel `W_in` = `+0.0690 bpw` all-mixer) placed:
   - **`35,016 / 35,328 = 99.117%` (`1459/1472`) inside the looped core `L14..37`** (`0 / 24,576 = 0.00%` in `pre L0..13`; `312 / 21,504 = 1.45%` in `post L38..51`),
   - **`31,936 / 33,792 = 94.508%` (`499/528`) of ALL looped GDP `out_proj` rows** — saturating **`6` full layers at `100.0%`** (`3,072/3,072` on `L25, 28, 30, 32, 35, 37`), `L18` at `99.90%` (`3,069`), plus `L19` looped GQA `o_proj` at `98.27%` (`3,019/3,072`)!
   - **Coverage leverage (`3.172×` = `92/29`):** Because `W_in` has `92/29 = 3.172×` more parameters than `O`, the identical `217,055,232`-bit budget upgrades **`39.66%`** of all `O` (and **`94.51%`** of looped GDP `out_proj`!) vs only **`12.50%` (`1/8`)** of `W_in`!

2. **Why `ML-7B` Lost 5/5 Seeds to ALL 3 Nulls (`NULL_RAND`, `NULL_MAG`, `NULL_FREQ_OR_SCRAMBLED`) — Exact Code Autopsy:**
   - **Defect 1 (Wrong Family + Sparse `ReLU²` Masking):** `ML-7B` spent `100%` of bits on `up_proj` (`W_in`), where every negative pre-activation `z_r <= 0` gives $\partial \operatorname{ReLU}(z_r)^2/\partial z_r = 0$, killing quantization noise before `down_proj` averages the surviving rows (`12,288 -> 3,072`). Moreover, `ML-6`'s `71.05%` passive SSE pooled ALL input-side projections (`v 30.16% + up 19.90% + z 9.94% + k/q/a/b`), NOT `up_proj` alone!
   - **Defect 2 (Uniform `1/8`-per-Layer Quota, `door1_ml7_closer.py:304`):** Forced `1,536/12,288` rows per MLP layer uniformly across all `23` MLP layers — wasting **`56.52%` (`13/23` layers: `6` pre + `7` post)** of the entire bit budget on `1×`-visited outer layers instead of concentrating on the `4×`-visited looped core (`10` MLP layers)!
   - **Defect 3 (Exact Calculus Bug `4 a^2 = 4 z_+^4` + Missing $\Delta W^2$, `door1_ml7_closer.py:364,372`):**
     For $a_r = \operatorname{ReLU}(z_r)^2 = z_{r,+}^2$, the local Jacobian of `down_proj @ a` wrt pre-activation $z_r$ is $2 z_{r,+} d_r$, so its exact squared pullback norm is:
     $$\left\|\frac{\partial (D a)}{\partial z_r}\right\|_2^2 (\delta w_r^\top u)^2 = \|d_r\|_2^2 \cdot \mathbf{4 z_{r,+}^2} \cdot (\delta w_r^\top u)^2 = 4 \|d_r\|_2^2 \cdot \mathbf{a_r} \cdot (\delta w_r^\top u)^2.$$
     Line `372` instead computed `score = 4 * (a.square() * inv).sum(0) * coeff`, **squaring $a_r$ a second time ($a_r^2 = z_{r,+}^4$!) AND omitting $\Delta_r = \sum_j H_{jj}[(w_{rj}-q_{4,rj})^2 - (w_{rj}-q_{6,rj})^2]$**.
   - **Exact-$\mathbb{Q}$ Witness C (`1024×` Rank Inversion):** Let Neuron 1 spike $z_1 = 4$ on $1$ of $100$ cal tokens with small weight error $\delta w_1 = 1/8$, and Neuron 2 fire steadily $z_2 = 1$ on $64$ of $100$ tokens with large error $\delta w_2 = 1$ (equal $\|d_r\|=1$). True importance ratio is $\frac{4 \cdot 64 \cdot 1^2 \cdot 1^2}{4 \cdot 1 \cdot 4^2 \cdot (1/8)^2} = \frac{256}{1} = \mathbf{256\times}$ in favor of Neuron 2. Broken `ML-7B` scores Neuron 1 at $4 \cdot 1 \cdot 4^4 = 1024$ vs Neuron 2 at $4 \cdot 64 \cdot 1^4 = 256$ (**`4×` inverted**, total **`1024×`** distortion!). Because `NULL_MAG` (`\|w_r\|_2^2`) correlates monotonically with W4 RTN error $\Delta_r \propto \|w_r\|_\infty^2$ with zero spike overfit, `NULL_MAG` (`KL 0.10639`, `NLL 2.08983`) and even `NULL_RAND` beat `ML-7B` (`0.11189`, `2.10556`) `5/5`, while `TRACE_0625` (`1/16` top trace rows) degraded KL to `0.11962` (worse than un-upgraded `W4_RTN`!).
   - **Why `ML-7A` (`H_1024 ⊗ O_3`, KL `0.12940`, `-16.44%`) Failed:** Rotating `W_in` rows spreads sparse outlier weights uniformly across all `3,072` input columns (`24` groups of `128`), increasing W4 group max-scale on previously quiet groups — identical to the `ML-5b` Diagonal-Gate Gauge Obstruction applied across RTN-128 group boundaries without an output-side variance equalizer!

---

## 3. Deep Why-Peel — Mystery 2: Why `C2_DIAG_O` Cuts KL `-29.13%` Yet Raises NLL `+0.0423`

### 3.1 Smoking-Gun Forensic Evidence from `cycle2.json` & `output.json`
Compare **`C2_O`** (no clipping) vs **`C2_DIAG_O`** (`C2_O` + undamped `C2_DIAG` clipping across all `231` matrices):
- `C2_O`: `NLL = 2.092064` (`< W4_RTN 2.094597`), `KL = 0.089165` (`-19.77%`), `Top-1 = 87.59%`.
- `C2_DIAG_O`: `NLL = 2.136895` (**`+0.044830` WORSE than `C2_O`**, `+0.042298` worse than `W4_RTN`), `KL = 0.078757` (`-29.13%`), **`Top-1 = 86.39%` (`-1.20 pp` WORSE than `C2_O`!)**.

Decomposing `ΔNLL = ΔKL + ΔCross` across all `6` held-out blocks (`1,168` tokens) against the **`8` `CAL` prompts (`575` tokens: 100% STEM/math/Python/JS/SQL/logic — ZERO narrative prose!)** exposes the exact mechanism:

| Held-Out Block (`n` toks, domain) | `BF16` NLL | `C2_O − W4` (`dNLL` / `dKL`) | `C2_DIAG_O − C2_O` `dNLL` | `C2_DIAG_O − C2_O` `dKL` | `dCross = dNLL − dKL` | `dTop-1` | Weighted `dNLL` Share |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`Blk0` (`184`, Lighthouse prose — OOD)** | `2.6696` | `-0.0403` / `-0.0423` | **`+0.1182`** | **`+0.0113` (worse!)** | **`+0.1068`** | **`-3.3 pp`** | **`+0.01861` (`41.5%`)** |
| **`Blk3` (`188`, Railway prose — OOD)** | `2.7657` | `-0.0030` / `-0.0185` | **`+0.0941`** | `-0.0274` | **`+0.1214`** | **`-3.2 pp`** | **`+0.01514` (`33.8%`)** |
| `Blk1` (`197`, odd-squares math) | `1.7611` | `+0.0129` / `-0.0099` | `+0.0205` | `-0.0033` | `+0.0238` | `+1.0 pp` | `+0.00346` (`7.7%`) |
| `Blk2` (`196`, Python `merge`) | `1.5305` | `+0.0052` / `-0.0040` | `+0.0178` | `-0.0063` | `+0.0241` | `-1.0 pp` | `+0.00299` (`6.7%`) |
| `Blk4` (`200`, 6-sided die prob) | `1.9028` | `+0.0069` / `-0.0431` | `+0.0353` | `-0.0216` | `+0.0569` | `+0.5 pp` | `+0.00605` (`13.5%`) |
| **`Blk5` (`203`, Python `intersection` — ID)** | `1.9603` | `+0.0004` / `-0.0150` | **`-0.0082` (BETTER!)** | **`-0.0142` (BETTER!)** | `+0.0060` | `-1.5 pp` | **`-0.00143` (`-3.2%`)** |
| **Total (`1,168` toks)** | **`2.0861`** | **`-0.0025` / `-0.0220`** | **`+0.04483`** | **`-0.01041`** | **`+0.05524`** | **`-1.20 pp`** | **`75.3%` from OOD prose (`31.8%` toks)!** |

*(Same split holds for `C2_DIAG − W4_RTN`: `Blk0+Blk3` drive **`62.1%`** (`+0.03330/+0.05363`) of the NLL blowup, while `Blk5` improves BOTH `dNLL = -0.0154` and `dKL = -0.0256`! Meanwhile `C2_O` actually beat `BF16` on `Blk0+Blk3` prose (`-0.00108`).)*

### 3.2 Exact Bare Mathematical Cause (Two Interlocking Operators)

1. **Operator 2A — Undamped (`λ = 0`) Rank-Deficient Diagonal Clipping (`door1_ml7_closer.py:109–115`):**
   `quant(x, bits, group=128, h=h)` minimizes $\sum_{j \in g} H_{jj}(w_j - q_j)^2$ over **strictly downward** scales `f ∈ {0.98, 0.96, ..., 0.70}` with **zero isotropic ridge prior (`λ = 0`)**. Because `H_{jj}` is estimated from only **`575` STEM-only tokens**, any group whose max-magnitude weight $|w_{j^*}|$ sits on a dead-on-CAL `ReLU²` neuron (`W_down`, `12,288` sparse inputs) or an OOD narrative-prose feature channel has $H_{j^*j^*} \approx 0$. Clipping $s \to 0.70 s$ pays `~0` calibration loss while cutting active-channel rounding error by `~51%` — **systematically amputating `30%` off OOD/tail weights and shrinking matrix row norms across `124` visits**.
   - **Exact-$\mathbb{Q}$ Witness B (`2.68×` OOD Blowup & Exact Ridge Threshold $\lambda^* = 4/7$):** Take a `g=128` W4 group (`cap=7`) with `112` active CAL weights $w_i = 1/2$ ($H_i=1$) and `16` OOD/dead-`ReLU²` weights $w_j = 7$ ($H_{\text{CAL},j}=0$, $H_{\text{OOD},j}=1$). At $\lambda=0$: $\mathrm{CAL}(f=1) = 112/4 = 28$ vs $\mathrm{CAL}(f=7/10) = 112/25 = 4.48$, so `C2_DIAG` **unconditionally selects `f = 0.70`**. True OOD error jumps from $28$ to $112/25 + 16(21/10)^2 = 1876/25 = \mathbf{75.04}$ (**`67/25 = 2.68×` WORSE!**). Adding Empirical-Bayes ridge $\tilde H_j = H_j + \lambda \bar H$ ($\bar H = 7/8$) yields exact equilibrium $112(1+\frac{7}{8}\lambda)(\frac{21}{100}) = 16(\frac{7}{8}\lambda)(\frac{441}{100}) \iff \lambda^* = \frac{2352}{4116} = \mathbf{4/7 \approx 0.5714}$; for all $\lambda \ge 4/7$, the destructive `f=0.70` clip is **provably blocked**!

2. **Operator 2B — Exact First-Order NLL vs Second-Order Forward-KL Metric Asymmetry:**
   Differentiating $\mathrm{NLL}(q) = -\log q(y_t)$ and $D_{\mathrm{KL}}(p \| q) = \sum_v p(v)\log\frac{p(v)}{q(v)}$ wrt logits $z^{(q)}$ at $q = p = p_{\text{BF16}}$ yields the exact identity:
   $$\nabla_{z^{(q)}} D_{\mathrm{KL}}(p \| q)\big|_{q=p} = 0, \qquad \nabla_{z^{(q)}} \mathrm{NLL}(q)\big|_{q=p} = p - e_{y_t},$$
   $$\implies D_{\mathrm{KL}}(p \| q) = \tfrac{1}{2}\operatorname{Var}_p(\delta z) + O(\|\delta z\|^3), \qquad \mathrm{NLL}(q) - \mathrm{NLL}(p) = \underbrace{\big(\mathbb{E}_p[\delta z] - \delta z(y_t)\big)}_{\mathbf{O(\delta W_\perp)\text{ LINEAR BIAS!}}} + \tfrac{1}{2}\operatorname{Var}_p(\delta z) + O(\|\delta z\|^3).$$
   - **Why KL drops `-29.13%` while NLL jumps `+0.0423`:** Forward KL weights every vocabulary token $v$ by $p_{\text{BF16}}(v)$, dominated by frequent/syntax/in-domain tokens served by $S_{\text{CAL}}$ (`H_{jj}` large) — cutting $\delta W_{\parallel}$ slashes $\frac{1}{2}\operatorname{Var}_p(\delta z)$. Conversely, rare OOD narrative content tokens $y_t$ (`Blk0/Blk3`, BF16 NLL `2.67–2.77`, $p(y_t) \approx 0.065$) receive `~15×` smaller weight in KL than their **`1.0` first-order linear weight in NLL**! Amputating $W_\perp \to 0.70 W_\perp$ creates a systematic negative bias $\delta z(y_t) < 0$ on OOD ground-truth tokens, exploding NLL linearly (`+0.1182`, `+0.0941`) and flipping Top-1 (`-3.3 pp`, `-3.2 pp`) even as KL drops!
   - **Exact-$\mathbb{Q}$ Witness A (3-Token Closed-Form Inversion):** Let $p = (16/20, 3/20, 1/20)$ with OOD target $y_t = 2$, $q_{\text{RTN}} = (14/20, 5/20, 1/20)$, and $q_{\text{DIAG}} = (16/20, 7/40, 1/40)$ (zero error on top token, half mass on rare target). Exact rational check: $\exp(20 D_{\mathrm{KL}}(p\|q_{\text{RTN}})) = (8/7)^{16}(3/5)^3 \approx 1.8295 > \exp(20 D_{\mathrm{KL}}(p\|q_{\text{DIAG}})) = (6/7)^3 \cdot 2 \approx 1.2595$ (**KL drops `-61.81%`**: `0.03020 -> 0.01154`!), **YET** $\Delta\mathrm{NLL}_{\text{RTN}} = 0$ while $\Delta\mathrm{NLL}_{\text{DIAG}} = +\ln 2 = \mathbf{+0.6931}$!

### 3.3 Real Dory Weight Verification (`L24 down_proj` & `L25 out_proj`, CPU-Only) & Lossless Fix
Direct CPU simulation on real `Dory 2.0-4B` weights (`256` rows, `g=128`, W4 `cap=7`, `75%`-sparse `ReLU²` `H_cal`/`H_ood` on `L24 down_proj`; heavy-tail log-normal $\sigma=1.5$ on `L25 out_proj`):

| Real Dory Tensor & Clipping Rule | `f <= 0.70` Rate | `CAL` MSE vs RTN | **`OOD` MSE vs RTN** | **`ISO` (`H=1`) MSE** | Mean Row Norm Ratio |
|---|---:|---:|---:|---:|---:|
| `L24 down_proj` — **`C2_DIAG` (`λ=0.0, f>=0.70`, raw)** | **`28.0%`** | `-49.48%` | **`-2.14%`** (collapsed!) | `-2.39%` | **`0.9829`** (`-1.71%`/layer!) |
| `L24 down_proj` — **Damped (`λ=1.0, f>=0.84`, raw)** | **`0.0%`** | `-35.14%` | **`-15.99%` (`7.5×` better!)** | `-15.03%` | **`0.9958`** (`4.1×` less drift) |
| `L24 down_proj` — **Pure Isotropic (`H=1, f>=0.84`, raw)** | **`0.0%`** | `-18.65%` | **`-18.65%` (`8.7×` better!)** | **`-18.65%`** | `0.9939` (**ZERO cal overfit!**) |
| `L25 out_proj` — **`C2_DIAG` (`λ=0.0, f>=0.70`, raw)** | **`15.5%`** | `-34.51%` | `-9.51%` | `-8.68%` | `0.9872` |
| `L25 out_proj` — **Damped (`λ=1.0, f>=0.84`, raw)** | **`0.0%`** | `-26.31%` | **`-15.94%`** | **`-15.93%`** | **`0.9954`** |
| *(Ablation note: OLS refit $s^*=\langle v,n\rangle_{\tilde H}/\langle n,n\rangle_{\tilde H}$ contracted norm MORE (`0.9905 < 0.9958`) by Cauchy–Schwarz — rejected!)* | — | — | — | — | — |

**Exact Lossless Fix (Zero Extra Bits):**
1. **Family-Split Damped Clipping:** Apply **Pure Isotropic MSE clipping (`H=1`, `f ∈ [0.84, 1.00]`)** on sparse-input `W_down` (`-18.65%` OOD MSE, zero calibration shift); apply **Empirical-Bayes Ridge-Damped Hessian** $\tilde H_j = H_j + \lambda \bar H$ (`λ = 1.0`, above $\lambda^* = 4/7$; floor guard `f_min = 0.84`) on dense-input `O`, `QKV`, `W_in` (`-15.94%` OOD MSE, `norm = 0.9954`, `0.0%` cliff amputations); keep `GDP_gate` (`a, b, z`) unclipped (`f = 1.00`) to avoid non-additive decay distortion!
2. **Balanced Multi-Domain Calibration (`>= 2,048` tokens: `50%` Literary Prose + `50%` STEM/Code/Math)** — kills the STEM-only `H` blindspot while holding `eval` strictly disjoint!

---

## 4. Door 1B (`ML-7-CLOSE`) Specification — Minimal Falsifiable Cross-Model RTX 3080 Strike

### 4.1 Cross-Model Target Verification (`Dory 2.0-4B` × `Inkling-2-Mini`)
Both target checkpoints are locally cached (`HF_HUB_OFFLINE=1`) and share the **exact looped-core residual-injection topology** (`<= 5.75 GiB` VRAM via layer streaming on RTX 3080):

| Architecture Property | **Model 1: `Dory 2.0-4B-BF16@d6a003a0`** | **Model 2: `Inkling-2-Mini@c9d02830`** |
|---|---|---|
| **Loop Topology** | `52` layers: `14` pre (`L0..13`) + `24` looped **`4×`** (`L14..37`) + `14` post (`L38..51`) = **`124` visits** | `24` layers: `6` pre (`L0..5`) + `12` looped **`3×`** (`L6..17`) + `6` post (`L18..23`) = **`48` visits** (`loop_config.gate_rank=64`) |
| **Mixer / Residual Structure** | `23` GDP (`3`-step Householder) + `6` GQA + `23` `ReLU²` MLP; `hidden=3072` | `20` SWA + `4` Global Attn + `AttnRes` (`6`-layer blocks) + `128`-expert top-`8` MoE (`native MXFP4 U8` `L0..22`, `FP8` `L23`); `hidden=2304` |
| **Target `O` Family (Direct Linear Residual Injection)** | `29` mats (`6` `o_proj` + `23` `out_proj`, `(3072,3072)`): **`273.68M`** (`8.70%` mixer); looped `L14..37` = `14` mats (`132.12M`) | **`24` BF16 `attn.wo_ud.weight`** (`(2304,3072)`): **`169.87M`** (`26.31%` of `645.58M` BF16 dense attn); looped `L6..17` = `12` mats (`84.93M`, `0.51%` of `16.64B` total!) |
| **Equal-Bit `W4/W6` Budget** | `35,328` `W6` rows (`217.06M` extra bits = **`+0.25 bpw` rel `W_in`**, `+0.069 bpw` all-mixer; covers `39.66%` of `O`) | `27,648` `W6` rows (`169.87M` extra bits = **`+0.263 bpw` rel BF16 dense attn**, `+0.010 bpw` total LLM; covers **`50.0%` of all `wo_ud` = `100%` of looped `L6..17`!**) |
| **Quantization Scope** | All `231` mixer weights (`W4` g128 base, `q8_0` KV cache if KV enabled); `embed`/`lm_head`/`norms`/`loop_seam` BF16 | All `24`-layer BF16 dense attn projections (`wo_ud, wq_du, wk_dv, wv_dv, gate_attn`, `645.58M`) `W4` g128 base while preserving native upstream `MXFP4/FP8` experts + `attn_res`/`controllers` BF16! *(Tests whether looped-`O` protection recovers the dense-attn W4 drop on a live 16.6B looped MoE!)* |
| **Chat Template (Native Thinking ON)** | `Dory/chat_template.jinja`: `<\|im_start\|>assistant\n<think>\n`, EOS `11`, `max_new_tokens=1024` | `Inkling/chat_template.jinja`: native `emit_thinking_effort()`, EOS `199999` / `<\|content_model_end_sampling\|>`, `max_new_tokens=1024` |

### 4.2 Fixed Unified Saved-Loss Cross-Projection Allocator (`D1B-FIXED`)
For every quantizable projection $M$ and output row $r$, compute **bits-normalized loop-weighted saved loss**:
$$S(M, r) = \frac{g_{M,r} \cdot \sum_{j=1}^{d_{\text{in}}(M)} \tilde H_{M,jj}\,\Big[\big(w_{rj} - q_{4}^{\text{damp}}(w)_{rj}\big)^2 - \big(w_{rj} - q_{6}^{\text{damp}}(w)_{rj}\big)^2\Big]}{2 \cdot d_{\text{in}}(M)},$$
where:
- $\tilde H_{M,jj} = H_{M,jj} + \lambda \bar H_M$ (`λ = 1.0` on dense inputs, `H = 1` isotropic on sparse `W_down`), summed over **all loop visits** (`4×` Dory / `3×` Inkling) across a **balanced `2,048`-token calibration set (`16` prompts: `8` narrative prose + `8` STEM/code/math)**;
- **Residual-Pullback Weight $g_{M,r}$:** For `O` (`o_proj`, `out_proj`, `wo_ud`), $g_{O,r} = \frac{1}{|\mathcal{V}|}\sum_v (1 + \text{gate\_head}_{v,r})^2$ (or `1` on unconditioned layers); for `W_in` (`up_proj`), use the **exact corrected `ReLU²` derivative** $g_{\text{up},r} = \frac{4\|d_r\|_2^2}{T}\sum_{t,v} a_{t,v,r} / \mathrm{RMS}(x_{t,v})^2$ (strictly **$4 a$, NOT $4 a^2$!**); for `W_down`, $g_{\text{down},r} = 1$ (automatically priced `4×` per row by denominator $2 \cdot 12288$!);
- Select rows globally (greedy knapsack by $S(M, r)$) up to exact bit budget `B` (`O`-only arm `D1B_O_DAMP` AND cross-projection arm `D1B_CROSS_DAMP` over `O + W_in + QKV + W_down` on Dory / `wo_ud + wq_du + wk_dv + wv_dv + gate_attn` on Inkling!).

### 4.3 Arm Matrix (`8` Core Arms × Both Models, Strictly Matched Bit Budget & Fresh Held-Out Split)
- **Datasets (Zero Cycle-2 Leakage!):**
  - `CAL_BAL`: `16` prompts (`8` prose + `8` STEM/code, `2,048–2,560` tokens, SHA-256 pinned, disjoint from `Cycle 1/2` `CAL` and `BLOCKS`).
  - `EVAL_FRESH`: `12` held-out blocks (`6` narrative prose + `6` STEM/code/math, `>= 2,400` targets, reported BOTH pooled AND stratified prose-vs-STEM!).
  - `GEN_12`: `12` exact-answer multi-step reasoning tasks (`6` original `TASKS` + `6` fresh arithmetic/code/logic tasks, native thinking template, `max_new_tokens=1024`).
- **Arms (identical bit budget `B` across all mixed-precision arms; `5` seeds for random nulls, Holm–Bonferroni + sign-test paired on `12` blocks):**
  1. `BF16_REF` (native checkpoint baseline; **Pre-gate:** must hit `>= 10/12` on `GEN_12` and `>= 5/6` on original `TASKS` with `100%` EOS before quant arms run!).
  2. `W4_RTN` (uniform symmetric W4 g128 baseline).
  3. `NULL_ISO_CLIP` (`0` extra bits: pure isotropic `H=1, f ∈ [0.84, 1.00]` clipping — isolates zero-bit clipping gain!).
  4. `NULL_RAND_O` (`5` seeds: random `O` rows at exact budget `B` + isotropic/damped clip — tests whether global saved-loss ranking beats random `O`!).
  5. `NULL_UNIF_O` (uniform per-layer `O` quota `B / n_O` across all `29`/`24` layers + damped clip — tests whether loop concentration beats uniform `O`!).
  6. `NULL_WIN_FIXED` (equal-bit `W_in`-only with corrected `4 a · ΔW^2` score + damped clip on Dory; `wq_du/gate_attn`-only on Inkling — tests `O` vs `W_in` after fixing Cycle 1's bugs!).
  7. **`D1B_O_DAMP`** (Primary Candidate 1: Family-split damped clipping `λ=1.0, f_min=0.84` + `H=1` on `W_down` + global saved-loss `O` `W6` allocation).
  8. **`D1B_CROSS_DAMP`** (Primary Candidate 2: Same damped clipping + cross-projection bits-normalized saved-loss `W6` across `O + W_in + QKV + W_down` / all Inkling dense attn!).
  *(Optional 1-arm diagnostic `D1B_C2_DIAG_O_REPLAY` on `EVAL_FRESH` to verify reproduction of the `λ=0` prose NLL blowup and confirm `D1B_O_DAMP` cures it on the exact same fresh split!)*

### 4.4 Explicit Kill Gates (`KG-D1B-1..4` — Ship Only If ALL 4 Pass on BOTH Models)
- **`KG-D1B-1` (Generation Floor & Parity):** `BF16_REF` scores `>= 10/12` on `GEN_12` (`100%` EOS); winning `D1B_*` arm matches or exceeds `W4_RTN` exact accuracy AND stays within `<= 1/12` of `BF16_REF` on both models.
- **`KG-D1B-2` (Dual KL + NLL Breakthrough — NO NLL Penalty!):** Winning `D1B_*` achieves **`>= 30.0%` relative KL reduction vs `W4_RTN`** (`KL <= 0.70 * KL_W4`) **AND strictly lowers BOTH pooled NLL AND OOD-prose-subset NLL vs `W4_RTN`** (`NLL_D1B < NLL_W4` overall AND `NLL_prose_D1B < NLL_prose_W4`, plus `Top-1_D1B > Top-1_W4`).
- **`KG-D1B-3` (Null Dominance):** Winning `D1B_*` beats `NULL_ISO_CLIP`, `NULL_RAND_O` (`5/5` seeds), `NULL_UNIF_O`, and `NULL_WIN_FIXED` on KL **and** NLL (`Holm p < 0.05` on paired block deltas).
- **`KG-D1B-4` (Hardware & Export Readiness):** Peak VRAM `<= 6.0 GiB` on RTX 3080 (`allocated_exit == 0`), `0` bare asserts, bit-exact mask/scale SHA-256 manifests (`W4/W6` G128 compatible with Siliquant/GGUF mixed-precision packager -> direct PR/checkpoint ship on `Dory 2.0-4B` and `Inkling-2-Mini`!).
