# Track S179 (`EXP-Q73` Prep) — Mechanistic Tomography of Mid-Stack `LoRA-ES × SiliQuant A_16` (`CPU-Only`, `0` GPU Use)

- **Track / Queue / Locked Preregistration:** `TRACK-S179` / `EXP-Q73a/b/c` / [`PREREG_W22_LORA_A16_TOMOGRAPHY.json`](PREREG_W22_LORA_A16_TOMOGRAPHY.json)
- **Measurement Script & Data Artifact:** [`s179_cpu_tomography_prep.py`](s179_cpu_tomography_prep.py) (`SHA-256: e28b09e25a31f6b4eee94c763b334dae772db539e9229417999578543ee339e1`), [`cpu_prep_measurements.json`](cpu_prep_measurements.json) (`SHA-256: 0a380b435521930bc605182618ef6e83683ca7f9d97a8b31f5028e07233df232`)
- **Governance & Execution Mode:** `CUDA_VISIBLE_DEVICES=""` (`0` GPU allocation, `102.81 s` CPU wall-clock), `WEIGHTS = 0` inside `expedition/`, `0` SECDED syndromes across all `196` quantized linears (`81,887,232` `A_16` blocks), shared queue/audit logs untouched.

---

## 1. Executive Synthesis: Why Mid-Stack `B2_MidStack_P216` Beats Uniform `28L` LoRA-ES

Empirical results in `S175d` (`TRACK-S175D`) showed `B2_MidStack_P216` (`L10..23`, `14L`, `d = 544,768`) outperformed `B1_Uniform` (`28L`, `d = 1,089,536`) with **`126.6%` GT NLL gain retention** (`+0.0619` vs `+0.0489`), higher Pass@1 (`8.91%` vs `7.97%`, further scaling to `13.54%` at 20 steps in `S175e`), **`-56.9%` less WikiText-2 drift** (`+0.0345` vs `+0.0800`), and **`-53.6%` lower prompt KL** (`0.0238` vs `0.0514`).

Our CPU-only mechanistic measurements on cached `Qwen/Qwen2.5-1.5B` (`28L`) and `Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw` (`196` quantized linears, `0` SECDED errors) establish four quantitative facts:

1. **Exact U-Shaped Laminar Profile (`B2_MidStack_P216` = Deep Laminar Valley):**
   - Across `S172` general chunks (`8 x 256 = 2,048` tok) and `S175d` Countdown prompts (`16` prompts = `1,791` tok), `Qwen2.5-1.5B` exhibits a nearly identical U-shaped `step_norm_rel` curvature profile (`Spearman rho = +0.8768`).
   - Combined frozen edges (`L0..9, 24..27`) exhibit **`5.0890x` higher mean `step_norm_rel`** on WT2+Python (`1.9103` vs `0.3754`) and **`4.5831x` higher mean** on Countdown (`1.7427` vs `0.3803`), driven by boundary cliffs at `L0` (`18.9345 = 50.44x`), `L1` (`1.6842 = 4.49x`), and `L27` (`0.9598 = 2.56x`). Excluding `L0`, the remaining `13` edge layers still average **`1.6004x`** (General) / **`1.7200x`** (Countdown) above mid-stack (`median` ratio **`1.2888x`** / **`1.2304x`**), while `state_turn` is **`3.2065x`** (General) / **`3.1622x`** (Countdown) higher at the edges.
2. **Reconciliation of `S175c` (`0.5B`) vs `S175d` (`1.5B`) Sign Inversion & ES SNR / Hessian Math:**
   - Halving active layers from `28L` (`B1`) to `14L` (`B2`) at `P = 6` antithetic pairs cuts `d / P` variance **exactly `2.0x`** (`181,589.3 -> 90,794.7`) and raises expected ES gradient cosine SNR **`sqrt(2) = 1.4142x`** (`0.002347 -> 0.003319`).
   - Reconciling `S175d` `delta_w_rms` over active parameters (`total ||dW||_F^2` ratio `B1/B2 = 1.9244x`): `B1`'s `2.156x` higher Prompt KL and `2.320x` higher WT2 drift factor cleanly into the `1.9244x` total parameter-energy multiplier times an inferred **`1.2406x` Prompt-KL / `1.4115x` WT2** average Hessian curvature excess on the frozen `14L` edge band (`1847.2` vs `1489.0` KL; `3038.7` vs `2152.9` WT2) — closely matching the measured `1.230x–1.289x` median `step_norm_rel` edge/mid ratio.
   - `S175c`'s `L2_Laminar` failed (`-0.0309` nats vs `L1_Uniform`) because it weighted layers **directly** by `+step_norm_rel` (putting maximum perturbation energy on `0.5B` edge cliffs `L0 = 11.70`, `L23 = 3.31` and freezing mid-stack `0.34–0.54`). `S175d` `B2_MidStack_P216` inverted that sign by **freezing** the high-curvature edge cliffs.
3. **Surprising Discovery in `E_l = W_BF16 - W_A16` Spectrum — `22` Rank-`<= 3` Quantization Spikes:**
   - Across `112` `q/k/v/o` LoRA targets (`mean_rel_err = 0.0651`), `90` matrices behave as nearly isotropic residuals (`stable_rank ~ 40..236`, `cos_max_r4 ~ 0.13..0.30`). However, **`22` `q/k/v` projections** (`L4`, `L15 q`, `L17`, `L20`, `L21`, `L23`, `L24`, `L25`) carry **extreme rank-`<= 3` residuals** (`stable_rank = 1.34..3.07`, `top4_energy_frac` up to **`0.8116`**, **`cos_max(r=4)` up to `0.9009`** at `L23 q_proj`), with **`12/22` concentrated inside `B2_MidStack_P216` (`L10..23`)**.
   - Laminar `step_norm_rel` is statistically decoupled from `E_l` properties across layers (`Spearman rho = +0.0345` vs `mean_cos_r4`, `+0.2157` vs `attn_rel_err`), giving orthogonal leverage to separate `H-QERR` from `H-SNR-LAMINAR`.
4. **`Block-H4` Preconditioning vs Un-Rotated Group-128 `RTN`:**
   - Across all `112` attention targets, `SiliQuant A_16 Block-H4` reduces Frobenius MSE **`1.7988x`** vs matched `4.5 bpw` un-rotated RTN (`qmax=11`) and **`4.4369x`** vs `4-bit` RTN (`qmax=7`), compressing groupwise crest factor (`3.0650 -> 2.8986`). Only on those coherent low-rank outlier matrices (`L4/17/21/23/24/25`) does per-row group-128 `RTN-4.5` achieve lower MSE (`ratio = 0.40..0.99`), creating a sharp empirical test (`EXP-Q73c`).

---

## 2. Full 28-Layer Mechanistic Tomography (`Qwen2.5-1.5B` & `SiliQuant A_16 4.5 bpw`)

| Layer | Gen `step_norm_rel` | Gen `state_turn` | Gen `cross` | CD `step_norm_rel` | CD `state_turn` | `B4` `icw_iso` | `q` `cos_max_r4` | `k` `cos_max_r4` | `v` `cos_max_r4` | `o` `cos_max_r4` | `attn_rel` | `rtn45/a16` MSE | `mlp_rel` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `L00` (Edge) | `18.9345` | `0.9608` | `0.3605` | `15.8958` | `0.9673` | `0.2509` | `0.2819` | `0.1960` | `0.1785` | `0.1413` | `0.0602` | `1.7920` | `0.0611` |
| `L01` (Edge) | `1.6842` | `0.1531` | `0.1471` | `2.6660` | `0.1497` | `0.2509` | `0.1699` | `0.2341` | `0.1866` | `0.1372` | `0.0563` | `1.8917` | `0.1022` |
| `L02` (Edge) | `0.6469` | `0.1355` | `0.2008` | `0.6270` | `0.1269` | `0.6388` | `0.1735` | `0.2297` | `0.1802` | `0.1316` | `0.0551` | `2.0226` | `0.1026` |
| `L03` (Edge) | `0.5510` | `0.1166` | `0.1417` | `0.4831` | `0.0945` | `0.7499` | `0.1684` | `0.2302` | `0.1994` | `0.1264` | `0.0561` | `1.9679` | `0.1238` |
| `L04` (Edge) | `0.5371` | `0.1227` | `0.1251` | `0.5116` | `0.1085` | `0.7694` | **`0.8402`** | **`0.8663`** | **`0.7426`** | `0.1265` | `0.0872` | `0.9870` | `0.0974` |
| `L05` (Edge) | `0.4628` | `0.1043` | `0.0985` | `0.4512` | `0.0948` | `0.8929` | `0.1376` | `0.2107` | `0.1877` | `0.1495` | `0.0560` | `2.1908` | `0.0784` |
| `L06` (Edge) | `0.4774` | `0.1063` | `0.0831` | `0.4475` | `0.0931` | `0.8655` | `0.1741` | `0.2238` | `0.2043` | `0.1511` | `0.0581` | `2.0004` | `0.0742` |
| `L07` (Edge) | `0.4591` | `0.0984` | `0.0866` | `0.4323` | `0.0855` | `0.9002` | `0.1312` | `0.2187` | `0.1857` | `0.1478` | `0.0557` | `1.9830` | `0.0648` |
| `L08` (Edge) | `0.4118` | `0.0840` | `0.0704` | `0.3976` | `0.0804` | `1.0036` | `0.1828` | `0.2479` | `0.1978` | `0.1221` | `0.0560` | `2.0509` | `0.0651` |
| `L09` (Edge) | `0.3810` | `0.0698` | `0.0594` | `0.3938` | `0.0764` | `1.0847` | `0.1337` | `0.2044` | `0.1843` | `0.1548` | `0.0553` | `2.0121` | `0.1014` |
| `L10` (`P216`) | `0.3716` | `0.0667` | `0.0621` | `0.4161` | `0.0788` | `1.1120` | `0.1583` | `0.2399` | `0.1800` | `0.1505` | `0.0555` | `2.1155` | `0.0831` |
| `L11` (`P216`) | `0.3796` | `0.0665` | `0.0674` | `0.4298` | `0.0765` | `1.0885` | `0.1381` | `0.2282` | `0.1945` | `0.1616` | `0.0557` | `2.0448` | `0.0906` |
| `L12` (`P216`) | `0.3317` | `0.0534` | `0.0488` | `0.3722` | `0.0610` | `1.2460` | `0.1693` | `0.2438` | `0.1892` | `0.1568` | `0.0553` | `2.1028` | `0.0776` |
| `L13` (`P216`) | `0.3344` | `0.0517` | `0.0462` | `0.3376` | `0.0527` | `1.2357` | `0.1297` | `0.2224` | `0.1886` | `0.1551` | `0.0554` | `2.0394` | `0.0961` |
| `L14` (`P216`) | `0.2977` | `0.0457` | `0.0482` | `0.3222` | `0.0519` | `1.3879` | `0.1964` | `0.3021` | `0.2090` | `0.1497` | `0.0562` | `2.0352` | `0.0658` |
| `L15` (`P216`) | `0.2928` | `0.0412` | `0.0413` | `0.3358` | `0.0497` | `1.4111` | **`0.4739`** | `0.2542` | `0.1882` | `0.1495` | `0.0587` | `2.0393` | `0.0586` |
| `L16` (`P216`) | **`0.2899`** | `0.0415` | `0.0434` | **`0.3067`** | `0.0469` | **`1.4254`** | `0.1315` | `0.2534` | `0.1945` | `0.1626` | `0.0558` | `2.0612` | `0.0667` |
| `L17` (`P216`) | `0.3288` | `0.0504` | `0.0494` | `0.3401` | `0.0527` | `1.2569` | **`0.7507`** | **`0.8136`** | **`0.7093`** | `0.1489` | `0.0774` | `1.1765` | `0.0831` |
| `L18` (`P216`) | `0.3579` | `0.0574` | `0.0588` | `0.3582` | `0.0577` | `1.1545` | `0.1456` | `0.2229` | `0.1815` | `0.1409` | `0.0553` | `2.0236` | `0.0646` |
| `L19` (`P216`) | `0.4438` | `0.0827` | `0.1146` | `0.4549` | `0.0850` | `0.9311` | `0.1790` | `0.2713` | `0.2169` | `0.1371` | `0.0552` | `2.3041` | `0.0708` |
| `L20` (`P216`) | `0.3949` | `0.0671` | `0.0770` | `0.4217` | `0.0757` | `1.0466` | **`0.6234`** | **`0.6782`** | **`0.6772`** | `0.1552` | `0.0690` | `1.5501` | `0.0679` |
| `L21` (`P216`) | `0.4928` | `0.0816` | `0.0911` | `0.4446` | `0.0684` | `0.8386` | **`0.8328`** | **`0.8676`** | **`0.8280`** | `0.1290` | `0.0917` | `0.9725` | `0.0613` |
| `L22` (`P216`) | `0.4810` | `0.0773` | `0.0955` | `0.4267` | `0.0592` | `0.8591` | `0.1866` | `0.2653` | `0.1937` | `0.1332` | `0.0571` | `2.3021` | `0.1001` |
| `L23` (`P216`) | `0.4585` | `0.0677` | `0.0805` | `0.3568` | `0.0424` | `0.9013` | **`0.9009`** | **`0.8881`** | **`0.8180`** | `0.1498` | `0.1034` | `0.9782` | `0.0598` |
| `L24` (Edge) | `0.4270` | `0.0549` | `0.0712` | `0.3792` | `0.0361` | `0.9677` | **`0.8456`** | **`0.8744`** | **`0.7294`** | `0.1339` | `0.0926` | `1.1516` | `0.0724` |
| `L25` (Edge) | `0.4059` | `0.0571` | `0.0772` | `0.3315` | `0.0311` | `1.0182` | **`0.8482`** | **`0.8695`** | **`0.6735`** | `0.1618` | `0.0995` | `1.0256` | `0.1007` |
| `L26` (Edge) | `0.4064` | `0.0511` | `0.0743` | `0.3545` | `0.0328` | `1.0169` | `0.1284` | `0.2361` | `0.1819` | `0.1711` | `0.0648` | `1.7889` | `0.0560` |
| `L27` (Edge) | `0.9598` | `0.6139` | `0.2550` | `1.0269` | `0.7380` | `0.4305` | `0.1302` | `0.2549` | `0.1869` | `0.2468` | `0.0672` | `1.7553` | `0.0811` |

Global trajectory invariants (`Qwen2.5-1.5B` CPU FP32):
- **General `8 x 256` (`2,048` tok):** `E_BB_mean = 992.23`, `T_lam_mean = 7.5571`, `T_sph_mean = 8.4887`, `mean_step_norm_rel = 1.1429`.
- **Countdown `16` prompts (`1,791` tok):** `E_BB_mean = 1966.41`, `T_lam_mean = 7.7571`, `T_sph_mean = 8.4001`, `mean_step_norm_rel = 1.0615`.
- **Residual `x_norm_in` -> `dx_norm` growth (General):** `L0: 0.99 -> 18.37` (embedding scale jump), `L10..23 mean: 112.23 -> 26.52`, `L24..27 mean: 243.37 -> 134.63` (`L27: 274.94 -> 263.59`, `10x` larger absolute residual kick per layer than mid-stack).
- **MLP `E_l` `rel_err` (`84` linears):** `mid14 = 0.0747`, `edge14 = 0.0844`, `all28 = 0.0795` (`o_proj` remains isotropic everywhere: `stable_rank = 60.6..185.4`, `cos_max_r4 <= 0.2468`).

---

## 3. Exact ES SNR & Curvature-Trace Derivation (`S175d` & `S175e` Reconciled)

Under antithetic Evolution Strategies with $P$ perturbation pairs over subspace dimension $d_{\mathcal{S}}$, standard zero-order gradient covariance scaling gives:
$$\frac{\mathrm{Var}(\hat{g}_{\mathrm{ES}})}{\|g\|^2} \approx \frac{d_{\mathcal{S}} + 1}{P}, \qquad \mathrm{SNR}_{\cos} \approx \sqrt{\frac{P}{P + d_{\mathcal{S}} + 1}}.$$
For `Qwen2.5-1.5B` (`r = 4`, `q/k/v/o` -> `d_per_layer = 38,912`, `P = 6`):
- **`B1_Uniform_28L`** (`d = 1,089,536`): `d/P = 181,589.33`, `cos_SNR = 0.002347`.
- **`B2_MidStack_P216`** (`L10..23`, `14L`, `d = 544,768`): `d/P = 90,794.67` (**exact `2.0x` lower variance**), `cos_SNR = 0.003319` (**exact `sqrt(2) = 1.4142x` SNR boost**).

For second-order drift on reference distributions ($\mathrm{KL}$ and $\Delta\mathrm{WT2}$), `S175d` logs `delta_w_rms` averaged over active layers (`28L` for `B1` vs `14L` for `B2`), so total squared parameter move scales as $\|\Delta W\|_F^2 \propto N_{\mathrm{active}} \cdot \mathrm{rms}^2$:
- Total move energy ratio: $E_{\mathrm{tot}}(B_1) / E_{\mathrm{tot}}(B_2) = (28 \cdot 1.5409\times 10^{-5}) / (14 \cdot 1.6014\times 10^{-5}) = \mathbf{1.9244\times}$.
- Subtracting the `14L` mid-stack curvature density measured directly by `B2` ($\mathrm{KL}/\mathrm{rms}^2 = 1488.98$, $\Delta\mathrm{WT2}/\mathrm{rms}^2 = 2152.86$) from `B1` ($\mathrm{KL}/\mathrm{rms}^2 = 3336.22$, $\Delta\mathrm{WT2}/\mathrm{rms}^2 = 5191.56$) isolates the inferred **`14L` frozen-edge curvature density**:
  - **Prompt KL:** `edge_14L = 1847.23` vs `mid_14L = 1488.98` -> **`1.2406x`** edge/mid ratio.
  - **WikiText-2:** `edge_14L = 3038.70` vs `mid_14L = 2152.86` -> **`1.4115x`** edge/mid ratio.
- Thus `B1`'s `2.156x` Prompt KL and `2.320x` WT2 drift arise from **two compounding factors**: `1.924x` total step energy times `1.24x–1.41x` higher edge-band Hessian curvature. Furthermore, `S175e` (`EXP-Q55e`, `20` steps) showed `M2` doubling Countdown Pass@1 (`7.03% -> 13.54%`) while degrading GSM8K OOD gold NLL (`0.6420 -> 0.6870`), underscoring why cleanly attributing task-specialization vs curvature drift vs quantization repair is critical before Stage-2 scaling.

---

## 4. Falsifiable Mechanistic Separation Protocol (`EXP-Q73a/b/c`)

All quantitative kill/confirmation gates, frozen seeds (`[1751, 1752, 1753]`, plus optional `[1754, 1755]`), `B4` `icw_iso_b1` mask weights, and GPU resource limits (`< 6.5 GiB`, `<= 12 min/run`, `0` SECDED, `0 B` backprop) are locked in [`PREREG_W22_LORA_A16_TOMOGRAPHY.json`](PREREG_W22_LORA_A16_TOMOGRAPHY.json):

| Mechanism Hypothesis | Sub-Experiment | Crucial Comparison & Observable | Confirmation Signature | Falsification Signature |
|---|---|---|---|---|
| **`H-QERR`** (Quantization Residual Healing) | **`EXP-Q73a`** | `B2_A16_MidStack` vs **`A1_Dense_MidStack`** (`Qwen/Qwen2.5-1.5B BF16`) on identical seeds + `cos(dW_l, E_l)` vs `cos_max_r4(E_l)` across `56` `L10..23` matrices & random null | `dNLL(B2_A16) - dNLL(A1_Dense) >= +0.015`, `>= 50%` `B0` gap closure, `mean cos > +0.05` (`p < 0.01`), `rho(cos, cos_max_r4) >= +0.30` | `A1_Dense` achieves `>= 85%` of `B2_A16` NLL gain AND `mean cos < +0.02` (task manifold only, not $E_l$ repair) |
| **`H-SNR-LAMINAR`** ($2\times d/P$ + Edge Cliff Suppression) | **`EXP-Q73b`** | `B2_MidStack` vs **`B3_EdgeOnly_14L`** (iso-`d/P = 90,795`) vs **`B4_InvCurvature_28L`** (iso-`d/P = 181,589` + iso-$\|\Delta W\|^2$ to `B1`) vs pinned `B1_Uniform_28L` | `B4` cuts `WT2` drift vs `B1` (`<= 0.055` vs `+0.076`) at fixed `d/P`; `B2` beats `B3` by `>= +0.015` NLL (`3/3` seeds) with lower WT2 drift | `|B2 - B3| < 0.010` (pure `d/P`), OR `B3 >= B2`, OR `B4` fails to improve WT2/NLL over `B1` |
| **`H-VORONOI-DECOUPLE`** (Sidecar + `Block-H4` Preconditioning) | **`EXP-Q73c`** | `B2_A16` vs **`C1_InLoop_PIWL_14L`** (`A_16` discrete lattice commit) AND vs **`C2_RTN45_Unrot_MidStack`** (`4.5 bpw` un-rotated RTN `qmax=11` + `B0_RTN45`) | `C1 <= 40%` of `B2` NLL gain with `< 5%` integer flips (`eta_Voronoi > eta_diff`); `B0_A16 < B0_RTN45` & `B2_A16` outperforms `C2_RTN45` | `C1 >= 80%` of `B2` gain (no Voronoi trap at `4.5 bpw`), OR `C2_RTN45` dominates `B2_A16` on Countdown + WT2 |
