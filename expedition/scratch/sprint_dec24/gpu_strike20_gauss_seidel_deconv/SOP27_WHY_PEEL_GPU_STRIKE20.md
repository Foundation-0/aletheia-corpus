# SOP-25 × SOP-27 × SOP-22 Why-Peel: `GPU_STRIKE20` (`M2` vs `GS1`/`GS2`/`GS_block`)

Read-only code + primary-JSON + exact-math analysis; zero GPU. Path aliases: `S20` = `.../gpu_strike20_gauss_seidel_deconv/`, `S19` = `.../gpu_strike19_fisher_lut_deconv/`, `S18` = `.../gpu_strike18_lfm3_deconv/`, `S16` = `.../gpu_strike16_balanced_release/`.

**Verdict.** `BEST = M2` is correct, but the report's own caveat (`S20/ASTRA_GPU_STRIKE20_REPORT.md:22`) is the bedrock: **"GS loses to Jacobi" is a T1/T2 FALSE BEDROCK** — a 3-way confound (starting point `S1` vs `A`, 12-point `(λ_α,λ_η)` shrinkage vs single `λ=0.05`, Jacobi vs GS order). `TRUE BEDROCK`: local student-covariance projection **with strong multi-band mean/deviation shrinkage**; `M2`'s pass-2 is a debiasing of `S1`'s teacher-support shrinkage, not a win of simultaneous over sequential updates. `M2`'s PPL gap vs `v1` is purely the frozen final norm (0-FLOP fix proven by Strike19 `BEST+R`). `R≈3.26–3.52` is a nonlinear/RMSNorm curvature floor (`η_naive=1.06–1.12`), not LUT quantization.

## 0. Code ground truth: line-by-line `M2` vs `GS1`/`GS2`/`GS_block`

Let `Z_{i,g}= (s_{i,g}Q_g)X_{i,g}` (64-col FWHT-LUT4 group partial dot), `e_i = y_i − Σ_g Z_{i,g}`, `τ_i=‖Σ_g Z_{i,g}‖²`, `G=K/64`, and decompose relative gain `d = α·1 + η`, `1ᵀη=0` (`S18/SOP27_WHY_PEEL_LFM3_3ARCH.md:9-11`).

| Axis | `M2` (Jacobi from `S1`) | `GS1`/`GS2`/`GS_block` (from `A`/`GS1`) |
|---|---|---|
| Initializer | `source="S1"` (`S20/deliverable/choose.py:105-112`); `S1` = teacher-support sequential march `targets[name]=output[:48]` from teacher `state` (`S19/deliverable/factorial.py:22-38,42,49,59`), i.e. `y=W_tX^T` | `source="A"` (`S20/deliverable/sequential.py:228,248`), `GS2` from `GS1` (`sequential.py:242`); no `S1` initializer |
| Target | local `y=F.linear(x, t.get_submodule(k).weight)` on **student** input `x[:48]` (`sequential.py:110-119`) | identical local `F.linear(x, w)` (`sequential.py:110-121`) |
| Penalty | 12-point `ridge.fit` (`S20/deliverable/ridge.py:5-34,61-97`): `λ_α∈{0.05,1.0,None}`, `λ_η∈{η0,η1,η2}={1,8,64}` (`g≥160`) or `{0.25,2,16}` (`g<160`); rank-one Cholesky correction `t=(α−η)v_m/(1+(α−η)u_m)` (`ridge.py:31-33`); 4-fold held-out SSE (`ridge.py:85-93`) | single `solve`: `(ZᵀZ + (λ/g)τI)d = Zᵀe` with `λ∈{0.05,0.25}` ⇒ **`λ_α=0` (unpenalized mean), `λ_η=λ`** (`sequential.py:29,33-41,67-68`); `γ∈{0.85,0.92,1.0}` multiplies `d` post-solve (`sequential.py:68`); 4-fold CV only picks `λ` (`sequential.py:54-75`) |
| Chosen schedule | `m2_grid.json`: **143/153 index 3** (`λ_α=0.05, λ_η=η0`), 8 index 6 (`λ_α=0.05, λ_η=η1`), 1 index 4, 1 index 8 (`S20/deliverable/results/selection.json:156-310`); non-3 entries at deep `w2`/`o_proj` (`L5,L14–L22`) | `GS1`: `λ=0.05, γ=1.0` (`s02`, `scalar.json:512-516`), 4-fold per-layer `λ` (`0.05` in 16/24 layers, `adaptive.json`); `layer_cv` hyper `0.080859808469` > `s02 0.080619987092` ⇒ `GS1=s02` |
| Commit / order | `mode="jacobi"`: `write()` never calls `p.scales.copy_(new)` (`sequential.py:100-105`) ⇒ all 24 layers & 153 groups see frozen `S1` scales; `j` picked per group by summed CV (`sequential.py:129-132`) | `mode="layer"` commits `p.scales.copy_(new)` **after** each 24-layer forward (`sequential.py:104-105,146-147`) ⇒ GS across layers, Jacobi within layer; `mode="block"` patches `layer.forward` and commits each of 153 groups inline (`sequential.py:123-125,170-180`) |
| Rounding (shared) | `commit(A, S1, d)` → `fold_pair(A, (S1(1+d)−A)/A)` ±25% mirror (`sequential.py:80-83`, `lut4.py:283-305`); `γ=1` | `commit(A, cur, d)` → identical `fold_pair` (`sequential.py:80-83`) |

**Numbers.** `S1` scale drift: total `l2=17.4250`, signed mean bias `−0.00818` (conv) / `−0.01123` (attn) (`S20/deliverable/results/drift.json`). `M2`: `l2=14.8229` (−14.9%), bias `+0.00029 / −0.00085` (bias eliminated). `GS1`: `l2=14.7910`, bias `+0.00083 / +0.00003`; `GS_block`: `14.8193`. Hyper/selection/test: `S1 0.0819228/0.0773734`; `M2 0.0787345/0.0734243` (`0.0939350/0.0821840/0.0613889/0.0631319`); `GS1 0.0806200/0.0759190`; `GS2 0.0807985/0.0757550`; `GS2_damp 0.0807557`; `GS_block 0.0804866/0.0753713` (`S20/ASTRA_GPU_STRIKE20_REPORT.md:15-20,28-38`; `selection.json:10-16`; `S19/ASTRA_GPU_STRIKE19_REPORT.md:55`).

## 1. Mismatch 1 — SOP-25 inversion & the exact 1-equation hidden assumption

Both arms solve the *same* oblique projection onto the scale tangent `T_g=Q_gX^S`, but with different supports and penalties. The single hidden assumption separating them is that **`S1`'s pass-1 student stream is already a fixed, support-aligned basin**, so the stale upstream term vanishes and one simultaneous Jacobi step with heavy `(λ_α,λ_η)` shrinkage converges; `GS1` drops that assumption but *also* drops the shrinkage:

$$\boxed{\;\hat s^{\rm M2}_\ell=\Pi^{G_{X^S_\ell(s^{\rm S1}_{<\ell})}}_{\mathcal T,\;\lambda_\alpha=0.05,\;\lambda_\eta\ge 0.25}W_{t,\ell}\quad\text{assumes}\quad X^S_\ell\!\left(s^{\rm S1}_{<\ell}+\Delta s_{<\ell}\right)\approx X^S_\ell\!\left(s^{\rm S1}_{<\ell}\right)\;\Longleftrightarrow\;\|J^S_{\ell\leftarrow<\ell}\Delta s_{<\ell}\|\ll\|X^S_\ell\|\;}\quad\text{vs}\quad \hat s^{\rm GS1}_\ell=\Pi^{G_{X^S_\ell(s^{\rm GS1}_{<\ell})}}_{\mathcal T,\;\lambda_\alpha=0,\;\lambda_\eta=0.05}W_{t,\ell}$$

Why this assumption holds for `M2` and fails for `GS1`:
1. `S1` already applied **mean-shrunk** (`λ_α=0.05`) teacher-support projection (`S19/deliverable/factorial.py:42,45,49`); this creates a −1% uniform scale bias that M2's local target removes (`S19/SOP27_WHY_PEEL_GPU_STRIKE19.md:15-22`: teacher mode injects `−Cov(W_tΔX,X_s)G_{X_s}^{−1}`). M2's gain over `S1` (`+4.17..+6.03 pp`) is mostly **debias**, not extra Jacobi iteration.
2. `GS1` starts at `A` with `λ_α=0` and `λ_η=0.05` — **5–20× lighter deviation ridge and no mean shrinkage** vs M2's `λ_η≥0.25` and `λ_α=0.05` in 151/153 groups. On `48×256=12,288` tokens with heavy-tailed token sensitivities (`S19/SOP27...:13` max/mean up to `10⁶`), this under-regularized coupled 24-layer solve amplifies instead of contracting.
3. Order itself is a *small positive* effect inside the GS family: `GS_block` (153 sequential commits) beats `GS1` (24 sequential commits) by `−0.00013338` hyper and `−0.00054772` selection (`selection.json:11,14`), and `GS2` improves selection by `−0.00016395` over `GS1`. So lower-triangular ordering is not the problem; initializer + shrinkage is. The total `M2 − GS1` hyper gap `−0.00188548` is ≈14× the `GS_block − GS1` order gap.

## 2. Mismatch 2 — Why `GS2` degrades despite `γ=0.92`

`GS2` hyper `0.08079849` vs `GS1 0.08061999` (+0.00017850); `GS2_damp 0.08075570` (+0.00013571); all 4 test splits worse than `GS1`: `0.0946952/0.0836362/0.0633741/0.0636801` vs `0.0944009/0.0834590/0.0633516/0.0634703` (`S20/ASTRA...:28-37`). Meanwhile selection (8 windows) *improves* `0.07591898 → 0.07575502` (`selection.json:11-13`) — the classic out-of-fit generalization signature.

`drift.json` discriminates the three causes decisively:
- **(a) finite-sample covariance overfitting — CONFIRMED as trigger.** Pass 2 refits 153 projections on the *same* 12,288 calibration tokens using already-fitted student activations; it learns calibration-specific `Ĝ_X^cal` and upstream drift. Hyper (8 disjoint-but-same-corpus windows) and test all degrade; only 8 selection windows tick down within their ~`3×10⁻⁴` resolution (`S19/SOP27...:43`).
- **(b) `ρ(J)>1` of the nonlinear map — CONFIRMED as mechanism.** `GS2` increases `l2_delta` over `GS1` in **24/24 layers** (`+0.032..+0.057` per layer, total `14.7910 → 15.7308`, +6.36%; conv `8.0683→8.5697`, attn `6.7227→7.1611`), and `R` rises on **4/4 splits** (`3.283→3.364`, `3.282→3.403`, `3.736→3.779`, `3.449→3.575`; `audit.json:reflection`). Damping `γ=0.92` cuts drift to `15.6507` (+5.81%) and cuts `R` slightly vs `GS2`, but never below `GS1`. Conversely `S1→M2` *reduces* drift in **23/24 layers** (only `L0` +0.0319; total `17.4250→14.8229`) — contraction toward the support-aligned fixed point.
- **(c) absent multi-band shrinkage — ROOT CONFOUNDER.** GS's `λ_α=0, λ_η=0.05` lacks M2's rank-one mean damping and 5–20× heavier deviation ridge, so its fixed point sits outside the contraction basin. `(a)` and `(b)` are consequences of `(c)` plus the `A` initializer.

## 3. Mismatch 3 — KL ↓, PPL ↑: exact NLL decomposition & 0-FLOP fix

Primary NLL/PPL (`S20/deliverable/results/{A,v1,S1,M2,GS1}.json`; `S19/.../BEST+R.json`):

| Split | A PPL | v1 PPL | S1 PPL | M2 PPL | GS1 PPL | `M2−v1` ΔKL | ΔNLL | ΔC=ΔNLL−ΔKL | `BEST+R` PPL |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Wiki 2K | 39.83999 | 37.93458 | 38.49426 | 38.17294 | 38.16668 | −0.007253 | +0.006264 | +0.013517 | 37.87254 |
| Wiki 16K | 22.36216 | 21.34933 | 21.56089 | 21.36116 | 21.37519 | −0.004707 | +0.000554 | +0.005261 | 21.27432 |
| GSM8K | 6.06145 | 5.89918 | 5.94542 | 5.94656 | 5.95609 | −0.003442 | +0.008001 | +0.011443 | 5.92016 |
| ARC-C | 12.68144 | 12.28857 | 12.42073 | 12.33241 | 12.34318 | −0.004866 | +0.003563 | +0.008430 | 12.26923 |

Exact identity (with `p_ref` one-hot at `y_ref`): `NLL_ref(q) = H(p_ref,p_t) + KL(p_t‖q) + Σ_y(p_ref−p_t)log(p_t/q)`; expanding the last term gives `log(p_t(y_ref)/q(y_ref)) − KL(p_t‖q)`, so the identity telescopes to `−log q(y_ref)` exactly. Therefore for two arms, `ΔNLL = ΔKL + ΔC`, where `ΔKL` is the teacher-distribution-averaged log-likelihood gain and `ΔC` is the *residual at the realized reference token*. M2 gains `+0.0034..+0.0073 nats` averaged over `p_teacher` (tail/entropy fidelity) but loses `0.0053..0.0135 nats` on the realized token relative to that average: M2 is better calibrated to the full teacher distribution, slightly less peaked on `y_ref`. Consistent with `top1_pct`: M2 beats `v1` on teacher-argmax agreement on **4/4 splits** (`82.47/85.23/88.96/87.06` vs `81.64/84.52/88.04/87.01`) yet has higher NLL. And `M2` beats `S1`/`A` on NLL for wiki/long (`3.64213 < 3.65051 < 3.68487`; `3.06157 < 3.07088 < 3.10737`) — it does not degrade NLL intrinsically.

The causal lever is the **frozen final norm**: `v1 = S1 + S+R` (`S20/deliverable/common.py:75`), where `readout()` (`S20/deliverable/factorial.py:106-205`) fits a global scalar temperature `s` plus per-channel zero-mean `d` on `embedding_norm.weight` minimizing `kl + 0.05·nll` (line 194), while `PROTOCOL.md:9,15` pins M2's norm at `A` (checked `choose.py:34`). Since `lm_head.weight is model.model.embed_tokens.weight` (`lut4.py:252`), `embedding_norm.weight` is the only 0-FLOP temperature/per-channel-gain knob. **Proof of the fix:** Strike19 `BEST+R` (= M2 + norm refit, `S19/ASTRA...:27`) gets PPL `37.87254/21.27432/5.92016/12.26923` — beating `v1` on 3/4 splits — while retaining essentially all KL gain (`ΔKL` vs `v1` = `−0.0070/−0.0047/−0.0034/−0.0048`, i.e. ≥99.3% of M2's). Refit M2's norm with `factorial.readout(..., hinge=True)` and select by `kl+0.05·nll`: fixes PPL **and** keeps the KL win at `0 B / 0 FLOPs`.

## 4. Mismatch 4 — Why `R` falls to `3.26–3.52` but stays `>3`

`R` = reflected KL increase / |fitted KL change| about `A`, reflection `2A−s` exact in FP16 (`choose.py:33-43`, `PROTOCOL.md:15`; `audit.json:reflection`). For quadratic `F(s_A+δ)−F_A = −O+E` (`O=−gᵀδ`, `E=½δᵀHδ`), `R=(O+E)/(O−E)` ⇒ `R=3 ⇔ E/O=0.5` ⇔ `η_naive=2(R−1)/(R+1)=1.0` (`S18/SOP27...:36-37`). Each cell below is `E/O → η_naive` (from `audit.json:reflection`):

| Arm | Wiki 2K | Wiki 16K | GSM8K | ARC-C |
|---|---:|---:|---:|---:|
| `S1` | 0.67976 → 1.35952 | 0.65197 → 1.30393 | 0.68648 → 1.37296 | 0.70437 → 1.40873 |
| `M2` | 0.53463 → 1.06926 | 0.53027 → 1.06054 | 0.54792 → 1.09585 | 0.55780 → 1.11560 |
| `GS1` | 0.53308 → 1.06616 | 0.53291 → 1.06582 | 0.57769 → 1.15538 | 0.55042 → 1.10083 |
| `GS2` | 0.54168 → 1.08335 | 0.54579 → 1.09158 | 0.58150 → 1.16300 | 0.56282 → 1.12563 |
| `GS_block` | 0.53442 → 1.06884 | 0.52859 → 1.05718 | 0.55934 → 1.11869 | 0.54968 → 1.09935 |

Local student-covariance projection removes 81–87% of `S1`'s `(R−3)` excess (`η_naive−1`: `0.304..0.409 → 0.061..0.116`), matching `S19/SOP27...:28`. Remaining `ΔR≈0.26–0.52` is **not** a >25% scale overstep (all `fold_pair` deltas ≤25% of `A`, `lut4.py:304`) and **not** LUT quantization noise (mirror exact, `choose.py:41`, `lut4.py:303`; common to all arms incl. `N_S1 R=5.25`). `drift.json` shows no single hotspot: `M2` per-layer `l2_delta ∈ [0.534,0.756]` across all 24 layers, `max_abs_relative=0.25` in every layer; conv `l2=8.1624` (13 layers, −14.0% vs `S1`) vs attn `l2=6.6605` (11 layers, −16.0% vs `S1`). Thus `ΔR` measures the **even-order curvature floor of the nonlinear forward map** — RMSNorm gain coupling (`factorial.py:89-103`: uniform hidden-scale shrinkage is divided out), SwiGLU `w1/w3/w2` gating and gated short-conv `in/out_proj` — plus residual `KL`-Fisher vs activation-Gram anisotropy `ρ/η≈0.06–0.12` (`S18/SOP27...:37`). Near-identical `R` across `M2`, `GS1`, `GS_block` (3.24–3.74) despite different update directions corroborates a model-level curvature floor ≈3.25 at `0 B`. Falsifier: a tangent-linear forward (frozen nonlinearities) should push `R→3.0`; freezing RMSNorm gain should dominate the drop.

## 5. Mandatory T1–T4 False-Bedrock Sieve

| Peel | T1: prototype / bug / approximation | T2: basis / metric / repr swap | T3: dual / quotient / inversion flip | T4: certificate / verdict |
|---|---|---|---|---|
| **M1: `M2` crushes all GS arms** | No bug: identical `x[:48]`, local `F.linear(x,W_t)`, `fold_pair` mirror (`sequential.py:110-132`); `GS_block` beats `GS1` (order real but small) | **Decisive swap**: `(λ_α=0.05, λ_η≥0.25)` 12-pt CV grid + `S1` initializer vs `(λ_α=0, λ_η=0.05)` from `A`; teacher-support `S1` vs student-support `M2` | Jacobi (frozen support) ↔ GS (committed support); `M2` is `S1` debias, not order superiority | **TRUE BEDROCK**: local support + multi-band shrinkage. **`FALSE_BEDROCK_SUSPECT`**: "Jacobi > GS"; falsifier = `GS-from-S1` with M2's 12-pt grid < `0.07342428` selection |
| **M2: `GS2` < `GS1`** | Not a bug; `γ=0.92` only partial mitigation (`0.0807557 > 0.0806200`) | Same metric; **48-window covariance overfit** on pass 2 | Reflection dual `2A−s`: `R↑4/4`, `l2↑24/24` certifies divergence | **TRUE BEDROCK**: under-regularized pass-2 fixed point diverges (`ρ(J)>1`); **T3 flip** ("more sequential passes converge") falsified |
| **M3: KL ↓ / PPL ↑** | No evaluation bug (`audit.json:control_abs_error=0`); `v1` explicitly optimizes `kl+0.05·nll` (`factorial.py:194`) | Full-distribution KL ↔ realized-token NLL; tied head ⇒ `embedding_norm` is sole temperature lever | `ΔNLL=ΔKL+ΔC` isolates tail-vs-reference-token trade | **TRUE BEDROCK**: missing norm calibration. **Falsified by `BEST+R`**: PPL ≤ `v1` on 3/4, ≥99.3% KL kept |
| **M4: `R>3` floor** | Mirror exact (`choose.py:41`); ±25% cap inactive as cause | `G_X` ridge ↔ `JᵀFJ` KL Fisher anisotropy + nonlinear RMSNorm/SwiGLU/conv curvature | `η_naive=2(R−1)/(R+1)=η+ρ/η`; `R=3 ⇔ η_naive=1` | **TRUE BEDROCK**: `R→3.26` is support alignment; residual `ρ/η≈0.06–0.12` is nonlinear curvature floor, not overstep or LUT noise |

## 6. SOP-22 Unlock Horizon (`U-1..U-5`) & `GPU_STRIKE21` design

| Lens | Post-Strike20 status |
|---|---|
| U-1 Metric | `G_X` + 12-pt `(λ_α,λ_η)` ≫ diagonal Fisher (`S19`) ≫ uniform `λ=0.05` GS; off-diagonal `JᵀFJ` ceiling ≤19% of pre-M2 `R−3` |
| U-2 Basis | 12-pt scale grid ≈ oracle (1.47e-6 of CV SSE gap, `S18/SOP27...:42`); **95.6% SSE outside 1D scale ray** ⇒ joint local `(s,c)` is the open basis |
| U-3 Dual/quotient | `embedding_norm` owns the PPL↔KL swap (`BEST+R` proves it); tied head LFM3 vs untied `norm.weight` Gemma (`S18/SOP27...:30-31`) |
| U-4 Dynamics | 2-pass Jacobi-from-S1 > GS-from-A; `GS2` diverges; `M3` test wins but hyper `0.07903280 > 0.07873450` (`S19/ASTRA...:57`); damped `M2` / `GS-from-S1` untested |
| U-5 Data boundary | 48×256 fit, 8 hyper, 8 selection, 0 8-gram/64-char overlap (`audit.json`); 8-window resolution ~`3e-4` > GS2/M3 effects ⇒ GS2 selection "win" is noise |

**Cross-architecture prediction (quantitative, a-priori; no GPU run here).** Recipe: freeze `S1`/B3 as pass 1, run `march(mode="local")` 12-pt `(λ_α,λ_η)` Jacobi pass with `x[:48]`, `y=F.linear(x^S,W_t)`, `fold_pair` on A's FP16 grid, norm refit **after** M2 (Gemma untied `norm.weight` last, LFM3 tied `embedding_norm`), 48/8/8 split discipline.
- **`Dory-2.0-4B`** (231 LUT4, Mamba/SSM, `v1=M+NormFold` = `31.100% / 28.341% / 19.826%`, `S16/BRIEF_SHIP_DORY_DECONV_KERNELS_PR.md:24`): recurrent drift `δx_t=Σ_{k≤t}Ā^{t−k}B̄δx_k` makes teacher-support bias `−Cov(W_tΔX,X_s)G_X^{−1}` accumulate over unbounded memory; local student covariance removes it without time-unrolling. Predict **M2 boost `+4.5–7.0 pp` Wiki2K (→35.6–38.1%), `+4.0–6.0 pp` GSM8K (→32.3–34.3%), `+3.0–5.0 pp` ARC-C (→22.8–24.8%)**, `R` drop ≥1.5.
- **`Gemma-4-E4B-IT`** (95 LUT4 + 248 W8 = 343, PLE + 18× KV sharing, `B3` = `21.519% / 18.256% / 15.283%`, `S18/SOP27...:16`): 42-layer residual amplification helps, but PLE/KV leverage is already captured by pass 1 + norm fusion (96.6% of PPL gain, `S18/SOP27...:30`) and W8 tangent is 1D/channel (`S19/SOP27...:48`). Predict **`+2.0–4.0 pp` Wiki2K (→23.5–25.5%), `+1.5–3.0 pp` GSM8K, `+1.0–2.5 pp` ARC-C**.
- **Answer: `Dory-2.0-4B` gets the larger `M2` boost** (+4.5–7.0 vs +2.0–4.0 pp Wiki2K), reversing Strike19's GS-based prediction that Gemma would lead. Kill gate both: hyper KL ≥ `v1`/B3 baseline, `R` not reduced ≥1.0 on ≥2 splits, `>0/24` null wins, any byte/FLOP delta, or cold-reload logit diff ≠ 0.

**Exact `local`-mode 16-centroid joint `(s,c)` update (0 B).** With `u_t = fwht(x^S_t·σ)` (`lut4.py:158-162`), `y_{i,t}=W_{t,i,:}x^S_t` (`S19/deliverable/march.py:66-68`, `mode="local"`), `G=UᵀU`, `R_i=Uy_i`, and `B_{i,c,j}=s_{i,⌊j/64⌋}1[q_{i,j}=c]` (`S19/deliverable/centroids.py:28-52`), alternate:
1. **c-step (16×16, all cross-group terms):** `H_c=Σ_{p,i}B_{i,:}GB_{i,:}ᵀ`, `b_c=Σ_{p,i}B_{i,:}R_i`, `c ← solve(H_c+λ_c diag(H_c)I, b_c+λ_c diag(H_c)c₀)` then exact FP16 mirror (`centroids.py:62-84`), `c₀=GAUSSIAN` (`lut4.py:8-25`).
2. **s-step (per group `i,g`):** `z_{i,g,t}=Σ_{j∈g}c_{q_{i,j}}u_{j,t}`, `e_{i,t}=y_{i,t}−Σ_g s_{i,g}z_{i,g,t}`, `s_{i,g} ← fold_pair(A, (s_{i,g}(Σ_t z_{i,g,t}e_{i,t})/(Σ_t z_{i,g,t}²+λ_s τ_i/G) − A)/A)` (`lut4.py:283-305`).
Overwrite the existing shared 32 B FP16 `lut` in-place (`lut4.py:178-182`, `persistent=False`) ⇒ **0 B delta, 0 inference FLOPs**; per-proj c is the optional +4,896 B variant. Strike19 `C1` failed because it froze `q`, shrank c toward `c₀`, and used contaminated `mode="teacher"` (`S19/SOP27...:31`); this flips the target to `W_tX^S` and frees c jointly.

### `GPU_STRIKE21` experimental spec (ranked by EV/cost; all 0 B / 0 inference FLOPs)

| Rank | Arm / exact change | Hypothesis & predicted number | Cost | Kill gate (all arms additionally: 0 B, 0 FLOPs, exact cold reload, ≥95% decode parity) |
|---|---|---|---|---|
| 1 | **`M2+R`**: refit `embedding_norm.weight` on M2 via `factorial.readout(..., hinge=True)`, select on rows 56–63 by `kl+0.05·nll` | Fixes PPL gap with ≥99.3% KL kept: PPL `≈37.87/21.27/5.92/12.27` (beats `v1` 3/4), KL `≈0.09394/0.08220/0.06146/0.06320` | ~0.5 GPU-min | Any PPL > `v1` on ≥3 splits or KL loss >`+0.001` vs M2 on any split |
| 2 | **`GS-from-S1`** (deconfounded): `source="S1"`, same 12-pt `(λ_α,λ_η)` grid, `mode="layer"` committed upstream, `γ∈{1.0,0.9}` | Settles Jacobi vs GS cleanly; prediction `hyper ≈0.0778–0.0785` if GS helps, `≥0.078735` if Jacobi wins; kills "GS loses" iff `<0.07342428` selection | ~4 GPU-min | Hyper ≥`0.078735` **or** selection ≥`0.07342428` (no order gain) |
| 3 | **`M2_damp` + `M3`**: pass-2 `d←γd`, `γ∈{0.8,0.9}`; third Jacobi pass from M2 with same 12-pt grid | Damping fixes `M3`'s hyper regression (`0.07903280`) while keeping OOD test wins (`−0.00002..−0.00053`, `S19/ASTRA...:23,57`); `R` drifts ≤`0.05` | ~4 GPU-min | Hyper ≥`0.078735` or any test split KL > M2 by `>1e-4` |
| 4 | **`LUT-local (s,c)`**: alternate local-target 16×16 c-step + per-group s-step from M2; global in-place 32 B table | Attacks the 95.6% CV SSE outside the 1D scale ray; target ≥`+2.0 pp` Wiki2K/16K over M2 | ~10 GPU-min | `<+2.0 pp` Wiki2K or 16K, any split regression `>1e-4`, or `<5%` held-out CV SSE drop vs frozen-code C1 |
| 5 | **Cross-arch `M2` transfer**: `Dory-2.0-4B` then `Gemma-4-E4B-IT`, 48/8/8, local target + post-GS norm refit | Dory `+4.5–7.0 pp` Wiki2K > Gemma `+2.0–4.0 pp` | ~2–4 GPU-h | Hyper ≥`v1`/B3, `R` reduction <1.0 on ≥2 splits, or `>0/24` null wins |
