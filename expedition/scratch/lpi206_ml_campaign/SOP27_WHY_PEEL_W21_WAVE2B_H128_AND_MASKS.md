# SOP-25 x SOP-27 | Wave 2B H128, protection controls and absorbing masks

2026-12-21 | LPI-236 / LPI-239 | Recursive Why-Peel and Four-Test False-Bedrock Sieve

## 0. Disposition and evidence

|Surprise|Deepest certified result|Remaining boundary|
|---|---|---|
|A. H128 sign changes|CERTIFIED_BEDROCK: grouped quantization changes the error covariance. Its contraction with the activation Gram determines the local squared distortion sign exactly.|OPEN_BOUNDARY: checkpoint-specific full error/Gram/Fisher contractions and causal attribution of the held-out KL sign.|
|B. RandProt margin collapses|CERTIFIED_BEDROCK: the two random protocols differ, and protection of the largest sensitivity in BD3 reduces the additive protection contrast. Top-k mass gives the exact additive margin.|OPEN_BOUNDARY: causal decomposition of measured end-to-end KL into selection, GPTQ, test mixture and layer interactions.|
|C. PACT leaves masks and fails facts|CERTIFIED_BEDROCK: first-EOS stopping leaves holes *inside* the required prefix. Forced non-mask completion fixes the hole count. Absorbing support makes erroneous committed tokens immutable.|OPEN_BOUNDARY: factual accuracy under a repaired decoder and a trained continuous-core replacement.|

The question's premises require two corrections. The 7,256x L2 spike is in Wave 2B, with a similar 6,942x L2 spike in Wave 1B-2 **MDLM**. Wave 2A **open-dcoder** L2 is only 15.9221x. Also, H128 loses at the 50% pooled mean in Wave 2B (1.08928793x). The reversal across all three rates fails to replicate, while the 50% cell alone retains it.

Evidence aliases used throughout:

- **2B** = [REPORT_W21_WAVE2B_QWEN3_BD3LM.md](REPORT_W21_WAVE2B_QWEN3_BD3LM.md), pinned BD3 commit 60f77bba67ba94231c16f5fb29bc66c500b038f1, [raw evidence and measurement scripts](wave2b_bd3lm/).
- **2A** = [REPORT_W21_HF_WAVE2A_OPEN_DCODER.md](REPORT_W21_HF_WAVE2A_OPEN_DCODER.md), pinned open-dcoder commit d0d86d5b99960c05258bb1f8265dd91564dbac67. Raw data and scripts reside at [[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5b-exp]([REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5b-exp).
- **1B-2** = [REPORT_W21_HF_WAVE1B2_BRAID_QWEN3.md](REPORT_W21_HF_WAVE1B2_BRAID_QWEN3.md), pinned MDLM c8d24a3f4adaeef46881b450e1bf7d1005203bd7, especially lines 5-28 and 30-53.
- **Prior peel** = [SOP27_WHY_PEEL_W21_HOLOSPHERE_DLLM_CONVERGENCE.md](SOP27_WHY_PEEL_W21_HOLOSPHERE_DLLM_CONVERGENCE.md), A.1-A.4, B.1-B.3, Future-Back and P1-P3.
- **Architecture** = [REPORT_W21_LPI239_PRIMITIVES_DOSSIER.md](REPORT_W21_LPI239_PRIMITIVES_DOSSIER.md), especially subsystem A (codec), B (pressure), C (scan), D (training), F (modalities), and [PROMPT_W21_LPI239_STAGE2_PINGPONG_R1_ASTRA.md](PROMPT_W21_LPI239_STAGE2_PINGPONG_R1_ASTRA.md).

SOP-25 inversion strips model-specific labels to error tensors, selection masses and state-transition support. Every numbered peel layer below runs all four false-bedrock tests. Mathematical certificates state their domains. Failed causal identification terminates at an explicit OPEN_BOUNDARY. Historical kill gates are frozen: 2B remains 2/3, WITHHELD, and 2A remains HOLD. No model inference, weight reads, PyTorch imports or downloads took place during this peel.

## 1. Surprise A | H128 reversal and its non-replication

### A1. Why does the same rotation change the outcome across checkpoints?

**T1 | Prototype, capacity, bug, seed.** The two PC and H128 arms have identical file size within each wave (414,046,648 B in 2A, 477,197,280 B in 2B). In both waves W4 uses contiguous G32, W8 protected layers and tied table use G128, diagonal-weighted signed W4 scale fitting and ridge 0.15. The initial 2B uniform-diagonal scan was replaced before held-out inference by the recovered 1B-2 activation-weighted scan. Use corrected layers.json and protocol_corrected.md:3,7.

The precise operator is the normalized Sylvester matrix \(H_B=S_B/\sqrt B\), block-diagonal across input columns, with \(S_B S_B^\top=BI\). 2A kernel.cpp:134-149 applies seven butterfly stages and scale 0.08838834764831844f; pack.py:7-11 invokes it. 2A prepare.py:93-112 rotates both W4 weight rows and calibration inputs, then builds mean Gram. 2B common.py:55-61 applies the same butterflies and normalization; quantize.py:48-66 rotates W4 rows and conjugates the sum Gram on both axes. 2B runtime.py:58-63 expands H128 W4 back into the input basis. Both protect all seven matrices of selected blocks and rotate all seven of each remaining block (91 in 2A, 126 in 2B). The verifier S1 checks exact butterfly signs, integer conjugation and orthogonality.

|Geometry|2A|2B|
|---|---:|---:|
|Layers|24|28|
|Hidden / intermediate|896 / 4864|1024 / 3072|
|Q heads / KV heads|14 / 2|16 / 8|
|Head dimension|64|128|
|o_proj input|896|2048|
|B / g|128 / 32|128 / 32|
|H128 blocks per hidden axis|7|8|
|H128 blocks per intermediate axis|38|24|
|o_proj head coverage per H128 block|2 heads|1 head|
|Protected blocks|11|10|

Sources are 2A:3,23-25, 2A core.py:39-48, 2B:105 and pinned config.json. All rotated input dimensions divide 128 and 32, so tail padding cannot explain the reversal. Head alignment, q/k RMS normalization in 2B, staircase attention, differing residual maps, dimensions, calibration and held-out probes are plausible upstream selectors of the Gram and downstream sensitivities. None was independently varied. In particular q_norm/k_norm act on projected heads and do not make the preprojection q/k/v Gram isotropic.

**T2 | Basis, metric, representation.** Raw KL JSONs in 2B and quality.json in 2A give the following ratios. 2B raw rows store suite, probe index, rate, positions and per-site KL only (runtime.py:67-92). 2A stores four probe KL means per rate (prepare.py:60,111-113).

|Mask rate|2A H/PC mean|2A H/PC probe median|2B H/PC pooled mean|2B H/PC site median|2B H/PC probe median|
|---:|---:|---:|---:|---:|---:|
|20%|2.3123|1.8413|0.862975941|0.7123|0.3609|
|50%|2.9013|2.9168|1.08928793|0.6592|0.7914|
|80%|1.8744|2.1168|0.825459825|0.6586|0.7299|

2B PC KL is 0.00885530429 / 0.0145854746 / 0.0243266066 nats, H128 is 0.00764191455 / 0.0158877814 / 0.0200806364. H128 wins 43/66 paired probe-rate cells, while in 2A PC wins 11/12. At 50% H128 loses even for both 2B short/long means (0.0251013394 vs 0.0182953294 and 0.0143637342 vs 0.0139718145), yet wins both median aggregations. Panel denominators are 125/310/495 sites in 2B versus 4 equally weighted probe means in 2A. The effect is distribution and aggregation dependent. Prior peel P1's five-seed criterion cannot be applied to these single-checkpoint panels. Both show evidence against an unconditional Hadamard advantage.

The held-out KL files omit logits, so centered logit L2, top-1 of H128 versus PC, and actual per-group entry dynamic ranges cannot be reconstructed. The 64/64 top-1 and 3.22217946e-11 KL in timing_PCWSC-VB_packed.json compare expanded with packed **the same PC arm**. They establish kernel parity on that probe. They provide no H128 sign test. The following section gives exact metric relations so missing measurements have a precise meaning.

**T3 | Dual, quotient, inversion.** Dense forward maps satisfy \(Wx=(WH^\top)(Hx)\), hence rotation is an exact gauge before quantization. Let \(G=\mathbb E[xx^\top]\), \(\mu=\operatorname{tr}G/d>0\), \(M=G+0.15\mu I\). The ridged Gram in the rotated coordinates is \(HMH^\top\). Eigenvalues, trace, Frobenius norm and spectral condition number are unchanged. For PSD G, \(\kappa(M)=(\lambda_{\max}+0.15\mu)/(\lambda_{\min}+0.15\mu)\le 1+d/0.15\). As an algorithmic dual, inverse Cholesky \(U^\top U=M^{-1}\) is triangular in the selected column order. Generally \(U_H\ne H U H^\top\); the order-dependent GPTQ propagation changes even though the spectrum stays fixed. S6.2-S6.4 checks numerical trace, squared trace and non-equivariance.

2A pack.py:27-50 divides the ridged Gram by 1.15; 2B common.py:62-87 omits the division. For uniform \(c>0\), \(U(cM)=U(M)/\sqrt c\); the per-column correction ratio \(U_{ij}/U_{ii}\) is unchanged and weighted least-squares scale \((\sum v_jw_jq_j)/(\sum v_jq_j^2)\) is homogeneous of degree zero in v. The 1% group mean diagonal addition in both quant.py:2-19 is also homogeneous. Thus sum versus mean Gram and the 1.15 division cancel in exact arithmetic when denominator floors are inactive, with fixed tie conventions. Floating-point rounding, clamps at \(10^{-20}\), half scale boundaries and finite precision can disrupt exact implementation parity. S2 on a small fixed replica returns equal codes and scales; this is a bounded numerical check.

**T4 | CERTIFIED_BEDROCK A1.** Orthogonal conjugation preserves spectra and dense maps. It need not preserve the coordinate-wise signed codebook plus shared scales and the inverse-Cholesky ordering. There is no divisibility or different-Hadamard-operator bug in the examined paths. **FALSE_BEDROCK_SUSPECT** for any claim that changed head size, q/k normalization, ridge rescaling or global condition number alone determines the sign.

### A2. Why can crossing four groups hurt even if the rotation flattens group ranges?

**T1.** Both implementations fit scales at each group boundary, then propagate quantization errors inside the group and into later columns (2A pack.py:33-51; 2B common.py:67-87). For a fixed integer candidate \(q_g\), scale fit is weighted least squares with finite trial factors \(1,.92,.83\), FP16 rounding and signed clipping. Even a smaller initial max may lose after sequential error propagation. Quantizer error moments after the last column are the needed observables. H128 uses four G32 groups in both waves. Protected blocks are never in this W4 rotation path.

**T2.** For a nonzero group vector \(w_g\), define \(\rho_g=\max|w_g|/\sqrt{\|w_g\|^2/g}\in[1,\sqrt g]\). For ideal symmetric RTN with scale \(s_g=\max|w_g|/7\), no clipping or scale rounding,
\[
 \|e_g\|^2\le gs_g^2/4=\rho_g^2\|w_g\|^2/196.
\]
The signed asymmetric-range version uses \(s_g=\max(\max w_g/7,-\min w_g/8)\le\max|w_g|/7\) and the same bound in real arithmetic without clipping. This is an upper bound, not equality. GPTQ's residual scale fitting, half rounding and clipping can invalidate the simple half-step bound. Measure the final residual. The group ratio uses within-group RMS; Paper 2's thousands-fold activation ratio uses median **across channels**, so those numbers are on distinct scales.

Even unprotected-layer activation tomography changes the comparison. From 2A profile.json, maximum unprotected down-input RMS spike is 25.16817856x (L3), since L0 and L23 are protected. In corrected 2B layers.json, maximum unprotected spike is 132.84893799x (L7), since both L2 and L27 are protected. Neither reports W4 weight kurtosis, groupwise range ratios, full Gram diagonal variance or cross-group coherence for the actual quantized matrices. Activation RMS spikes cannot stand in for weight kurtosis.

**T3.** Write local distortion for the complete reconstructed linear map, including GPTQ error propagation. Let \(W\in\mathbb R^{m\times d}\), \(Q_g\) be the actual quantizer at fixed calibration, and \(H\) act on column vectors. Define
\[
 E_0=Q_g(W;M)-W,\quad
 E_H=Q_g(WH^\top;HMH^\top)-WH^\top,\quad
 C_0=E_0^\top E_0/m,\quad C_H=E_H^\top E_H/m.
\]
The per-output expected squared functional error is \(D_0=\operatorname{tr}(GC_0)\), \(D_H=\operatorname{tr}(GH^\top C_HH)\). These are second moments, including bias and correlations. Replace G by M for the regularized GPTQ objective, \(D^M=D+0.15\mu\operatorname{tr}C\). These two metrics can have different signs.

Let \(P_g\) be the orthogonal projection on matrix entries in the same contiguous quantization group, \(P_g^\perp=I-P_g\), and \(\Delta=H^\top C_HH-C_0\). The one controlling inequality is

\[
 \boxed{D_H<D_0\quad\Longleftrightarrow\quad
 \underbrace{\langle P_gG,P_g\Delta\rangle_F}_{A_g}
 +\underbrace{\langle P_g^\perp G,P_g^\perp\Delta\rangle_F}_{L_g}<0.}
 \tag{A}
\]

Equality gives a tie, and positive sum gives amplification. Proof follows by expanding \(\mathbb E\|Ex\|^2/m\) and orthogonality of the block projection under the Frobenius product. Equivalently the within-group gain must exceed cross-group harm, \(-A_g>L_g\). In full generality \(A_g,L_g\) may have either sign. A sufficient strict decrease condition independent of the cross-group alignment is
\[
 A_g+\|P_g^\perp G\|_F\|P_g^\perp\Delta\|_F<0.
\]
A sufficient strict increase condition is \(A_g-\|P_g^\perp G\|_F\|P_g^\perp\Delta\|_F>0\).

The diagonal ridge alters \(A_g\) by \(0.15\mu\operatorname{tr}\Delta\) and leaves the cross-group contraction unchanged for fixed residuals. It also changes residuals through GPTQ. Signal variance, scale spread, diagonal Gram variance, coherence and Hessian condition number become distinguishable quantities in (A). For example the loss under isotropic G is proportional to total Euclidean weight-error energy; equal eigenvalues still do not imply that energy is equal across bases.

**T4 | CERTIFIED_BEDROCK A2.** Equation (A) holds for the actual GPTQ/PC-WSC residual or any deterministic quantizer, with no independence approximation. The simplified expression with only rotated cross-group leakage assumes \(P_g^\perp C_0=0\), which GPTQ and deterministic group RTN do not enforce. The first resume run failed S6.5 because it assumed this condition in its synthetic covariance and compared aggregate-output MSE with per-output covariance. Both errors are corrected.

[S6 in peel_verify.py](wave2b_bd3lm/peel_verify.py) confirms the full identity on two synthetic, fixed-seed RTN examples with B128/G32. These are stress witnesses and cannot model the checkpoint attribution.

|Synthetic regime|Identity D|Rotated D|H/id|Within \(A_g\)|Cross \(L_g\)|Group scale CV id -> H|
|---|---:|---:|---:|---:|---:|---:|
|A, coherent input, moderate weight outliers|5.500265|4.608164|0.8378|-3.469016|2.576915|0.624 -> 0.189|
|B, low input coherence, large weight outliers|440.487034|5215.251857|11.8397|4787.666682|-12.901859|2.053 -> 0.566|

Full identity relative residuals 4.48e-15 and 5.71e-16. In the verifier's separate random Gram, diagonal variance falls 65.8831 -> 56.1863 (0.8528x), while the spectrum remains fixed. Both synthetic scale spreads fall, yet the signs are opposite. In fact the synthetic signs are opposite to the initial speculative regime labels. Thus neither scale equalization nor nominal coherence regime suffices to predict the sign.

Exact rational counterexample at B128/G32 (S6.7-S6.8). Set G=I, one weight row w with \(w_0=7,w_1=1,w_{32}=7,w_{33}=2\) and all other entries zero. Use real signed RTN with a shared max-range scale per G32. Each group before rotation is exactly representable. The verifier applies integer S128 and divides squared error by 128 to account for the normalized operator, using the positive homogeneity of ideal RTN. It obtains \(D_0=0\), \(D_H=16/49\). Starting instead from integer \(S_{128}w\), \(D_0=2048/49\), \(D_H=0\). This exact example excludes scale rounding and GPTQ propagation and certifies both signs for a grouped quantizer under identical isotropic geometry. It disqualifies a universal assertion for rotation alone. For GPTQ the exact controlling condition remains (A), evaluated using its actual residuals.

**FALSE_BEDROCK_SUSPECT.** "L2 has extreme kurtosis, hence rotation must help" fails twice, because L2 is protected and because the synthetic outlier regime can amplify mean squared error. "B>g implies harm" also fails by exact counterexample. B=g aligns the group algebra, but universal improvement still requires checking residual error.

### A3. Why does local functional distortion fail to settle the held-out KL sign?

**T1.** Local Grams were computed only during quantization. 2B quantize.py:5-26,78-86 captures q, o, gate, down inputs on two calibration chats, then two extra texts; k/v reuse q input Gram and up reuses gate input Gram. 2A prepare.py:62-69,103-105 uses a different set of two code calibrations (129 sites). 2B cleanup_status.log records temporary files removed, and the retained KL data contain neither activation Grams nor logits nor Q4 residuals. 2A/2B evaluation mixes different probe lengths, masking laws, prediction positions and context attention. None of these comparisons is a factorial architectural ablation.

**T2.** The exact bridge to logit KL for one site uses \(z\) full precision, \(\delta=z_Q-z\), \(p_s=\operatorname{softmax}(z+s\delta)\), and \(F_s=\operatorname{diag}p_s-p_sp_s^\top\).
\[
 \operatorname{KL}(p_0\Vert p_1)
 =\log\sum_i e^{z_i+\delta_i}-\log\sum_i e^{z_i}-p_0^\top\delta
 =\int_0^1(1-s)\delta^\top F_s\delta\,ds.
\]
This follows by integrated Taylor's theorem for log-sum-exp. Constants in logits are quotient directions. With \(\delta_c=\delta-\mathbf1\overline\delta\), \(0\le KL\le\|\delta_c\|^2/4\), since \(F_s\) is PSD and \(\lambda_{\max}(F_s)\le1/2\) (Gershgorin row radius \(p_i(1-p_i)\)). A sufficient top-1 agreement test for strict FP margin \(m_z=z_i-\max_{j\ne i}z_j\) is \(\|\delta_c\|_\infty<m_z/2\). Neither bound supplies an ordering of KL from raw L2 alone.

**T3.** Near dense FP, linearize end-to-end \(\delta=\sum_\ell J_\ell e_\ell+O(\|e\|^2)\), where e are parameter errors vectorized and J are the downstream logit Jacobians. The leading KL is \(\frac12\sum_{\ell,k}e_\ell^\top J_\ell^\top F_0 J_k e_k\), a block Fisher metric with cross-layer terms. The empirical activation Gram is a local surrogate. Replacing local G by the joint Fisher changes orientation, weights and cross terms; the exact logit integral is the finite-error extension. q/k normalization and staircase attention can change both G and J. Their individual causal magnitudes are unknown.

**T4 | OPEN_BOUNDARY A3.** (A) is the exact sign certificate for declared linear distortion, and the log-sum-exp expression is the exact KL sign test when logits exist. No retained data justify computing the numerical left-hand side of (A) for either trained checkpoint or the Fisher cross terms. A future preregistered null, on the same evaluation set and masks, would capture per-matrix G, \(C_0,C_H\), group range quantiles, \(P_g^\perp G\) norm and \(A_g,L_g\), then compare G-weighted loss, centered logit L2, KL, and top-1 for B32/G32, B128/G32 and identity; isolate o_proj head alignment and q/k normalization via one-at-a-time ablations. Promotion requires observed contractions, multi-seed paired results and separation of GPTQ from RTN. No expensive ablation was run in this peel.

## 2. Surprise B | Why 104.7841x collapses to 2.03874503x

### B1. Why did the random control become competitive?

**T1 | Seed/protocol split.** The seed draws reproduce exactly from the stored scripts (S3). The sampling frames differ.

|Wave|VB top-k|RandProt|Overlap|
|---|---|---|---|
|2A (k=11/24)|23,19,0,20,22,21,18,16,15,13,4|12,7,9,14,2,8,11,10,6,3,5|empty by construction|
|2B (k=10/28)|27,12,0,11,20,19,26,2,8,17|9,22,16,3,14,27,18,25,23,13|{27}|
|1B-2 MDLM (k=6/28)|27,2,26,17,20,12|15,11,6,10,21,4|empty in reported draw|

2A prepare.py:86-87 uses random.Random(236).sample([i for i in range(24) if i not in vb],K), a complementary control guaranteed to omit every top-k layer. 2B quantize.py:43-46 uses random.Random(2102).sample(range(28),10), an unrestricted uniform control that includes L27, excludes L2. Source 1B-2:19 gives its selections. Under the unrestricted 2B design the probability of including L27 is 10/28; the probability of precisely one overlap with the ten VB layers is \(\binom{10}{1}\binom{18}{9}/\binom{28}{10}=0.03704914\). That rare overlap count includes the most sensitive layer. It is neither impossible nor comparable to the deliberately complementary null of 2A.

The 2B layer 27 KL is 0.0096365130 nats versus median 0.00106528, 9.046x median and 24.706% of total single-layer KL. L27 is W8 in both arms. L2 is W8 only in PC. A major intervention is common to both arms, and the comparison simultaneously changes GPTQ versus RTN on W4 (2B quantize.py:50-66). In 2A Base/Rand is symmetric \([-7,7]\); in 2B Rand uses signed asymmetric \([-8,7]\) common.py:50-54. Thus Rand/PC is a composite contrast, even with exact file byte matching.

**T2 | Metric swap.** For 2B, Rand/PC ratios from all held-out sites versus site medians are

|Rate|Pooled mean|Site median|
|---:|---:|---:|
|20%|2.0485|1.2744|
|50%|2.0387|1.2972|
|80%|1.7929|1.7522|

2A's 50% means are 0.122668153 vs 0.001170676. The partition probe contributes 95.43% of Rand KL at that rate. Excluding it changes 104.7841x to 14.851x (2A:34, quality.json). 2B short 50% ratio is 0.0291742499/0.0182953294 = 1.595x, long 0.0298289955/0.0139718145 = 2.135x. Rand/PC generation quality can reverse even with the KL margin (2B Rand PACT 5/10 vs PC 4/10; both facts 0/5). Top-1 and logit L2 for this control were also not stored. File-size matching isolates byte cost, while sensitivity, calibration and decoding are separate axes.

**T3 | Inversion to selection mass.** Interpret the random arm as the actual finite set R of protected indices rather than a label. In 2B the shared L27 contribution cancels from both protected masses' difference. If L27 were excluded from the null, the expected distinct removed sensitivity would change. Uniform random selection of k from all N has inclusion probability k/N for each layer; sampling only from the complement targets a different estimand and makes random loss systematically higher than the unrestricted expectation under concentration.

**T4 | CERTIFIED_BEDROCK B1.** For a fixed k, equal costs, nonnegative additive sensitivity scores, inclusion of a top layer reduces the unprotected mass by its score compared with leaving that slot unused (and relative to replacing it with a less sensitive layer). Actual draws and overlap are exact. **FALSE_BEDROCK_SUSPECT** for the claim that the measured margin collapse itself proves weaker Value-Brake physics, or that a common random protocol was applied. **OPEN_BOUNDARY** on causal fraction of measured KL reduction due to L27, since both policy and quantizer changed.

### B2. Why does a 7,256x RMS spike fail to predict the protection margin?

**T1.** The corrected 2B layers.json stores per-layer energy, ratio, KL and 64 site KL values; quantize.py:27-46 temporarily fits all seven W4 matrices and ranks sensitivity using calibration KL. In 2B:19-55 the recurrent L2 spike is 99.995643% top-31 energy, RMS 7256.3315x, single-layer KL 1.3708305 millinats; L27 has 90.180290%, 312.6032x and 9.6365130 millinats. In MDLM 1B-2:11,16 L2 is 99.995154%, 6942.3164x and 2.2298366 mnat; L27 is 88.677388%, 302.0924x and 7.5746661 mnat. In Wave 2A L2 is weak (22.8331%, 15.9221x, 0.063700 mnat), while L23 is sensitivity max 2.556871 mnat and L0 the energy/RMS maximum 84.7128%, 170.3593x. These are different checkpoints and activation input dimensions.

**T2.** 2B reports cross-checkpoint layerwise energy Spearman 0.834154 for MDLM/BD3, but within-checkpoint energy-vs-KL Spearman is 0.055282 / -0.094143 respectively (2B:54). A stable tomography fingerprint need not track decision sensitivity. S5 recomputes concentration from raw 2B layers.json and 2A profile.json; Gini defined as \(\sum_{i,j}|s_i-s_j|/(2N\sum_i s_i)\).

|Quantity|2A|2B|
|---|---:|---:|
|Top-k KL mass share \(\alpha\)|0.8185|0.6217|
|k/N|0.4583|0.3571|
|Gini|0.5083|0.3956|
|Realized additive Rand/VB|4.7223|1.4136|
|Uniform-all expected additive Rand/VB|2.984 (from \((1-k/N)/(1-\alpha)\))|1.6995|
|Observed 50% Rand/PC|104.7841|2.03874503|

2B total single-layer KL mass S=0.039004758939867296 nats, VB protected mass 0.024250745140723513, Rand protected mass 0.018148020518625164. Therefore 2B additive residuals are 0.014754013799143783 and 0.020856738421242132. 2A raw total is 11.647829598060518 millinats, VB mass 9.533450155271428, Rand mass 1.6631471151967947. Concentration is lower in BD3 even though its absolute highest energy spike is far larger.

**T3.** Down-projection activation energy is a coordinate magnitude. Its perturbation matters only through the quantized weight residual and downstream sensitivity. For channel i, a large \(G_{ii}\) can be paired with near-zero residual at that channel; even nonzero error can lie in a downstream softmax quotient direction. Inverting the extreme-channel question into the full end-to-end perturbation gives the Fisher block expression in A3. Conversely low activation energy at one channel or layer does not prove low effect of the complete W4 perturbation. q/k norms and block masks may change the downstream Jacobian; there is no isolated q/k norm or mask intervention in these records. The selection scores also use different Base recipes in 2A and 2B, so the measured Ginis describe each experiment's scoring operator.

**T4 | CERTIFIED_BEDROCK B2.** The exact layer-ranking score is the expected marginal loss *saved* by precision, under additive loss and equal cost. A local RMS spike alone can be arbitrarily large at fixed loss sensitivity. The weak measured energy-vs-KL rank correlations confirm that substituting energy rank for loss rank would change this experiment. **OPEN_BOUNDARY** on causal explanation of architectural Gini difference, and on whether the outlier is a causal Value-Brake component.

### B3. Under what exact conditions does Value-Brake protection dominate?

**T1.** A precise isolation experiment needs a 2x2 crossing top-k/uniform draw with identical W4 RTN/GPTQ recipes and byte budget, the same pinned probe panel, and multiple unrestricted seeds (with overlap recorded). A complementary null measures sensitivity to deliberately omitting top-k. An unrestricted null estimates generic placement. Historical 2A/2B random arms use different pools and recipes. The aggregate sensitivities are observational single-layer W4 KL, not measured W4-to-W8 marginal gains in a joint model.

**T2.** Fix a loss metric, a common W4 quantizer, high-precision alternative, equal layer storage increments, and additive nonnegative precision savings \(s_i\). Let an irreducible loss floor \(c\ge0\) include W8 and shared residuals. For protected set P,
\[
 \mathcal L(P)=c+\sum_{i\notin P}s_i=c+S-s(P),
 \qquad S=\sum_{i=1}^N s_i,\quad s(P)=\sum_{i\in P}s_i.
\]
For V top-k, R any k-set, \(\alpha=s(V)/S\), \(\beta=s(R)/S\), \(S>0\), \(\mathcal L(V)>0\),

\[
 \boxed{\frac{\mathcal L(R)}{\mathcal L(V)}\ge r
 \iff \alpha\ge \frac{r-1+\beta+(r-1)c/S}{r}.}\tag{B}
\]
Proof is multiplication by \(c+S(1-\alpha)>0\) and rearrangement. For r=1 this is simply \(\alpha\ge\beta\), with strict dominance iff \(\alpha>\beta\). Swapping any lower-score protected layer with a higher-score unprotected layer reduces loss by their exact difference. If there are ties, all maximizing sets are equivalent. If the denominator vanishes, use absolute loss difference and treat positive-over-zero as an infinite extended ratio.

For uniform unrestricted R, \(\mathbb E[\beta]=k/N\); expected ratio is \((c/S+1-k/N)/(c/S+1-\alpha)\). Hence expected strict dominance iff \(\alpha>k/N\), with an r-fold target using (B) at \(\beta=k/N\). E.g. at c=0 an expected 3x needs \(\alpha\ge1-(1-k/N)/3\), i.e. 0.785714 for 2B, so its observed tomography mass 0.6217 cannot guarantee that margin even under the additive model. For the actual R with \(\beta\approx0.4653\), the requirement is larger. For complementary random draws when \(k\le N-k\), \(\mathbb E[\beta]=\tfrac{k}{N-k}(1-\alpha)\), a different denominator again. c>0 pulls all ratios toward one.

**T3.** Removing the additive assumption introduces interactions. Define residual \(h(P)=\mathcal L_{\rm actual}(P)-[c+S-s(P)]\) for a chosen score vector. Exact loss difference becomes
\[
 \mathcal L_{\rm actual}(R)-\mathcal L_{\rm actual}(V)
 =s(V)-s(R)+h(R)-h(V).
\]
Then dominance holds iff \(s(V)-s(R)>h(V)-h(R)\); a sufficient certificate against bounded interaction error \(|h(V)|,|h(R)|\le\epsilon\) is \(s(V)-s(R)>2\epsilon\). In the leading Fisher model, cross-layer contributions can cancel or reinforce; protection changes W4-to-W8 errors rather than deleting them. If costs differ, selection solves \(\max\sum_i s_i x_i\) with \(\sum_i b_i x_i\le B_{\rm bytes}\), \(x_i\in\{0,1\}\); top-k only solves the equal-increment case.

Native spherical training flips the design problem from protecting exceptional late-born layers to controlling each suboperator's functional error from initialization. If \(\epsilon_\ell\) bounds its perturbation in norm and subsequent maps have Lipschitz factors \(L_j\), a telescoping bound gives
\[
 \|\delta z\|\le \sum_\ell \epsilon_\ell\prod_{j>\ell}L_j.
\]
An equal per-stage error budget can make enormous marginal protections unnecessary; it cannot guarantee no sensitivity concentration unless the downstream factors and local errors are controlled.

**T4 | CERTIFIED_BEDROCK B3.** Equation (B), its strict cases, and the interaction-aware condition are exact under their stated metrics. S5 and S8.8-S8.9 verify the layer mass conditions from the raw decimal scores with fractions.Fraction. A concentration statistic such as Gini does not uniquely determine top-k mass or R's overlap. The observed 104.78x and 2.039x are end-to-end measurements with interacting layers and different quantizers. They cannot be identified with the additive predicted 4.7223x and 1.4136x. **OPEN_BOUNDARY** on a certified quantitative decomposition of the empirical margin; keep multi-seed matched-quantizer controls as the kill test.

## 3. Surprise C | Why PACT is fast, diverse, incomplete and factually unsuccessful

### C1. Why are there unresolved masks at exit?

**T1 | Exact stopping-rule audit.** In 2B common.py:21-25, tokenizer mask and pad are distinct; the stored IDs are mask=151669, EOS=151645, pad=151643. runtime.py:114-175 constructs the next block of mask slots, processes a prefix cache forward, denoises only open slots, commits chosen greedy proposals, and exits immediately on *any* EOS in that block at lines 165-167. Line 168 copies the partially filled block into x. The inner loop at 138 has at most room iterations (or the replay schedule); there is no final non-mask fill. EOS can appear at the end of a block before its earlier sites are unmasked. A proposal of MASK would also leave progress unchanged; protocol_corrected.md:5 explicitly allows this. None of the recorded commit tokens equals MASK, so that second hazard did not fire in this run.

The following is directly from gen_*.jsonl, S7. All five arms have 320 code slots, 125 factual slots, 445 total slots. All factual prompts reach EOS in the first block on one denoising forward plus one prefix forward (NFE=2).

|Arm|All raw masks|Masks in code|Masks before first factual EOS|Masks after first factual EOS|
|---|---:|---:|---:|---:|
|FP32 stock|120|0|120|0|
|PC packed PACT|55|0|55|0|
|PC expanded PACT|55|0|55|0|
|PC packed quota-random|55|0|25|30|
|RandProt packed PACT|59|0|59|0|

PACT's 55/445=12.3595506%, but 55/125=44% of the factual allocated slots remain unresolved. FP32 stock 120/445=26.9662921%, with zero visible factual tokens. The raw localization is decisive: every PACT hole precedes EOS (and every stock hole does too). Dropping post-EOS buffers cannot repair PACT. The original verifier's anticipated post-EOS localization was reversed by the actual IDs.

|Expected fact (data.json:9-13)|Slots|PC PACT masks|First EOS index (0-based)|PC PACT commit attempts|Visible decoded text|
|---|---:|---:|---:|---:|---|
|Tokyo|29|5|10|24|The capital of Japan is|
|Mars|25|19|19|6|(empty)|
|Au|27|5|12|22|The chemical symbol for gold is Au|
|43|26|10|15|16|7 + 26|
|9|18|16|16|2|(empty)|

The high EOS confidence induced a premature block stop across all factual examples. Subsequent commits never occur. In quota-random, EOS visible truncation remains while the primary EOS break is bypassed to replay the scheduled quotas; equal raw mask totals coexist with different hole positions.

**T2 | Metric swap.** grade.py:20-24 exact-trims text, computes D2 on visible non-special IDs, and records literal pad and mask separately. The grade omits hole positions when rendering text (runtime.py:173-175), so D2 can bridge an unresolved gap. Literal pads are zero in every arm; the combined pad+mask failure rate is 12.3595506% for intended PACT, exceeding the historical 5% literal-pad threshold if measured with that alternate definition. Formal KG-BD3-2 stays PASS under its frozen metric. The code-only pooled D2 is 0.7365079365 stock vs 0.7523809524 PACT (ratio 1.02155); on all visible text 0.736507937 vs 0.759878419 (1.03173147). Empty stock factual outputs contribute no bigrams at all. PACT produces some visible text in three of five factual rows, including the correct substring Au in one, yet exact-format score is zero. Thus exact-string failure, missing tokens, semantic answer presence and diversity answer different questions.

PACT vs FP32 stock wall 115.020439 / 22.341859 = 5.1482035x; NFE 345 / 184 = 1.875x. Expanded PC PACT wall 57.025321/22.341859=2.5524x relative to packed PC PACT at identical 184 NFE and identical token/commit traces. The speed advantage comprises sampler schedule and kernel/representation effects (grouped calibration and quantization also differ). Neither NFE nor wall measures completeness. All code slots fill; 4/5 executable tasks pass for both PC PACT and stock. The 4/10 combined gate is equality against a baseline that gets zero facts.

**T3 | Reverse stopping logic.** Let \(A_t=\{i:x_i^t=M\}\) in the allocated active block and \(C_t\subseteq A_t\) be chosen positions. Let \(R_t=\{i\in C_t:\hat x_i^t\ne M\}\). Then
\[
 A_{t+1}=A_t\setminus R_t,\qquad
 |A_{t+1}|=|A_t|-|R_t|.
\]
At any proposed EOS index e, the required output prefix is \(I_e=\{0,\ldots,e-1\}\). Semantic termination must satisfy both \(x_e=\mathrm{EOS}\) and \(A_t\cap I_e=\varnothing\). In replay, choose the analogous required prefix after EOS selection. The old event \(\exists i:x_i=\mathrm{EOS}\) is strictly weaker. Example \((M,\mathrm{EOS})\) satisfies the old rule and has a missing required token. Flipping "commit EOS now" into "finish only when the prefix contract holds" isolates the bug independent of precision or geometry.

**T4 | CERTIFIED_BEDROCK C1 (T1-fixable).** For finite required set I, if every unfinished step reduces \(|A_t\cap I|\) by at least one, termination takes at most \(|A_0\cap I|\) such steps. If terminal fill assigns each remaining required site from \(\mathcal V\setminus\{M,\mathrm{PAD}\}\) (and respects EOS ordering), \(|A_T\cap I|=0\) exactly. The necessary and sufficient zero-hole condition is simply that last equality. Implement EOS as provisional until the prefix is complete, exclude MASK/PAD from required payload proposals, force the last step to fill all unresolved required sites, and distinguish unused capacity from payload. If EOS itself is proposed too soon, defer final EOS selection or make it revisable. This is an executable contract for a discrete sampler. S8.13 gives the finite terminal-fill witness. The frozen run lacks it on the early-EOS path. A forced fill may reduce speedup and may still generate factually incorrect text. **OPEN_BOUNDARY** on repaired scores and wall costs.

### C2. Why are errors immutable even when masks are completely filled?

**T1.** runtime.py:139 chooses only block==mask. No statement updates a non-mask committed site. S7 checks all 50 stored traces and finds no duplicate committed position. Since none of those chosen tokens is MASK, this is a direct no-revision observation. 1B-2 and prior peel B.1 similarly distinguished precommit proposal flips from genuine revocation. The fixed prefix cache and early selected EOS make context irreversible in 2B's current decoding implementation.

**T2.** Cardinality of the unresolved set is an exact progress metric, yet it carries no guarantee about the conditional posterior of already committed symbols. Mean confidence, margin, entropy, NLL, D2 and mask count can all improve on an incorrect solution. Example true string ab and committed aa gives zero masks with zero exact match. For a categorical posterior p, argmax confidence yields \(-\log\max p\le H(p)\), as in prior peel B.3. Scoring self-consistency rewards mode decisions and cannot certify task correctness.

**T3 | Support inversion.** In the forward absorbing-mask process on \(\mathcal A=\mathcal V\cup\{M\}\) one has \(q_t(x_t|x_0)=(1-t)\delta_{x_0}+t\delta_M\). For the reverse pure absorbing unmask sampler, at site i the transition kernel has support
\[
 K_t(y|x)=0\quad\text{for }x\ne M,\ y\ne x,\qquad
 K_t(y|x)=\delta_x(y)\quad (x\ne M).
\]
Consequently for any later horizon r, \(K_{t+r:t}(b|a)=0\) for distinct ordinary tokens a,b. If true token b and committed a differ, the remaining process has probability zero of repairing it. At joint state X, the set of compatible completions shrinks under each non-mask commitment; if the gold string Y is outside it, it stays outside. A hard EOS/length decision has the same support consequence if never revised. This proof uses reachability, independent of confidence values or max step count.

For continuous latent diffusion, sphere connectivity alone permits paths between states. For example a unit state z and target y with \(\theta=\arccos(z^\top y)\) and \(0<\theta<\pi\) can follow a great-circle path. Yet a learned vector field may vanish at z, or a per-site freeze flag may artificially make it absorbing. To rule out hard support obstructions, use continuous revisable latent updates while active, with a nondegenerate tangent diffusion or a demonstrated controllable tangent update family. A deterministic exact geodesic controller with access to target direction and speed V>0 traverses distance \(\theta\) in \(\theta/V\le \pi/V\). A mere cap \(\|\dot z\|\le V\) implies the lower bound \(T\ge\theta/V\), and does not imply controllability. At the antipode choose any unit tangent initial direction, possible for d>=2. A fixed terminal target is still a learning problem.

**T4 | CERTIFIED_BEDROCK C2 (structural under stated support).** A committed-token error is irreducible for the pure absorbing unmask reverse kernel. The obstruction is its directed support and one-way commitment, rather than discreteness in isolation. A discrete remasking or resampling kernel with positive transitions between ordinary symbols also breaks that obstruction. A continuous process with an absorbing fixed point can recreate it. S8.12 verifies the finite support witness and S8.5 checks the spherical path-length bound with the required velocity qualification. **FALSE_BEDROCK_SUSPECT** for universal statements that all simplex processes must deadlock, or that every continuous spherical process automatically corrects errors. **OPEN_BOUNDARY** on how many of the five failed factual prompts would recover after revisable denoising.

### C3. Why does an external codec matter for the solved-future architecture?

**T1.** In 2B the vocabulary-sized pre-softmax readout occurs every denoising scan (runtime.py:142-145), and control depends on token probabilities plus a special ID. LPI-239 proposes continuous flow with modality codec outside the core. Readout is then a boundary operation, so sentinel IDs and first-EOS rules become avoidable within the repeated computation. This proposal is at architecture stage; no training result yet establishes factual competence.

**T2.** Continuous residuals, geodesic errors, external reconstruction and discrete quality must be evaluated jointly. Let \(E_\phi,D_\psi\) be codec functions and codeword separation \(\delta_{\min}=\min_{a\ne b}\|E_\phi(a)-E_\phi(b)\|>0\) for a finite injective symbol alphabet. For nearest-codeword decode,
\[
 \|z_T-E_\phi(a)\|<\delta_{\min}/2\quad\Rightarrow\quad D_\psi(z_T)=a
 \tag{C}
\]
by the triangle inequality. No small iterate movement alone implies the left inequality. A lossy visual codec requires a declared reconstruction distortion; external readout can still lose information.

**T3.** Model core evolves \(z\in(\mathbb S^{d-1})^N\), with no special token state in its API. Decoding \(D_\psi\) occurs once after the whole latent sequence is ready. A finite length or explicit continuous length-control channel determines N, then a boundary codec checks valid bytes/pixels. A length estimate can be revisable until the boundary. This inversion removes the token commitment support constraint from the scan loop. Continuous noise with full tangent support permits moves into every sufficiently small open neighborhood (use a retraction/exponential map and a tangent Gaussian with nonzero variance). With all sites eligible every scan and no frozen coordinates, finite paths of positive-probability open-neighborhood transitions can reach any open target neighborhood on the connected product sphere. This is a support property. It does not give high probability or fast convergence to the correct codeword.

**T4 | CERTIFIED_BEDROCK C3.** Equation (C) and the absence of special-token states in a continuous typed interface eliminate internal unresolved-mask counting by construction. The reachability statement additionally needs active full-support motion, and a final validity contract is still required. **OPEN_BOUNDARY** on learned accuracy, codec rate/distortion, sufficient finite refinement budget and wall gains. An all-zero vector, NaN, constant latent, wrong codeword or an ill-specified output length can still be a failure.

## 4. Future-Back Inversion | LPI-239 Stage-2 architecture ping-pong

Stand in the solved future where a C++20 core generates correct, fully resolved outputs at lower compute than matched AR and MDLM baselines. The broken defaults are post-hoc universal H128, protection based on activation spikes, random controls with unequal selection frames, irreversible discrete proposals, early EOS before prefix completion and stopping on local confidence alone. The following design constraints carry the exact operators into the LPI-239 specification from step 0. They exclude the certified failure mechanisms when their invariants are maintained. Learned task performance remains subject to matched experiments.

### D1. Rotation and quantization contract (A)

1. Use native groups of g=32 input columns for W4, with hardware tiles for 16 outputs and 128 aligned input columns. Hardware tile B_tile=128 need not equal rotation block B. Default identity, or use \(H=\bigoplus_g H_{32}\) constrained to individual groups. A signed permutation of intact groups also preserves the group algebra. For all matrices C with \(P_gC=C\), such H satisfies \(P_g(H^\top CH)=H^\top CH\); S8.1 verifies exact integer closure. S8.2 shows 12,288 off-group entries after H128 on the same synthetic group-diagonal matrix. More generally for group-preserving H, \(\|P_g^\perp(H^\top CH)\|_F=\|P_g^\perp C\|_F\). Thus group alignment excludes *rotation-created* mixing across group blocks, while pre-existing covariance and GPTQ propagation can retain cross-group effects.
2. Require \(d_{\rm in}\bmod g=0\), group-aware layout and exact reciprocal transform semantics; 64 B alignment and ZMM packing are representational. If H128 is ever enabled across four G32 groups, certify (A) on each relevant empirical matrix with a safety margin, or retain identity. Even B=g cannot guarantee decrease because coordinate integer rounding remains basis dependent. An architecture-wide loss gate must separately measure held-out quality and centered logit or codec error; local Gram bounds are insufficient.
3. Train the effective quantized operator inside the loss (with explicit forward code/scales and declared surrogate or straight-through gradient). Maintain final FP16 scale and signed code bounds; compute actual residual \(\epsilon=\|W_Q-W\|_2\) or Frobenius upper bound. For \(\|x\|=1\), \(\|(W_Q-W)x\|\le\epsilon\). If both bases are admissible, choose the lower declared measured distortion at equal bytes. This decision guarantees non-increase on the declared calibration objective; for held-out transfer, measure deltas and uncertainty. Native quantization awareness removes the assumption of dense-trained gauge invariance surviving a post-hoc coordinate codebook.
4. For pressure operator \(P=(I+\lambda S)^{-1}\), require \(\lambda\ge0\), \(S=N^{-1}\sum_j w_j u_j u_j^\top\succeq0\), \(w_j\ge0\), \(\|u_j\|=1\). Then \(0<\lambda_{\min}(P)\le\lambda_{\max}(P)\le1\), and with \(w_j\le W_{\max}\), \(\lambda_{\min}(P)\ge1/(1+\lambda W_{\max})\). This controls pressure amplitude with no Hessian-condition-number story for the rotation sign. Include positional transport or local directed stencil to avoid the permutation ambiguity of a global unordered moment.

**T1** Verify scalar/AVX-512 codes, scales and output residual at initialization and after updates with group tails and multiple scan lengths. **T2** record group range, Gram contraction, centered error, KL or codec loss. **T3** use training-time quantized forward, retract and recompute residuals; apply quotient invariance only to the dense map. **T4 CERTIFIED_BEDROCK** group algebra invariance, operator norm bound and pressure SPD bounds. **OPEN_BOUNDARY** end-to-end quality, actual training stability and hardware throughput.

### D2. Outlier-birth and precision-allocation contract (B)

Use row-shell MACRO, eigen-SWA and bounded Value-Brake as explicit training operators. At initialization and after every update for row \(w_i\), choose \(r_i>0\), \(\|w_i\|=r_i\). For preconditioned gradient \(g_i'\),
\[
 v_i=(I-w_iw_i^\top/r_i^2)g_i',\quad
 w_i^+=r_i\frac{w_i-\eta v_i}{\|w_i-\eta v_i\|}.
\]
Since \(w_i^\top v_i=0\), the denominator is \(\sqrt{r_i^2+\eta^2\|v_i\|^2}\ge r_i\). If a spectral or polar transform follows projection, reproject on the tangent before retracting. Bound effective learned row gains by \(r_i\le R\) including quantized forward weights and all multiplicative gains. For eigen-SWA row mean \(\bar w=(1-\gamma)w+\gamma w'\), renormalize if nonzero (\(\|\bar w\|^2=r_i^2[1-2\gamma(1-\gamma)(1-\cos\theta)]\)); guard the zero-antipodal case with a declared nonzero fallback. This preserves row norm rather than interpreting Euclidean chord shrinkage as information loss. Finite numerical tolerances must be included in caps.

For unit core state z, \(|w_i^\top z|\le R\). If gating uses bounded scalar \(|a_i|\le A\), value \(|v_i|\le V\), output \(|a_iv_i|\le AV\). A SwiGLU-like product requires explicit bounds on both the gate and value, plus row gain and normalization after mixing. Use Gate-Switch for routing and Value-Brake with \(0<b_{\min}\le b_i\le b_{\max}\) for modulating refinement; the positive lower bound prevents the brake itself permanently disabling a site's mobility when an update is needed. If residual or scan mixing sums terms, enforce a convex or spectrally bounded combination. Unbounded affine gain paths bypass the row-shell guarantee.

Absolute amplitude alone cannot bound Paper 2's max/median ratio. Counterexample \(W=I_3,x=e_1\) has unit orthogonal rows, unit input and activation \((1,0,0)\), giving a zero median and unbounded ratio (S8.10). Row-ball synthetic channel energy max/median falls 1265.2x -> 165.5x (S8.4), but this is sample-specific. To certify the desired ratio on a declared nonempty window \(\mathcal W\) of N vectors, define \(e_j=N^{-1}\sum_{t\in\mathcal W} a_{tj}^2\); the necessary and sufficient positive-median criterion for target \(K\) is
\[
 \boxed{\operatorname{median}_j e_j>0,\qquad
 \max_j e_j<K^2\operatorname{median}_j e_j.}\tag{D}
\]
Choose caps \(|a_{tj}|\le U\) throughout the window, and an independent floor \(\operatorname{median}_j e_j\ge L^2>0\) with \(U/L<K\). For K=20, U=3, L=1/4 gives certificate 12<20 (S8.11). The cap is structural from bounded operators and row constraints; the median floor must be actively maintained or checked. E.g. for unbiased quantizer-facing linear activations \(a_j=w_j^\top x\) with empirical input Gram \(\Sigma_\mathcal W\succeq \sigma_- I\) and row norms \(r_j\ge r_{\min}\), each \(e_j=w_j^\top\Sigma_\mathcal W w_j\ge\sigma_- r_{\min}^2\). If \(\Sigma_\mathcal W\preceq\sigma_+ I\), the ratio is bounded by \(R\sqrt{\sigma_+}/(r_{\min}\sqrt{\sigma_-})\). Require that bound <20 or directly enforce (D). The Gram condition is impossible when the window contains fewer independent vectors than input dimension, and does not automatically extend through nonlinear gates. Compute (D) after all gating, before each group-quantizer-facing input, including intermediate coordinates. For a degenerate window mark the diagnostic undefined (all zero) or failed (positive max, zero median). A fallback precision or bounded rebalancing operation must be validated under the same loss. Such a gate prevents silently certifying an outlier-contaminated W4 state; it does not prove every possible input can be encoded while satisfying the floor.

For allocation of train compute, use prior peel's Cauchy-Schwarz identity. With \(a_i,c_i>0\), \(\sum c_i x_i\le K\), \(x_i>0\),
\[
 \min \sum_i a_i/x_i=\frac{(\sum_i\sqrt{a_ic_i})^2}{K},\quad
 x_i=\frac{K\sqrt{a_i/c_i}}{\sum_j\sqrt{a_jc_j}}.
\]
For Suffix-KKT, take the declared positive suffix weight at schedule points before zero remaining integral, handle the finite terminal step separately; this is a budget optimum conditional on its surrogate objective, independent of median-energy floors. Verify each row constraint and active precision error after preconditioner, SWA and quantization.

Protection must be based on W4-to-W8 functional savings under the same quantizer, cost and downstream objective, with (B) only applied when additivity is validated or an interaction bound is given. A looped core reuses parameters across scans, so one protected weight block affects multiple applications. Treat recurring contributions as a joint decision (including repeated-time interactions), not independent static layers. Balanced absolute precision budgets per subsystem with downstream norm bounds are the from-scratch alternative to rescuing a late outlier layer. Byte-matched random-control draws must come from the same predeclared frame with overlap and seed reported. If the core is uniformly precise and \(s_i\) are equal, \(\alpha=k/N\) and expected advantage correctly vanishes. This is desirable for resilience; a giant RandProt loss margin is not itself a design objective.

**T1** Check exact row-norm and gain invariants from initialization across every optimizer and scan path. **T2** check (D), absolute amplitude, saturation, centered output error and task loss, and matched-cost precision saving. **T3** move the bound into native training, using inverse-Fisher allocation when justified; do not infer outlier freedom from spherical norm. **T4 CERTIFIED_BEDROCK** row-shell retraction, amplitude caps, condition (D), additive and interaction bounds in (B), and budget identity. **OPEN_BOUNDARY** simultaneous satisfaction of the activation median floor and learning/expressivity on all real windows. A shell alone can never certify the ratio for arbitrary data.

### D3. Active continuous scan, completeness and external codec contract (C)

Represent every active position by a finite unit vector \(z_i^k\in\mathbb S^{d-1}\), d>=2. Maintain a separate, valid length extent N or continuous length estimate; no token logits, IDs, special values or categorical commits inside the K-step core. The codec returns \(E_\phi\) valid states at startup and \(D_\psi\) returns a complete valid output at the boundary. A homogeneous state variable alone can encode no length unless that extent or an explicit slot-length signal is supplied.

Use synchronous READ -> COMPUTE -> LATCH -> ACTUATE (separate old/new buffers) with
\[
 u_i^k=(I-z_i^k(z_i^k)^\top)\,f_\theta(z^k,z^0,\tau_k)_i,\qquad
 z_i^{k+1}=\frac{z_i^k+\eta_k b_i^k u_i^k}{\sqrt{1+\eta_k^2(b_i^k)^2\|u_i^k\|^2}},
 \tag{E}
\]
where step sizes finite, \(0<b_{\min}\le b_i^k\le b_{\max}\), and the routed tangent velocity is bounded. Equation (E) gives unit norm and never hits the origin in exact real arithmetic. Add nondegenerate tangent noise (during diffusion or an explicit exploration phase with nonzero variance), or certify a controllable tangent direction family, if all-state open-neighborhood reachability is required. Continuous computation permits revising every site until global acceptance; it cannot rely on a frozen high-confidence site. If adaptive per-site actuation is used, re-evaluate eligibility under new context and ensure a fair active update schedule. For C++20 finite precision test finite/unit tolerance and round-trip geometry with deterministic seeds and explicit handling of zero inputs. A finite machine has a discrete representable state set; the continuous support proof is a real-arithmetic design condition, and numerical coverage requires its own tests.

For steady-clock relaminarization, let \(F_\theta\) be the simultaneous fixed-clock map with verified contraction factor \(q<1\) on an invariant complete chart or subset of the product sphere (metric d_S or suitable norm). Then a computable fixed-point error bound is \(d_S(z^k,z^*)\le d_S(z^k,F_\theta z^k)/(1-q)\) by summing the geometric tail. If clock changes, freeze it for the certificate or include a bound on map drift; a small move from tiny LR, zero gradient or a vanishing brake is not a certificate of correct denoising. Use a Lyapunov/residual check with a quality or decoder margin gate and maximum scan cap. At the cap every position must still decode to a valid value. If the correctness certificate fails, return a declared failure/uncertain result or further allowed refinement with charged compute, never silently claim convergence. Correctness may require the trained fixed point itself to approximate the intended codeword. A contraction alone can converge to the wrong fixed point.

For a concrete external byte codec at d>=256, choose 256 orthogonal unit codewords \(E(a)=e_a\), outer nearest-neighbor decoder. \(\delta_{\min}=\sqrt2\). Condition (C) becomes squared distance <1/2. Every vector in the sphere maps to a byte under deterministic tie-breaking, with no MASK or PAD in the output alphabet. No vocabulary embedding/softmax occurs during the repeated flow. Output validity, e.g. UTF-8, program syntax or factual exact answer, is a separate boundary constraint; a sequence of bytes can still be invalid UTF-8. For patches choose a codec with a measured reconstruction bound and total mapping on the admissible latent domain. One toy rational sphere check in S8.14-S8.15 has \(z=(3/5,4/5)\), squared distance to \(e_2=2/5<1/2\), and to \(e_1=4/5\); decoder recovers the second codeword. The triangle inequality certifies its uniqueness. If a converged point \(z^*\) itself lies at distance \(\epsilon_*\) from the target, the residual-based bound plus \(\epsilon_*\) must be <\(\delta_{\min}/2\) for exact reconstruction. Without \(\epsilon_*\), this is a conditional quality certificate.

**T1** Enforce completeness/valid length at the external interface, no early per-symbol commit, and compare with the forced-fill discrete control at matched compute. **T2** measure latent geodesic residual, codec reconstruction, actual full required output coverage, exact task score, diversity and wall. **T3** invert absorbing support into revisable tangent flow; maintain pressure/stencil/scan coupling with externalized readout. **T4 CERTIFIED_BEDROCK** unit retraction, no internal symbolic sentinel, conditional reachability, fixed-map residual bound and codec separation margin. **OPEN_BOUNDARY** learned fixed point quality, finite-step reachability probability, convergence under clock change, and modality-specific reconstruction.

### D4. Stage-2 falsification targets

|Mechanism|Construction invariant at step 0 and every update|Matched evaluation / kill condition|
|---|---|---|
|H128 group mismatch|No rotation across quantization groups by default; declared cross-group rotation only with (A) and residual budget.|Kill any claimed universal benefit if matched calibration and held-out codec loss increase under selected rotation. Report actual group and end-to-end contractions.|
|Outlier birth|Bound actual effective weight row radius, nonlinear amplitude and gains; enforce and measure (D) per quantizer-input window.|Kill claimed <20x ratio if positive max with zero median or max/median >=20 on a declared nondegenerate window. Track fraction of rejected windows.|
|Protection|Same quantizer, same cost, measured marginal savings and interaction bounds; identical random sampling frame.|Kill causal VB claim if matched-quantizer controls and multiple seeds fail the prespecified margin. No expectation of giant margin for uniformly robust native training.|
|Absorbing deadlock|No hard symbolic commitments in the core; unit reachable latents, all active until full boundary validity.|Kill on unresolved required output, invalid latent/length, or successful status without complete decode. Charge full repair cost.|
|Halting quality|Fixed-map residual and appropriate reconstruction/quality bound before declaring convergence.|Kill speed-quality claim if matched baselines win on factual/executable/denoising quality or if fewer scans simply yield wrong fixed points.|
|External codec|Codec boundary round trip, modality-specific validity, report codec work once per input/output.|Kill architecture claim if desired quality falls inside codec distortion floor, or all measured gains disappear at equal compute and complete output.|

A proposed C++20 implementation should test these invariants on the actual forward, backward, retraction, clipping and packed-kernel paths. The provable elimination of A is elimination of cross-group rotation mixing by construction or a local measured-error decision, of B is bounded protected-operator sensitivity and a valid comparison protocol (conditional on the declared floor and error budget), and of C is elimination of irreversible token support and incomplete-output success states. No geometry alone guarantees correct language answers, universal post-training quantization gains or a bounded ratio on every input.

## 5. Verification and seal

The resume verifier already existed. Run exactly

    [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B scratch/lpi206_ml_campaign/wave2b_bd3lm/peel_verify.py

The first run stopped in S6.5. The preceding report records the missing unrotated off-group covariance and inconsistent MSE normalization. Repairs were limited to the verification script: correct those expressions, repair the first-candidate scale selection in the fit4 replica, check the actual signs rather than an assumed synthetic regime label, use raw 2A profile values, localize mask IDs from stored traces rather than supposing they were after EOS, and qualify the speed-cap and row-ball statements. Add exact rational counterexamples and checks for selection masses, median-floor, absorbing support and codec margin to test the corrected certificates. The original measurements and model code remain untouched.

Final receipt (stdlib only, no bare asserts; direct run with isolated interpreter and bytecode disabled):

|Verifier section|Result|
|---|---|
|S1|Exact integer butterfly equivalence and conjugation; B/g and projection counts checked|
|S2|Synthetic ridge/Gram scaling codes and scales matched|
|S3|Both random draws exact, overlap asymmetry reproduced|
|S4|All mean/median ratios and 43/66 count reproduced|
|S5|Mass shares, Gini, additive ratios from stored sensitivities|
|S6|Full covariance decomposition residuals <1e-6; exact 16/49 amplification and inverse reduction witness|
|S7|445-slot raw and position accounting, zero duplicate commitments, actual pre-EOS masks|
|S8|Block-algebra closure, row-ball sample, geodesic/chord and budget checks, exact mass and counterexample checks|

Output final line: ALL CHECKS PASSED (750 lines scanned, 0 bare asserts).

Verifier SHA-256: 35f80aac2ee8fe3ac771d998d25c41dae9fc1c359ee02dc62c3125ddf9257ee3

Raw evidence [EVIDENCE_SHA256SUMS](wave2b_bd3lm/EVIDENCE_SHA256SUMS), [protocol_corrected.md](wave2b_bd3lm/protocol_corrected.md), and 2A SHA256SUMS remain the historical input receipts. Exact algebraic proofs and small rational checks above certify the specified mathematical conditions. Empirical causal claims identified as OPEN_BOUNDARY remain unpromoted until their specified matched ablations exist.
