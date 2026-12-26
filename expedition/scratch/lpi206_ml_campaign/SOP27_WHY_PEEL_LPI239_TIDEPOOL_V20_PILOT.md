# LPI-239 | SOP-25 x SOP-27 | Tidepool v2.0 pilot

**Verdict: preserve the locked NO-GO. All four apparent walls are FALSE_BEDROCK_SUSPECT.** G6 has a constructive, same-mask counterexample. G4 has a frozen-model counterexample to the KL clause. G5 has a fixed-trajectory certification bottleneck and a separate scheduling defect. G2 has a real restricted-head obstruction and a context-modeling gap whose causal attribution is unresolved.

P4 beat MDLM by 0.622352328 BPB, but trailed AR by 2.442674232 BPB and missed the G2 allowance by 2.192674232. G1 and G3 passed at 26,552.45 input sites/s, 2.39936% overhead (AR 34.6708%), minimum erank 25.05857 and PR 14.34832. The faster-control advantage is 1.15198%. These are seed 23901, 30-second wall snapshots. The 220-second benchmark was withheld. Equal parameters and wall time do not establish equal compute, exposure or inference latency.

## 1. Excavation | every arm

Frozen aggregate receipt, source and checkpoint hashes were verified. The following independently extracted values retain every arm. PR is the minimum pooled controller-input PR, Cert is certified early windows out of 1,024, KL is in nats.

| Arm | Updates | Input/s | BPB | PR | KL | Random MSE | Cert |
|---|---:|---:|---:|---:|---:|---:|---:|
| P0 | 1316 | 44744 | 5.27737 | 1.249 | .003502 | .031643 | 4 |
| Fast | 1620 | 55095 | 5.44843 | 1.222 | .002264 | .052364 | 7 |
| P1 | 1582 | 53825 | 5.65920 | 6.239 | .002579 | .038746 | 3 |
| P2_1_95_cos | 895 | 30363 | 5.06372 | 8.606 | .007148 | .028149 | 30 |
| P2_1_95_only | 866 | 29387 | 5.11100 | 6.322 | .003730 | .053260 | 10 |
| P2_1_99_cos | 874 | 29634 | 4.95868 | 6.882 | .004193 | .023149 | 19 |
| P2_1_99_only | 913 | 30978 | 4.82188 | 7.509 | .006171 | .024495 | 36 |
| P2_2_95_cos | 845 | 28638 | 5.52600 | 3.699 | .001968 | .045873 | 0 |
| P2_2_95_only | 888 | 30132 | 5.41660 | 5.234 | .002433 | .033502 | 12 |
| P2_2_99_cos | 891 | 30227 | 5.61982 | 5.966 | .002415 | .047337 | 2 |
| P2_2_99_only | 814 | 27594 | 5.68572 | 5.769 | .001919 | .104945 | 0 |
| P3_fixed | 852 | 28878 | 5.08027 | 10.796 | .006413 | .076381 | 34 |
| P3_gain | 845 | 28647 | 5.12839 | 11.478 | .011039 | .062469 | 0 |
| P4 | 783 | 26552 | 4.87869 | 14.348 | .007356 | .032669 | 59 |
| AR | 770 | 26250 | 2.43601 | 2.014 | .019499 | .023534 | n/a |
| MDLM | 648 | 21942 | 5.50104 | 1.312 | .001727 | .024055 | n/a |

- P0 to Fast is the clean engineering control. All 1,316 common updates match, with packed transpose reuse and ordered AVX-512 geometric updates. Extra wall updates confound the +0.17106 BPB difference.
- Fast to P1 raises init and wall rank but worsens BPB by .21077. Broadcast division by sqrt(H) and the signed lift remove the controller's dominant common component. Rank measures diversity of inputs, not conditional predictive information.
- P2 pairs complementary masks. Each byte contributes 1/64 per canvas pair instead of 1/H_hidden on its original canvas. Targets cover all 512 sites/wave yet processing rises to 960 sites/wave. At 1x LR all four arms improve on P1. The 2x counterparts worsen their matched 1x BPB by .46228, .30560, .66113 and .86384 respectively. Their PRs also fall. Beta2 and cosine effects change sign across arms. The best P2 was 1x/.99/CE-only, selected post hoc here for diagnosis. P3/P4 used the preselected 1x/.95/CE-only setting.
- P3_fixed vs matched P2 improves BPB by .03073, Acc16 by 7.153 points and PR by 4.474. Random MSE worsens .02312. P3_gain worsens conditional BPB .04812 and KL .004626 while eliminating early certs. P4 improves BPB .20158 and random MSE .04371 vs P3_fixed with 69 fewer updates. The anchor changes mixed-modality gradients and the certificate changes diagnostic cost, so the BPB delta cannot isolate either intervention.
- AR/MDLM use the same 98,688 scalar budget but two independently weighted attention blocks and a tied learned 257 x 64 embedding/output table, with 4x/.999 AdamW. AR receives 689,024 text targets and P4 receives 696,192. P4 processed 1,491,840 total sites vs AR 787,456. Gross target starvation alone cannot account for the gap. MDLM has the same learned-head architecture as AR but masked training and 288,900 text targets.

## 2. G2 | conditional byte quality

**SOP-25 mismatch.** BPB was expected to approach 2.686014471 or better. Actual 4.878688703. Acc16/32 miss by .18545410/.14248535, and live invalid UTF-8 is 79/128 vs a .11375 ceiling (at most 14/128). High rank and 99.27% distinct-2 have not produced predictive suffix structure.

**T1. Why did learning stall?** Code path audit:

- `src/frame.hpp:6-50`, `src/codecs.hpp:22-37`, `src/model.hpp:521-550` set C[b,x] = character(b,x)/8 and logits l = 16 C z = 2 Walsh(z), with the matching adjoint 2 Walsh(p-y). There is no unintended 1/16 attenuation. P3_gain uses g = ||d||/sqrt(1+||d||²), l = 16gCz, and differentiates g via d/(||d||(1+||d||²)^(3/2)) at positive norm (model.hpp:344-347, 532-536). This introduces an extra route to suppress logits, and g can vanish. Fixed gain and sphere radius serve different purposes. The recorded 768-direction v2 rank/frame/gain and anchor finite-difference checks pass, with worst relative errors 3.89e-5 and 2.68e-5 respectively. There is no demonstrated adjoint factor bug.
- `model.hpp:146-190,225-288`: broadcast gradients receive 1/sqrt(H); learned controller contribution gets .25 in both directions. The state proposal is tangent projected, followed by normalize(z+c beta d/sqrt(1+||d||²)), beta in [.5,1], c0=3, c1=.5 delta0, c_next=Q delta. This rapidly freezes useful as well as useless proposals. Loss is applied at scan six only. Late refinements have small direct state authority.
- `optimizer.hpp:32-105`, `config.hpp:159-190`: row-normalized tangent optimizer eta=.025*f for Tidepool vs AR eta=.002*4*f=.008*f. Warmup is 16 updates each 256-update cycle, cosine decay to .1 peak. Peak angular row steps are atan(.025)=1.43210 degrees and atan(.05)=2.86241 degrees at 1x/2x (when the tangent norm exceeds the floor). Uniform gradient rescaling largely cancels in row normalization and moment preconditioning. Reweighting competing objectives changes their direction. The failed 2x arms argue against simply raising LR.
- `model.hpp:9-22,122-128,227-267,414-454`, `pressure.hpp:62-89`: Tidepool has 81,920 encoder matrix scalars + 16,384 shared scan matrix scalars + 384 vectors. Local byte mixing uses offsets +/-1, +/-2, giving a radius of 16 over two encoders and six scans along the local path. Global pressure still connects all sites via two 32-dimensional weighted means and 32 x 32 symmetric Grams, followed by inverse solves. Thus radius 16 is a local-path bound. AR has query-specific causal attention, learned byte representations and independent layers. Both paths use RoPE, AR on queries/keys and Tidepool on pressure columns/outputs. The pressure bank has no separately learned key/value retrieval or explicit immediately preceding-byte channel. Equal parameter count cannot certify equal conditional function class.

**T2. Which assumption owns the 2.442674232 BPB gap?** The following are exact frozen-checkpoint counterfactual scores on the 1,024 original suffix targets (IEEE FP64 reductions). Positive delta means worse than P4. They overlap and cannot be summed as a causal decomposition.

| Swap, unchanged P4 weights | BPB | Delta vs P4 |
|---|---:|---:|
| Original teacher-forced chain | 4.878688703 | 0 |
| Add complete centered train log-unigram bias | 5.231474382 | +.352785678 |
| Add only projection of that bias into col(C) | 5.003185960 | +.124497257 |
| Add only orthogonal bias component | 5.084296684 | +.205607981 |
| Add log P_train(byte given previous)/P_train(byte) | 4.096772364 | -.781916339 |
| Train-only smoothed bigram alone | 4.042206684 | -.836482019 |
| One parallel pass over all 8 suffix bytes | 5.615336209 | +.736647506 |
| Alternate target-independent noise draw | 4.818790635 | -.059898068 |
| Mean CE over 4 noise draws | 4.843749685 | -.034939018 |
| Probability mixture of those 4 draws | 4.701462263 | -.177226441 |
| Deterministic hidden init e_63 | 4.723171487 | -.155517217 |

(a) **Fixed frame bias wall, conditional scope.** The frame consists of two signed mutually unbiased Walsh bases with several distinct pairwise angles. Exact integer enumeration gives C^T C=4I, zero column sums, 128 antipodal pairs, 16,128 orthogonal pairs and 8,192 each at inner product +/-1/8. Centered logits lie in a 64-dimensional subspace and on a radius-32 sphere in that subspace (RMS 2). The antipodal identity l_b+l_(b xor 128)=0 forces p_b p_(b xor 128)=Z^-2 for every b. Of the centered train log-frequency vector's squared norm, 40.3523% lies outside col(C). A common scalar temperature still leaves the antipodal identity. Train add-one unigram entropy = 5.264826512 bits. Minimizing cross-entropy against this *constant marginal* on the unit ball gives a convex supporting-plane lower bound, and the feasible sphere point gives an upper bound on excess loss [0.429559892419, 0.429559892422] BPB (numerical sandwich, no interval-rounding claim). Formula: f(z)=logsumexp(16Cz)-16 p^T C z, lower=f(z0)-grad(f)^T z0-||grad(f)||. This is genuine restricted-head regret for a marginal-only problem. Conditional labels can be almost deterministic, so it does not bound the actual gap by .42956. The frozen bias swaps show P4 already learned some frequency information, so adding the full prior double-counts it. Conditional bigram ratios give the strongest concrete text improvement, explaining .781916 BPB of the gap under that particular intervention (32.0%). The standalone prior is even better on this slice, regardless of P4's high rank. Use training-only count smoothing (16 unigram pseudocounts per previous-byte row); the full table is a diagnostic reference with extra storage.

(b) **Suffix conditioning.** `experiment.hpp:83-100,503-521` starts with 56 observed bytes, then scores j=56..63 and marks its true byte observed. AR's shifted lookup and causal attention ignore future true bytes. Both receive the same prior suffix bytes at every conditional score. Direct protocol discrepancy is exactly **0 BPB**. The one-pass counterfactual costs .736648 BPB. In contrast, the random hole panel performs one masked inference for Tidepool but causal greedy fill for AR (534-546), and live suffix sampling reuses one Tidepool state while MDLM/AR re-infer after each sampled byte (605-630). These distinct decoding policies can contribute to UTF-8 and accuracy failures. For true probabilities, independent suffix marginal coding exceeds chain coding by conditional total correlation divided by 8, which is nonnegative. Duplicated fair bits incur 1 extra bit per two-byte block. This does not apply to the measured teacher-forced gap. AR can compute teacher-forced logits for all suffix bytes in one pass, while Tidepool currently recomputes six scans eight times. Training throughput is distinct from this inference cost.

(c) **Noise and schedule.** `experiment.hpp:44-63` uses time=1 for seven of eight original lanes, .875 for the eighth; P2 complements reuse ordinal and noise. At .875 the initial hidden state contains true-code coefficient cos(7pi/16)=.195090322 with signal power .038060234 before normalization, alongside Gaussian noise of expected power .961939766. At time=1 the hidden state is label-independent uniform sphere noise. The four-draw Jensen gain is .142287 BPB relative to mean draw loss, at four times the forward work. Constant hidden init recovers .155517 BPB with one draw and avoids RNG variation, though it is a distribution shift. These quantify frozen sensitivity. Retraining a denoising schedule is a separate experiment. Conditional context, noise, temperature and frame interact, leaving the remaining quality gap unidentified.

(d) The G6 anchor changes only hidden visual initialization and readout, but shares all trainable weights with text. P3_fixed to P4's -.201581 BPB includes changed optimization history and certificate cost. The direct frozen text-path effect of toggling only the image anchor is zero by modality branching. Its retraining effect on BPB cannot be isolated from this pilot.

**T3. Inversion.** Infer a contextual probability distribution first, then use the sphere for refinement and bounded transport. Replace the assumption that every site's semantic output distribution is fully specified by an unbiased dot product with a fixed frame. A previous-byte conditional prior and a learned low-rank correction can retain the fast Walsh transform. Separate schedule-conditioning from noise strength, and assign prefix tasks the same deployment conditioning as their training null.

**T4. Scope of true obstruction.** Arbitrary full-support 256-class distributions have 255 quotient DOF, compared with 63 for the fixed-gain sphere. A generic 64-wide learned head is also rank-limited, but can learn a different subspace and prior. The deterministic-label CE minimum at z=C_y is log2(exp(16)+exp(-16)+126+64 exp(2)+64 exp(-2))-16/log(2) = .000098636557 BPB. By symmetry the CE gradient there is a negative multiple of C_y, so the supporting hyperplane proves optimality on the ball. The head can represent sharp deterministic predictions. A rank argument cannot imply a 2.44 BPB lower bound here. Shannon's conditional entropy bound applies to the true prefix distribution of every predictor sharing that information. Expected cross-entropy of a matched AR predictor upper-bounds that conditional entropy. Its empirical 2.436 BPB provides a benchmark, with population entropy and causal training attribution still unknown. **FALSE_BEDROCK_SUSPECT**, with exact narrow fixed-frame restrictions and empirical evidence for a contextual-prior intervention.

## 3. G4 | quantization

**SOP-25 mismatch.** All 16 arms passed native/expanded W4 arithmetic parity. P4 KL=.007355832186 vs absolute .030 and relative .004727340294. Needed reduction .002628491892 (35.7334%). W4 BPB improves .004613536, both accuracy losses and live degradation pass. AR KL=.019499351215, MDLM=.001727340294. Relative comparator is min(AR,MDLM)+.003, hence MDLM binds.

**T1. Why?** `quant.hpp:4-48` rounds each 32-weight row-group to signed [-7,7] with FP16 max-abs scale. The payload is 98,304 nibbles + 3,072 half scales + 384 FP32 scalars = 56,832 bytes. Both native and expanded use the identical decoded values. `experiment.hpp:772-789,1037-1053` calculates mean D_KL(p_FP32 || p_W4) on the same teacher-forced prefixes, including each model's own gain. This compares distributions, independent of true label, and does not normalize sensitivity by entropy or utility. MDLM, with 5.50104 BPB, is the binding KL comparator. Its smaller KL is a measurement, with no proven causal attribution to flatness. Shared six-scan weights introduce correlated quantization perturbations; fixed-frame logits amplify state error by up to 16||delta z|| per class. No packing or baseline code bug was demonstrated.

**T2.** For d=l_W4-l_FP32, D_KL=log E_p exp(d)-E_p d, bounded above by (max(d)-min(d))²/8. Uniform shifts cancel. The frozen gain test on both branches gives:

| Gain multiplier | KL | FP32 BPB |
|---|---:|---:|
| 1 | .007355832186 | 4.878688703 |
| .8 | .004901865714 | n/a |
| .75 | .004336555222 | 5.159406928 |
| .75 + same train log-unigram bias | .003686759671 | 5.063328061 |

The .75 gain reduces KL by 41.05%, clearing the cutoff by .000390785072, while losing .280718225 BPB. It cannot be promoted independently of G2. This is a same-weight falsifier of an unavoidable W4 KL floor.

**T3.** Optimize quantized predictive residuals in the logit quotient and train the FP32 teacher for small changes along quantizer directions. Match mask and gain schedule, retain native packing, apply train-only simulated W4 plus FP32-vs-W4 KL consistency, then evaluate frozen true W4. Do not use a weakened relative comparator to claim G4. An affine prior independent of scan changes that distribution's sensitivity, requiring rechecked G2/G5.

**T4.** W4 represents some FP32 matrices exactly (for instance multiples of exactly representable power-of-two scales). For identical logits, D_KL=0. The explicit frozen gain counterexample proves the specific KL clause is parametrization-sensitive. The joint quality/quantization frontier remains open, with no irreducible ceiling certified. **FALSE_BEDROCK_SUSPECT.**

## 4. G5 | certificates, exit scheduling and useful compute

**SOP-25 mismatch.** P4 exits 7 windows at scan 2, 1,017 at scan 3. Only 59/1,024 early windows certified vs 512 required, zero certified scan-2 easy vs 64, easy/hard depths 2.986328125/3.0 vs required gap .5. Need +121 easy scan-2 windows, +453 certified early windows at unchanged early denominator, +.486328125 depth separation. Adaptive CE 4.846158531 vs reverse 4.843118484 at 3,065 scans, deficit .008040047 against the .005 improvement criterion. Zero certified flips and bound violations passed, but 1,943 hidden-site predictions changed before full depth.

**T1. Why?** `model.hpp:270-314` sets c_next from actual motion, Q=.5+.47 smoothstep(clamp((delta2-.35)/.15,0,1)); late motion decays and the latch exits iff global R<=.32 at scan 2..5. The latch never tests semantic margin or task ambiguity. Per-site tail = recursively outward-rounded sum of Q times previous upper step + 2^-18. A small motion can be a stable wrong state. `certificate.hpp:7-39` then separately checks all nonredundant ties using pair-specific distances (8 sqrt(7), 16 sqrt(2), 24, 32), a shell-aware spherical tie chord and 1+2^-17 safety multiplier. At fixed positive gain the pair geometry is exact. The P4 legacy replay changed only that proof and certified 31 vs 59, with identical depths and flips. The P3_gain path fails closed on early certs because its terminal proposal norm can be zero, making every logit zero. Mere logit scaling with fixed positive gain cancels out of the ideal tie radius.

**T2.** Replayed the same 1,024 frozen trajectories at every scan using actual intermediate states, exact source pair checks and recomputed tails. Zero prefix bound violations and certified flips at every depth.

| Scan | Easy cert /512 | Hard cert /512 | Easy latch /512 | Hard latch /512 |
|---|---:|---:|---:|---:|
| 2 | 0 | 0 | 7 | 0 |
| 3 | 61 | 0 | 512 | 512 |
| 4 | 350 | 0 | 512 | 512 |
| 5 | 497 | 7 | 512 | 512 |
| 6 | 512 | 512 | 512 | 512 |

With the actual endpoint distance substituted as a hindsight radius, easy scan-2 cert capacity is 72/512, rising to 327 at scan 3. Hard scan-4 capacity is 1/512. The oracle is diagnostic only. Window cert requires *every* hidden site, producing an inherent conjunction burden on the 32-site hard panel. A fixed easy=2/hard=4 schedule on these trajectories uses 3,072 scans, equal to its own reversed assignment. It yields CE 4.845718632 vs reverse 4.854831565, a .009112934 advantage exceeding the required .005. Depth separation is 2, saving 50%, all 512 easy windows exit at scan 2, yet no windows certify at these depths. This isolates the compute-allocation clause from the margin failure and shows that moving the latch alone cannot pass G5 on frozen weights.

**T3.** Exit when the predicted decision has a sufficient future-invariance margin and an acceptable error risk, plus a budget for unresolved sites. Train scan-2 and scan-4 CE and a margin-versus-tail penalty on easy and hard masks. For chord radius R<=sqrt(2), the unrounded central-plane condition is g > L R sqrt(1-R²/4). Use the existing outward-rounded certificate for deployment. A learned, scan-independent bias changes tie planes to affine planes. The generic Lipschitz test g>||w_a-w_b||R still holds for fixed biases. If the prior changes with scans, add an explicit bound on its change. Do not declare a site certified by forcing all subsequent updates to zero and comparing it to that altered endpoint. Use an independently computed six-scan reference.

**T4.** For the current trajectories and certificate, 0 easy windows certify at depth 2, proving the impossibility of satisfying the scan-2 certificate clause via scheduler-only changes. This is conditional on the frozen state and current tail. At a codeword with a .1 tail the original fixed-gain certificate passes, as also recorded by the source self-test. Spherical geometry imposes no universal positive minimum tail or zero margin. More informative context and a better early proposal can satisfy the margin condition without violating endpoint safety. **FALSE_BEDROCK_SUSPECT**, with a genuine frozen-trajectory obstruction requiring a state or proof change.

## 5. G6 | anchor residual

**SOP-25 mismatch.** P4 random MSE=.032668555892, nearest=.018451948207, cutoff=.018082909243. Gap=.014585646649 to gate, 77.05% worse than nearest. The anchor improved the P3_fixed random MSE by .0437128 and preserved observed sites, but never justified its own residual.

**T1. Why did the anchor lose?** `model.hpp:82-119,503-519` initializes at the nearest observed code, breaking Manhattan ties by minimum raster index. At every hidden pixel, with n the nearest value, y true pixel and u=z0/hypot(z0,z1),

  yhat = n + alpha(u-n), alpha=1/8.

A flagged near-zero circle projection returns n. The clamp is inactive for interior convex combinations. Initial residual is zero up to rounding, yet six shared scans rotate the state. The loss derivative wrt u is 2 alpha (yhat-y)/64 under paired supervision, eightfold attenuation relative to unanchored direct circle MSE at equal residual error. Its derivatives wrt z0 and z1 include rho^-3 and may still spike when projected radius rho is small. Seven text canvases vs one image canvas per wave give the visual objective 1/8 of total canvas allocation. Anchor gradient competes in the same row-normalized optimizer. Neither an identity residual gate nor a training constraint guarantees improvement.

**T2. Exact empirical quadratic.** On the original 4,096 random holes, let A=E[(n-y)(u-n)], B=E[(u-n)^2]. M(alpha)=M(0)+2 alpha A+alpha² B. Recomputed with FP64 circle decode and the original masks:

- A=-.010272571037548438 and B=1.0742240284284608. The cross term is -.002568142759 and residual energy is +.016784750444. Their sum is +.014216607685, exactly the excess MSE to rounding. Fixed gain would need A<=-.068615157633 at this B to meet G6.
- The best frozen scalar gain is .009562782777 (validation oracle), giving MSE .018353713842. Even the best scalar is above the cutoff. A train-only closed-form scalar .011014607494 gives validation MSE .018355978086 before any clipping. Zero residual gives .018451948207, missing by .000369038964. Neither alone passes.
- The achievable interval [(7n-1)/8,(7n+1)/8] yields a target-aware clipping oracle MSE .006159340377. Consequently the 1/8 range is insufficient for some individual targets but does not force aggregate failure.
- An observation-only mean of *all* equally nearest pixels gives **.008894840292 random and .015979328726 central MSE**. Inverse-distance fourth-power average yields .008981961739/.014206122740. Both use identical frozen masks. Mean-ties cuts random MSE 51.7946% vs nearest and 72.7725% vs P4. No fitted model, target leakage or extra trainable weights. This is the matched geometric null that the learned residual must beat next.

**T3.** Make the minimum-risk observed anchor the default and train the network on the remaining innovation, using a separate zero-initialized signed residual gate and explicit conditional improvement loss. Normalize image and text gradient contributions using measured tangent-gradient norms, with a frozen mixing weight ablation. Sphere state, clean codec and observed-site clamp can be retained. A deterministic mean-ties plus zero residual readout is an immediate geometric repair with known MSE. The learned residual must improve it in order to earn its compute.

**T4.** Under squared error, E[Y|observations] is the Bayes estimator. Its irreducible risk is E[Var(Y|observations)], unknown for the source. The observation-only mean-ties rule is an explicit constructive counterexample to the claim that the G6 threshold is impossible on these masks. The exact residual quadratic identifies a parametrization defect plus a learned residual quality problem. G6 full rerun still needs flag, drift and modality checks. **FALSE_BEDROCK_SUSPECT.**

## 6. Future-back inversion and ranked v2.1 surgery

Standing inside the solved spherical system, the absurd default is **equating the current unit-sphere state with the final predictive output for every modality and every scan**. A symmetric decoder, an uncalibrated motion latch, a fixed image residual weight and uniform objective allocation all presume that geometric state quality is already decision quality. Peel again. A sphere is a transport/representation constraint. A categorical distribution, an exit decision and a pixel innovation have different risk geometries. Couple them through explicitly bounded readouts, task-conditioned priors and early supervision. Keep six-scan spherical C++20 dynamics, packed AVX-512/W4 and rank-lift checks.

The following ordered experiments have exact frozen-change predictions where measured. New trained-model effects are hypotheses with numerical kill gates, since the pilot cannot identify them. Freeze choices on training-only masks, compare at matched update/exposure and charged compute, and track the original locked thresholds.

| Rank | Surgical intervention and matched null | Quantitative prediction or falsifier |
|---|---|---|
| 1 | Context prior and readout: add the immediate previous-byte log-odds correction when that byte is observed, otherwise use an available-context prior, then compress/reallocate a small learned conditional head while retaining FWHT. Train it as a residual around the prior. Compare full-table diagnostic, compact head, unigram-only and shuffled-context nulls. | Full-table frozen correction gives 4.096772364 BPB (-.781916339). Compact variant first kill at BPB >4.378688703 (less than .5 gain); final G2 <=2.686014471 (AR parity goal <=2.436014471), Acc16 >=.486113281, Acc32 >=.356291504, invalid <=.11375. Recompute controls in the locked run. |
| 2 | Equal-nearest mean anchor, zero residual first, then a separately weighted trainable innovation. Compare original nearest, mean-ties, zero residual and fitted residual on identical masks. | Exact zero-residual mean-ties predicts random MSE .008894840292, central .015979328726. Original G6 cutoff <=.018082909243. Kill learned residual if it cannot beat mean-ties by 2% (random <=.008716943486), or introduces flags, observed drift or text-logit changes in modality replay. |
| 3 | Deterministic hidden-mask initialization for prefix training, matched noisy initialization and four-draw ensemble only as a diagnostic. Keep random diffusion for inpainting, train revealed-prefix tasks and test conditional live updating with a UTF-8 finite-state viability mask. | Constant-init frozen delta -.155517217 BPB. Kill deterministic prefix branch if paired BPB fails to improve .10 with comparable work. A valid UTF-8 mask conditioned on correct entry/exit states guarantees zero invalid samples if feasible, but must preserve distinct-2 >=.86203125 and quality. Charge sequential re-inference and any constraint computation. |
| 4 | Early CE/margin supervision and task/difficulty-adaptive Q/latch. Compare fixed depths and reverse schedule on identical scan count. Test same proof under new head. | Easy2/hard4 frozen schedule yields -.009112934 CE vs reverse but zero certs. Kill if easy2 <128, certified easy2 <64, early certified fraction <.5, hard-easy <.5, savings <25%, speedup <1.10, certified accuracy <.5, any certified flip/bound violation, early/full accuracy loss >.01 or CE loss >.05, or adaptive CE advantage <.005. |
| 5 | W4-aware forward and quotient KL regularization, temperature frozen from training only. Compare unquantized training, raw W4 and equal-temperature W4. | .75 gain predicts .004336555222 KL with +.280718225 BPB; this kills gain-only as a joint fix. Require KL <=.004727340294, positive W4 BPB increase <=.01 at current controls, accuracy loss <=.01, full G2 quality and payload exactly 56,832 B. |
| 6 | Optimizer and supervision isolation: 1x/.95 vs 1x/.99; smaller spherical step and non-restarting warmup controls. Replace all-complement overhead for prefix tasks by a matched sampled-target estimator, testing rank and gradient balance. | P2_1_99_only 4.821880764 is a descriptive .289115 improvement over its .95 counterpart but PR=7.509 fails 8. Kill any variant violating G3 minima or G1 overhead <15%, overhead <1.97 ms, or speed <=AR for the stated v2.1 goal. At unchanged work the current faster-than-AR margin permits only 1.15198% additional training time. |

Maintain parameter and payload parity by reallocating existing packed slots for any learned conditional side head and accounting for prior storage and decoding overhead. The full bigram prior is an exploratory null with extra memory, so its BPB gain cannot be credited to the locked budget. Measure train-only adjacent-byte ratio, fixed-frame bias, mask initialization and controller changes separately, then test their pairwise seams. For G4/G5, changing output temperature or bias changes margins and certificate proof assumptions. For G6/G2, shared optimization can trade text quality against visual gain. Freeze the surviving combination before the 220-second run.

## 7. Stop boundary and reproducibility

The four failed gates survive the four-test sieve as engineering candidates with explicitly bounded restrictions. The exact fixed-frame span and antipodal identities, conditional total correlation identity, quantizer quotient identity, frozen certificate limits and residual quadratic are portable mathematical constraints. The complete v2.1 joint solution remains empirically unverified. A read-only pilot cannot establish an irreducible wall or exact additive attribution of the 2.442674232 BPB gap. The next falsifiable investigation is the ranked matched-null sequence above. No new training or source edits were performed.

Inputs: `REPORT_W21_LPI239_TIDEPOOL_V20_PILOT.md`, `STAGE3B_TIDEPOOL_RECEIPT_S23901_V20_PILOT.json`, original R3 files, all arm artifacts and Tidepool C++20 source. Receipt SHA-256 `0fc81500ee8756b757ee659adbdc3e0bfe16c07d2700caeeeccfcd8317a5dfff`. Verification: `diagnose_tidepool_v20_peel.py` compiles a temporary read-only inference probe against the frozen headers, independently recomputes every recorded clause verdict and key numerical gate metrics plus the specified counterfactuals, checks exact integer frame identities, and checks all intermediate replay certificates. No bare asserts. R4 modes `-I -B`, `-I -O -B`, `-I -B -W error` each exit 0, stdout byte-identical SHA-256 `e0e5c99a0ed198b603ca952fde747b767864311341f415df1404b2bae82209e9`. The verifier itself has SHA-256 `bcf497db55ddd1d870944bc12b9ddb0e5ae9d2c1609838f94e448dc0acedc4b3`. Frozen evaluation scores are reproducible arithmetic. Multi-seed confidence intervals and v2.1 performance remain unmeasured. The report hash in the receipt seals the proposed prospective kill gates; the frozen diagnostics are retrospective.
