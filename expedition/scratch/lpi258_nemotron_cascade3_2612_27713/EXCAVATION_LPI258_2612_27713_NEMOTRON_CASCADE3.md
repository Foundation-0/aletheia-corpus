# LPI-258 Zero-Skim Excavation and Priority-1 Model Architecture / Quantization Blueprint

Target paper: arXiv:2612.27713 (REINFORCE-K)
Target model: nvidia/Nemotron-Labs-Cascade-3-30B-A3B (#1 top priority)
Date: 2026-12-21. All artifacts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3_2612_27713/`.
Weights downloaded: ZERO. Metadata only (README, config, index, HF API JSON, paper text, public repos).

---

## Part 1: Full Zero-Skim Excavation of arXiv:2612.27713

### 1.1 Bibliographic identity

- Title: REINFORCE-K: Stable Asynchronous RL with KL-Regularized Importance Sampling
- Authors: Jian Hu, Yifan Zhang, Binfeng Xu, Hao Zhang, Linglin Jing, Shaokun Zhang, Yunheng Zou, Huiying Li, Jan Kautz, Yi Dong (all NVIDIA; contact jianh@nvidia.com, yidong@nvidia.com)
- Submitted 17 Dec 2026; cs.LG, cs.AI, cs.CL. AlphaXiv rank #14 in December 2026, 91 saves.
- Source discrepancy noticed during excavation: the arXiv ABS page abstract says "a forward-KL penalty", while the PDF (v1) says "a reverse-KL penalty" consistently in the abstract, Section 3, and everywhere else. The PDF is authoritative; the penalty is D_KL(pi_theta || mu), the reverse KL of the learner from the rollout policy. The earlier 24-portal batch 1-line note ("reverse-KL log-ratio variance bound") matches the PDF.
- Linked code (from AlphaXiv page): github.com/NVIDIA-NeMo/labs-molt (Apache-2.0, ~9.2K LOC RL code, 1440 stars at fetch time). Author thread: x.com/hijkzzz/status/2133367417032397272. Mirror: openresearch.sh/abs/2612.27713.

### 1.2 Exact problem statement

Asynchronous RL overlaps rollout generation with policy optimization. The rollout engine and the learner assign different probabilities to the same token for two reasons (Eq. 2):

    log w = log(pi_k / mu_v) = log(pi_k / pi_v)  +  log(pi_v / mu_v)
                                 weight lag          kernel mismatch

- Weight lag: the engine generated the rollout with older weights.
- Kernel mismatch: engine and trainer compute the same network with different low-level GPU kernels (matmul, attention, normalization) and their floating-point results differ even at identical weights. Present even at lag zero.

Common corrections (PPO/GRPO clipping, token caps TIS, token masks IcePop, sample masks FlashREINFORCE, score centering) buy stability by giving up exactness. Trainer-inference invariance (TII, REINFORCE Zero) keeps importance sampling (IS) exact by engineering kernel mismatch away, which is hard even with a coding agent and leaves weight lag untouched. Uncorrected training collapses.

Importance sampling is exact at every token: with w = p/q (learner probability over engine probability at a token), E_q[w f] = E_p[f] for any f, so E_q[w A s] = g* (the per-token REINFORCE target), E_q[w s] = 0, E_q[w] = 1 (Eq. 4). Its weakness is variance: Var_q(w) = E_q[(w-1)^2] = chi^2(p||q) (Eq. 5), zero only when p = q and with no upper limit. Paper example: p = (0.9, 0.1), q = (0.99, 0.01) gives the second token weight 10, supplying 0.81 of a total variance of 0.82 (exact values verified: contribution 81/100, total 99/121).

### 1.3 The method (Section 3, verbatim structure)

REINFORCE-K keeps unclipped IS and adds ONE loss term, a reverse-KL penalty (Eq. 6):

    L(theta) = - E_mu[ A w(theta) ]  +  beta * D_KL(pi_theta || mu)
                  unclipped IS            reverse-KL penalty

The reference mu is the engine that wrote the batch (it moves forward when engines receive new weights), so the penalty limits how far the learner runs ahead of its rollouts, not how far it travels over training.

KL estimate on sampled tokens only, no vocabulary sum (Eq. 7):

    D_KL(pi_theta || mu)  ~=  E_mu[ (1/2) (log w)^2 ]

Valid up to terms of third order in log w (Schulman 2020 k2 estimator); to this order the KL is the same in both directions. The estimate is nonnegative on every token, and its gradient (log w) s grows only logarithmically in the ratio, while a variance penalty (w-1)^2 has gradient growing as w^2: the penalty adds no large weights of its own.

Batch loss (Eq. 8), for B responses with T_i tokens each, N = sum T_i:

    L_hat = - (1/B) sum_i (1/T_i) sum_t A_i w_it  +  (beta/N) sum_{i,t} (1/2)(log w_it)^2

Reward term is seq-mean-token-mean; penalty is token-mean over all tokens. Per-token update direction (Eq. 9): -(A_i w_it / (B T_i)) score - (beta/N)(log w_it) score. Advantage is group-mean (DR-GRPO style): A_i = R_i - mean of the G responses to the same prompt. Algorithm 1 is ten lines of PyTorch; default beta = 1e-3. No mismatch mask, no reference model, no extra forward pass, no kernel port.

Production confirmation in labs-molt (fetched): examples/scripts/quick_start/rl_reinforce_k_r1d_1p5b.sh composes the method from framework flags: --train.force_on_policy (PPO ratio forced to 1, plain REINFORCE gradient), --algo.advantage.is_correction_level token (IS weight pi/mu against vLLM behavior logprobs), --algo.advantage.is_correction_threshold inf (unclipped, never masked), --algo.kl.use_loss --algo.kl.ref rollout (reverse-KL penalty to the rollout policy), --algo.kl.estimator k2 --algo.kl.init_coef 1e-3 (beta * (log pi/mu)^2 / 2, token mean), --actor.loss_agg_mode seq-mean-token-mean, --algo.advantage.estimator dr_grpo.

### 1.4 Theorem 1 (Section 3.2) and proof (Appendix A), verbatim

Theorem 1 (the penalty bounds the variance of IS). Suppose the ratio of every token at a history lies in the band [e^-c, e^c] for some c > 0, and let kappa(x) = (e^x - 1)/x (kappa(0) = 1). Then with eps^2 = E_q[(log w)^2] (Eq. 10):

    kappa(-c)^2 eps^2  <=  Var_q(w)  <=  kappa(c)^2 eps^2        (Eq. 11)

If moreover |A| <= A_max and ||s|| <= s_max, the IS update w A s (mean g*) satisfies:

    Var_q(w A s) = E_p[ w ||A s||^2 ] - ||g*||^2  <=  A_max^2 s_max^2 ( 1 + kappa(c)^2 eps^2 )   (Eq. 12)

Proof (App. A), four steps:
1. kappa(x) = integral_0^1 e^(lambda x) dlambda, so e^x - 1 = kappa(x) x for every x; kappa is positive and increasing.
2. Per token, with x = log w in [-c, c]: w - 1 = e^x - 1 = kappa(x) x, and kappa(-c) <= kappa(x) <= kappa(c), hence kappa(-c)^2 (log w)^2 <= (w-1)^2 <= kappa(c)^2 (log w)^2.
3. Average over tokens. E_q[w] = 1 so Var_q(w) = E_q[(w-1)^2]; taking E_q of step 2 gives Eq. 11 (the right inequality uses only x <= c). Likewise (w-1)^2 <= psi(c) (w - 1 - log w) for w <= e^c with psi(c) = (e^c - 1)^2 / (e^c - 1 - c); the ratio of the two sides tends to 2 as w -> 1 and increases with w, its derivative having the sign of (w-1) phi(w-1) where phi(z) = 2(z - log(1+z)) - z^2/(1+z), phi(0) = 0, phi'(z) = z^2/(1+z)^2 >= 0. Taking E_q with E_q[w-1] = 0 gives Var_q(w) <= psi(c) D_KL(q||p).
4. The update: Var_q(w A s) = E_q||w A s - g*||^2 = E_q||w A s||^2 - ||g*||^2. Since q w = p, E_q[w^2 f] = E_p[w f]; with f = ||A s||^2 the first term becomes E_p[w ||A s||^2] (the equality in Eq. 12). Then f <= A_max^2 s_max^2 and E_p[w] = E_q[w^2] = 1 + Var_q(w) give the bound; -||g*||^2 <= 0 is dropped. Without mismatch (w = 1) the bound is A_max^2 s_max^2, the on-policy REINFORCE bound.

Constants and concrete values stated in the paper:
- The Eq. 11 constants tend to 1 as c -> 0; for ratios between 1/2 and 2 they are 0.52 and 2.08.
- psi = 3.26 for weights up to 2; psi = 104 for weights up to 100.
- In the main run the approximate KL (mean of -log w) is near 5.3e-4: the variance bound of the IS update is within 0.2% of the on-policy one for ratios up to 2 (1.002 V0) and within 6% up to 100 (1.06 V0), while IS alone allows 100x (Tab. 1).
- Three remarks: (i) the Eq. 12 equality shows the IS update second moment is on-policy REINFORCE with every token counted once more by its ratio, so variance is at most (1 + Var_q(w)) times the on-policy bound; (ii) within the band Var_q(w) is the penalty up to a constant factor in both directions; (iii) the penalty makes leaving the band rare: tokens with w <= e^c add at most kappa(c)^2 eps^2 to Var_q(w), and the engine samples a token outside the band with probability at most eps^2 / c^2.
- Paper example: p = (0.5, 0.5), q = (0.6, 0.4) gives eps^2 = 0.040 and Var_q(w) = 0.042 (exact: Var = 1/24).

### 1.5 Correction taxonomy (Section 4, Table 1, Appendix B), verbatim bias/variance ledger

Against the per-token target g* = E_p[A s] = Cov_p(A, s) (Eq. 3) and the on-policy bound V0 = A_max^2 s_max^2:

- Token cap (TIS): update m w A s with m = min(1, C/w). Bias -E_p[(1-m) A s]. Variance <= C V0 (C = 2 in their runs).
- Token mask (IcePop): m in {0,1}. Same bias form. Variance <= C V0 (C = 5). Adds a score drift: E_q[m w A s] = E_p[m A s] = Cov_p(A, m s) + E_p[A] E_p[m s] (Eq. 13); the second term pushes probability into or out of the kept set S as a whole (E_p[m s] = sum_{a in S} grad p(a) = grad p(S)), in proportion to the average advantage E_p[A] at that history, whether or not individual tokens were good. Centering the advantage across responses does not remove it.
- Sample mask (FlashREINFORCE): drops whole responses whose mismatch exceeds a threshold. Bias E_M[w A s] - g* (the kept tokens no longer follow q). Low variance on what is kept.
- Score centering: g_SC = E_q[A (s - E_q[s])] = Cov_q(A, s) = g* + sum_a (q-p)(a) (A(a) - E_q[A]) s(a) (Eq. 14). Bias Cov_q(A,s) - Cov_p(A,s), first order in the mismatch. Variance <= V0 (keeps the on-policy bound). Needs the engine's 32 most likely tokens. Additive correction: cannot turn an average under q into one under p.
- Unclipped IS: bias 0. Variance <= (1 + chi^2(p||q)) V0 with no upper limit (100 V0 when the largest weight is 100; a single token a with A(a)s(a) != 0 adds p(a)^2 ||A(a)s(a)||^2 / q(a), unbounded as q(a) -> 0).
- IS + TII: bias 0. Removes only the kernel term of Eq. 2; variance low at small lag, high at very large lag (e.g., 1024).
- REINFORCE-K: bias 0 (reward update is unclipped IS). Variance <= (1 + psi(c) D_KL(q||p)) V0 when no weight exceeds e^c; in the main run 1.002 V0 (weights up to 2) and 1.06 V0 (up to 100).

All methods leave the sequence-level gap (histories distributed by the rollout, not the learner) uncorrected; it is bounded in terms of the divergence REINFORCE-K penalizes (trust-region analysis, Kakade and Langford 2002; Schulman et al. 2015).

TII limits (Section 4.3): it is an engineering project (attention, normalization, matmul, expert routing each ported, verified, tuned in both systems, again on every architecture or engine change), and it leaves weight lag to IS with nothing limiting it as rollouts become staler.

Earlier KL penalties (Section 4.4): PPO's KL-penalized variant penalizes a KL from probabilities the trainer recomputes; REINFORCE-K penalizes the KL from the probabilities the engine recorded, so it also acts on kernel mismatch. New here: the pairing with unclipped IS (the estimator whose variance it penalizes), the proof that for bounded ratios it bounds the weight variance (Thm. 1), and the evidence that with it alone IS on standard kernels matches IS with TII.

### 1.6 Empirical results (Section 5, Tables 2-3, Figures 1-6)

Setup: vLLM rollout engines; two tasks; deliberately large learning rates to stress stability.

Agent task (long-horizon tool-calling in real software environments, skill2env-lite: 1,496 tasks with built image, 65,536-token context, 40-60 turns per episode, 16 prompts x 8 rollouts, policy lag 2; eval on 83 TBLite tasks x 5 attempts, solved@1):
- Models: Qwen3.5-35B-A3B (MoE) and Qwen3.5-9B (dense, weaker).
- 35B MoE best checkpoints: REINFORCE-K 62.2% solved@1 at step 300 (+14.7 over base 47.5), vs seq mask +13.0 (60.5), SC + reverse KL +11.5 (59.0), score centering +9.1 (56.6). Mean verifier reward same order: 0.666 (RK) vs 0.651 (seq mask), 0.632 (SC+KL), 0.609 (SC), 0.512 (base).
- 9B dense (unstable task): seq mask KL takes off and per-step reward falls to zero within ten steps; score centering stalls (reward peaks 0.55, falls to 0.47 by step 110); SC + reverse KL keeps KL low for 63 steps until a single large-gradient update ends the run (reward near 0.39; it is the IS term that learns); REINFORCE-K holds KL flat over the whole 178-step run while reward rises 0.43 to peak 0.61; its step-100 checkpoint solves 5.6 points more held-out tasks than base (33.0% to 38.6%).

Reasoning task (DeepSeek-R1-Distill-Qwen-1.5B on sail/Sanity-Test-R1D-1.5B, 1,460 MATH problems; 32 prompts x 8 = 256 rollouts per update; AdamW peak lr 3e-6 deliberately large (1e-6 gives better accuracy), cosine to 3e-7, wd 0.01; temperature 1.0, up to 8,192 new tokens; policy lag 2, also 16 and 64; eval pass@1 over 16 samples, temperature 0.6, top-p 0.95 on MATH-500, AMC23, OlympiadBench, Minerva, AIME 2025 (1,516 problems) plus AIME 2026):
- Table 2 (best checkpoints): IS alone: approximate KL runs away after step 1,000 (617e-4). TIS (cap 2): collapses at step 821 (KL 86,000e-4). IcePop (mask outside [0.5, 5]): collapses at step 1,586. Score centering: KL 4e-4, 1,858 steps to reward 0.95, best ckpt step 5,000, held-out 56.2%, AIME 29.1. IS + seq mask (drop response when rollout-learner KL > 0.05): KL 135e-4, 1,781 steps, ckpt 2,000, 55.8%, 26.9. IS + TII: KL 3e-4, 1,529 steps, ckpt 8,000, 56.6%, 27.1. REINFORCE-K (beta 1e-3, standard kernels): KL 3e-4, 1,524 steps (fastest), best ckpt step 2,000, held-out 56.8%, AIME 29.2 (best overall).
- Seq mask degrades: its KL grows to 40-70x REINFORCE-K (Fig. 1a); at step 8,000 it is 6.2 points below RK on held-out and 6.1 on AIME.
- Larger lag: at lag 16 (standard kernels) the seq mask KL settles 25-40x above RK, which stays below 1e-3. At lag 64 with TII, IS + TII drifts to 2-7x the penalty run after step 2,000; adding the penalty keeps KL flat at 5-7e-4 at no held-out accuracy cost (55.8-56.9% with, 55.4-56.5% without).
- KL peaks (Fig. 6, in units of the median under IS + TII): TIS 44,000x, IcePop 1,400x, seq mask 580x, REINFORCE-K 3.5x, IS + TII 4.7x.
- REINFORCE-K matches TII (Section 5.5): held-out 56.8% vs 56.6%, AIME 29.2% vs 27.1%, rollout-learner KL 3e-4 in both at step 5,000, on standard kernels with no kernel port.

Measurement definitions (App. C): approximate KL = mean of -log w on trained tokens. Rollout-learner KL = mean Bernoulli KL d_Bern(mu_t, pi_t) = mu log(mu/pi) + (1-mu) log((1-mu)/(1-pi)) per token, then per response, then over responses; reducing a next-token distribution to {sampled token, any other} can only lower a KL, so it lower-bounds the per-token D_KL(mu||pi). The seq mask thresholds the per-response mean of the same quantity.

Limitations (Section 6): the penalty is a soft constraint; every step also pulls toward the rollout policy, and too large a beta slows learning. beta = 1e-3 served both tasks and all three models (1.5B to 35B) with no observed cost; adapting beta during training is left to future work.

Failure modes observed (explicit): IS alone diverges (KL grows >100x after step 1,000, reward falls to 0.80); token cap collapses at step 821; token mask collapses at step 1,586 with partial recovery; sample mask loses stability and accuracy after ~2,000 steps; score centering is stable but slower (22% more steps to reward 0.95) and stalls on the weak 9B model; TII alone drifts at lag 64.

### 1.7 Bare operators (labels stripped, Law 5 Stage A form)

- w = p/q per token; log w splits into two additive terms (weight lag + kernel mismatch).
- Change of measure: E_q[w f] = E_p[f]; E_q[w] = 1; E_q[w s] = 0 when E_p[s] = 0.
- Var_q(w) = E_q[(w-1)^2] = E_q[w^2] - 1 = chi^2(p||q); unbounded above.
- kappa(x) = (e^x - 1)/x = int_0^1 e^(lambda x) dlambda; positive, increasing, kappa(0) = 1.
- Band [e^-c, e^c]: kappa(-c)^2 eps^2 <= Var_q(w) <= kappa(c)^2 eps^2, eps^2 = E_q[(log w)^2].
- Per token: w - 1 = kappa(log w) log w; (w-1)^2 <= psi(c)(w - 1 - log w) for w <= e^c, psi(c) = (e^c-1)^2/(e^c-1-c).
- Var_q(w A s) = E_p[w ||A s||^2] - ||g*||^2 <= A_max^2 s_max^2 (1 + kappa(c)^2 eps^2).
- KL estimator: D_KL(p||q) ~= (1/2) E_q[(log w)^2] to third order (k2); penalty gradient per token (beta/N)(log w) s, logarithmic growth.
- P_q(out-of-band token) <= eps^2 / c^2 (Markov on (log w)^2).
- Masked IS: E_q[m w A s] = Cov_p(A, m s) + E_p[A] E_p[m s] (score drift term).
- Score centering bias: sum_a (q-p)(a)(A(a) - E_q[A]) s(a).
- Bernoulli KL lower bound: d_Bern(mu, pi) <= D_KL(mu||pi) (data processing).
- lemma phi(z) = 2(z - log(1+z)) - z^2/(1+z) >= 0 for z >= 0, phi(0) = 0, phi'(z) = z^2/(1+z)^2.

### 1.8 SOP-19 portal interposition result (7 pillars)

Command run: python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "arXiv:2612.27713" --file portal_input_text.txt --json (output saved to portal_interpose_output.json). Result: 6/7 pillars hit, RAG archive available, 8 RAG hits surfaced.

- verification_swarm (score 4): reward_hacking_robustness_stability (kl penalty, long-horizon, reinforcement learning), eval_governance_efficiency (verifier). Archive nodes surfaced.
- architecture_silicon (score 3): inference_only_perturbation_parallelism (rollout, vllm), fast_transform_fourier_hadamard (kernel).
- optimization_quantization (score 3): discrete_sign_pruning_mask (mask, masked), zeroth_order_evolution_perturbation (post-training).
- pure_math_formal (score 1): asymptotic_complexity_constructivity (lower bound).
- bio_connectome (score 1): evolutionary_population_plasticity (reinforcement learning).
- physical_engineering (score 1): stochastic_diffusion_landscape_control (long-horizon).
- historical_heritage: miss (0), confirmed N/A.

Law-5 guard: all pillar hits are TURN0_CANDIDATES_ONLY; each requires an exact-operator proof or an exact obstruction before any transfer is claimed.

### 1.9 SOP-27 Recursive Why Peeling + False-Bedrock Sieve (T1-T4)

- T1 (surface why): why does a reverse-KL penalty on the measured log-ratio appear here? Because asynchronous RL needs unclipped IS for per-token unbiasedness, and the only failure mode of unclipped IS is weight variance (Eq. 5); a penalty on (1/2)(log w)^2 is the cheapest quantity that upper-bounds that variance up to constants (Thm. 1) while keeping the reward update unbiased.
- T2 (mechanism why): why does the log-ratio second moment control the chi^2 variance? Because w - 1 = kappa(log w) * log w with kappa sandwiched between kappa(-c) and kappa(c) on a band; the variance is the penalty times a bounded factor in BOTH directions, so minimizing the penalty minimizes the variance. Hidden default exposed: the band assumption |log w| <= c is doing all the work; nothing in standard runtimes enforces it.
- T3 (false-bedrock sieve): the band is a FALSE BEDROCK if read as a guarantee. The paper itself converts it to a soft statement: the penalty makes out-of-band tokens rare (P <= eps^2/c^2), and the k2 estimator approximates KL only to third order in log w, underestimating it at large |log w|; the penalty gradient grows only logarithmically, so it discourage extreme ratios but cannot prevent them. DI-1 obstruction (exact): there is no hard, runtime-enforceable bound on Var_q(w) under REINFORCE-K; the guarantee is probabilistic and training-time only. Any claim of a deterministic variance cap would be smuggled.
- T4 (concrete connections):
  - Nemotron-Labs-Cascade-3-30B-A3B: direct methodology intersection. Cascade-3 is post-trained with Cascade RL (NVIDIA asynchronous RL) plus MOPD; REINFORCE-K is implemented in NVIDIA's labs-molt framework (same org, same author cluster: Hu, Dong, Kautz) with the exact k2 estimator and beta 1e-3, and the paper's headline agent experiment trains a 35B-A3B MoE model in 65k-token episodes, the same model class and task family as Cascade-3 (agentic coding, tool use). For MoE hybrids the kernel-mismatch term includes expert-routing and Mamba SSM kernel nondeterminism between vLLM engine and trainer, which is exactly what the penalty absorbs without kernel ports.
  - LPI-239 Tidepool: Var_q(w) = chi^2(p||q) is a divergence between policy distributions; the paper's band sandwich (kappa(-c)^2 eps^2 <= chi^2 <= kappa(c)^2 eps^2) is a two-sided bound relating a chi^2 wall to a log-ratio second moment, the same divergence-geometry ledger as Tidepool's KL/G4/G2 walls. Candidate exact operator: the kappa sandwich itself, portable as a bound template. Status: candidate, requires exact-operator proof per Law-5 guard.
  - Moissanite-Labs/quant (SGQ4, PC-WSC, S220): the paper's core move (bound the second moment of a multiplicative error factor instead of capping the factor itself) is the exact dual of sensitivity-weighted bit allocation: allocators that bound expected squared quantization error (Hessian-damped, PC-WSC) rather than worst-case error. The Tab. 1 bias/variance ledger is the same accounting shape as quant error ledgers (bias term vs variance term against a V0-style bound). Candidate, analogical until an exact operator is written.
  - Moissanite-Labs/weft + interp (A_safe advantage/KL work): the paper's advantage is group-mean centered and held fixed in differentiation; the reverse-KL penalty to the recorded rollout policy is a behavior anchor on measured log-probs, structurally the same object as a KL trust region on recorded behavior. The router e_score_correction_bias in Cascade-3 (aux-loss-free load balancing) is an interpretability target of the same family. Candidate.
  - DI-1 obstruction restated for all four: REINFORCE-K is a training-time loss term with zero inference-time footprint; it transfers to quantization/inference only as a bound template (second-moment control), not as a runtime operator. No custom-ingredient runtime dependency is introduced.

---

## Part 2: Nemotron-Labs-Cascade-3-30B-A3B Technical and Consumer-Value Blueprint

### 2.1 Identity and provenance

- HF id: nvidia/Nemotron-Labs-Cascade-3-30B-A3B; sha 69f8b672dd1512d2c3025183798d2276ef400c52; last modified 2026-12-19; 7,907 downloads at fetch time.
- License: OpenMDW-1.1 (license: other). Base model: nvidia/NVIDIA-Nemotron-3-Nano-30B-A3B-Base-BF16 (finetune). Published 2026-12-18 (NVIDIA research blog). Trained with Cascade RL + multi-domain on-policy distillation (MOPD) over nearly 1M environments across SWE, terminal use, front-end coding, cybersecurity, 3D creation. Technical report announced as coming soon (not public at fetch time).
- Blog authors: Yang Chen, Yangyi Chen, Wenliang Dai, Grace Lam, Chankyu Lee, Nayeon Lee, Zichong Li, Sheng-Chieh Lin, Zihan Liu, Renjie Pi, Boxin Wang, Zidi Xiong, Zhuolin Yang, Yuchen Zhu, Wenjie Ma, Pooya Jannaty, Mohammad Shoeybi, Bryan Catanzaro, Wei Ping (lead).
- Base config diff vs Cascade-3: architecturally identical; max_position_embeddings 262,144 (base) vs 1,048,576 (Cascade-3, context extended in post-training); eos_token_id 2 vs 11; dtype field bfloat16 vs float32 (cosmetic); torch_dtype bfloat16 added.

### 2.2 Exact architecture anatomy (from live config.json + modeling_nemotron_h.py + index.json)

- Architecture: NemotronHForCausalLM (model_type nemotron_h, custom_code, transformers 4.56.1, trust-remote-code required).
- 52 pre-norm residual blocks, each x = x + mixer(norm(x)) with EXACTLY ONE mixer; zero dense MLP layers. hybrid_override_pattern = MEMEM*EMEMEM*EMEMEM*EMEMEM*EMEMEM*EMEMEMEM*EMEMEMEME:
  - M = Mamba-2 block, 23 layers at indices 0,2,4,7,9,11,14,16,18,21,23,25,28,30,32,35,37,39,41,44,46,48,50.
  - E = MoE block, 23 layers at indices 1,3,6,8,10,13,15,17,20,22,24,27,29,31,34,36,38,40,43,45,47,49,51.
  - * = GQA attention block, 6 layers at indices 5,12,19,26,33,42 (roughly every 7 layers).
  - This matches the model card line "52: 23 Mamba, 23 MoE, 6 attention".
- Mamba-2 mixer (per block): mamba_num_heads 64 x mamba_head_dim 64 = intermediate 4,096; ssm_state_size 128; n_groups 8; conv_kernel 4; chunk_size 128; conv_dim = 4,096 + 2*8*128 = 6,144; in_proj projection_size = 4,096 + 6,144 + 64 = 10,304 (2688 x 10,304, no bias); depthwise conv1d 6,144 channels kernel 4 + bias; dt_bias, A_log, D vectors of 64; gated RMSNorm over 4,096; out_proj 4,096 x 2,688 (no bias).
- MoE mixer (per block): 128 routed experts, top-6 per token (num_experts_per_tok 6), 1 shared expert; expert = up_proj + down_proj ONLY (2688 x 1,856 and 1,856 x 2688) with relu2 (squared ReLU) activation, NO gate_proj, NO SwiGLU; shared expert 2688 x 3,712 both directions; router gate.weight 128 x 2,688 (created FP32) + e_score_correction_bias 128 (buffer, aux-loss-free balancing); sigmoid router scores (not softmax); norm_topk_prob true; routed_scaling_factor 2.5; n_group 1, n_groups 8, topk_group 1 (grouped top-k).
- Attention mixer (per block): 32 query heads, 2 KV heads (GQA 16:1), head_dim 128; q_proj 2688 x 4,096; k_proj, v_proj 2688 x 256; o_proj 4,096 x 2,688; no bias; rope_theta 10,000; partial_rotary_factor 1.0; no sliding window.
- Global: hidden_size 2,688; vocab_size 131,072; tie_word_embeddings false (separate lm_head 131,072 x 2,688); max_position_embeddings 1,048,576 (1M context); bos 1, eos [2, 11], pad 0; torch_dtype bfloat16; rescale_prenorm_residual true; residual_in_fp32 false.
- Checkpoint: 13 safetensors shards, 6,243 tensors = 23x9 (Mamba) + 23x261 (MoE) + 6x5 (attention) + 3 top-level (embeddings, norm_f, lm_head), verified exactly against the weight map. Index metadata: total_parameters 31,577,937,344; total_size 63,155,886,464 bytes.

### 2.3 Exact parameter conservation (verified by the R4 verifier)

Per-group exact counts (analytic from config + modeling code, cross-checked against index metadata):

| Group | Params | Share |
| :--- | :--- | :--- |
| Embeddings + lm_head + norm_f | 704,645,760 | 2.23% |
| Mamba blocks (23, incl. norms) | 891,132,608 | 2.82% |
| Attention blocks (6, incl. norms) | 140,394,240 | 0.44% |
| MoE high group (routers + e_score_bias + shared experts + block norms, 23) | 466,959,616 | 1.48% |
| Routed experts (23 x 128 x 9,977,856) | 29,374,808,064 | 93.02% |
| TOTAL (all tensors) | 31,577,940,288 | 100% |

Per-block: Mamba 38,744,896; attention 23,399,040; MoE high 20,302,592; routed experts per MoE layer 1,277,165,568; MoE active per layer (high + top-6 experts) 80,169,728.

Index metadata reconciliation (exact): analytic total 31,577,940,288 minus index total_parameters 31,577,937,344 = 2,944 = 23 layers x 128 e_score_correction_bias buffer elements (buffers excluded from the parameter count). total_size identity: 2 x 31,577,937,344 + 4 x 2,944 = 63,155,886,464 = index total_size exactly. Unique consistent dtype assignment: all counted parameters stored BF16 (2 bytes), the 2,944 router bias buffer elements stored FP32 (4 bytes).

Active parameters (A3B designation): core active (all Mamba + all attention + per-MoE-layer high group + top-6 experts) = 2,875,430,592; plus full lm_head compute = 3,227,752,128 (about 3.23B), matching the "3B activated" designation. Total 31.58B matches "30B".

### 2.4 Memory and bandwidth footprints across precisions (exact byte arithmetic)

Effective bits-per-weight used (nominal bits plus documented block-scale overhead, exact Fractions in the verifier): BF16 16; FP8 8; Q8_0 8.5; Q6_K 6.5625; Q5_K_M 5.5; Q4_K_M 4.875; Q4_0/IQ4_NL 4.5; IQ4_XS 4.25; Q3_K_M 3.5; IQ3_XS 3.3125; IQ3_XXS 3.0625; Q2_K 2.625; IQ2_XS 2.3125; IQ2_XXS 2.0625; IQ1_M 1.5625; MLX g64: 8-bit 8.5, 6-bit 6.5, 4-bit 4.5, 3-bit 3.5 (fp16 scale+bias per 64-group). Real GGUF files add per-tensor alignment padding on top.

Full-model weight footprints (all 31,577,940,288 tensor elements):

| Precision | Bytes | GiB |
| :--- | :--- | :--- |
| BF16 | 63,155,880,576 | 58.82 |
| FP8 / Q8_0 | 33,551,561,556 | 31.25 |
| Q6_K | 25,909,073,000 (approx) | 24.13 |
| Q5_K_M | 21,710,000,000 (approx) | 20.22 |
| Q4_K_M | 19,242,807,363 | 17.92 |
| IQ4_XS | 16,775,780,778 | 15.62 |
| Q4_0 / IQ4_NL | 17,762,591,412 | 16.54 |
| IQ3_XXS | 12,088,430,267 | 11.26 |
| Q3_K_M | 13,815,000,000 (approx) | 12.87 |
| Q2_K | 10,361,511,657 | 9.65 |
| IQ2_XXS | 8,141,187,731 | 7.58 |
| IQ1_M | 6,167,000,000 (approx) | 5.74 |

(Exact values for the named profiles are in the verifier output r4_mode1.txt; rows marked approx are rounded for display only.)

### 2.5 Audit of existing public quants and derivatives (HF API, 2026-12-21)

Existing (GGUF unless noted): mradermacher base repo (IQ4_XS, Q2_K, Q3_K_L/M/S, Q4_K_M/S, Q5_K_M/S, Q6_K, Q8_0) and i1 imatrix repo (IQ1_M/S, IQ2_M/S/XS/XXS, IQ3_M/S/XS/XXS, IQ4_XS, Q2_K/S, Q3_K_L/M/S, Q4_0/1, Q4_K_M/S and more); netprojects (IQ4_NL, LayerFit-IQ4_NL, LayerFit-Q2_0, LayerFit-Q2_0_M, LayerFit-Q4_K_XL, Q4_K_XL, Q5_K_M, Q8_0, plus LayerFit-MLX-3bit); Jpluethe (Q4_K_M, and a mixed Q4_0-experts-Q8_0; 37,645 downloads, most popular); Xylolabs (IQ4_NL/M, IQ4_XS, Q3_M, Q4_1, Q4_K_M, Q5_0, Q5_K_M, Q6_M, Q8_0 + imatrix, plus an NVFP4); prithivMLmods (full Q2_K to Q6_K range); mudler APEX (Compact/Mini/Quality tiers + imatrix); 0xref FiskQ (IQ4_NL, MXFP4, Q5_0, Q5_0_XL; 11,176 downloads); anik-jha 16GB Q4_K_M; Me-Daniel 18.8G IQ4_NL; BoldingBuilds Abliterated GGUF plus a ShimQuant 10.45 GiB build that REQUIRES the non-standard ShimQuant fork; synthetic0x Heretic GGUF (10,203 downloads). MLX: mlx-community 4bit; dsif2012 4bit/8bit and oQ4e/oQ6e/oQ8e; netprojects LayerFit-MLX-3bit. AWQ: QubridAI W4A16. EXL3: leventct DFlash2. Absent: unsloth, bartowski, lmstudio-community GGUFs; FP8 and NVFP4 of the post-trained Cascade-3 (both exist only for the base model); any architecture-aware hybrid-precision quant.

Runtime compatibility: mainline llama.cpp release b7418 added nemotron_h (Nemotron 3 Nano) support (PR #18058); ik_llama.cpp PR #2850 adds Nemotron-H with Mamba-2 ssm_conv/ssm_scan on CPU and CUDA. vLLM recipe in the model card requires vllm>=0.25.1 with --trust-remote-code, --mamba-cache-mode align, --mamba-ssm-cache-dtype float32.

Genuine consumer-value gaps identified:
1. No STANDARD-runtime quant targets the RTX 3080 10 GiB class with architecture-aware hybrid precision (SSM/attention/router/shared-expert high bit, routed experts low bit). The only sub-10.5 GiB build found (BoldingBuilds ShimQuant 10.45 GiB) needs a custom fork, violating standard-runtime compatibility. mradermacher i1-IQ2_XXS exists but is a generic uniform imatrix quant, not hybrid-architecture-aware, and leaves under 1 GiB headroom on 8 GiB cards.
2. No MLX mixed-bit quant protects Mamba SSM projections, attention, and router gates at 6-8 bit while compressing routed experts with sensitivity-weighted allocation; existing MLX releases are uniform 3/4/8-bit or LayerFit.
3. No imatrix computed with per-tensor-group sensitivity for this hybrid (Mamba conv/state vs attention vs router vs shared expert vs routed expert are quantized as one blob everywhere found).
4. The one mixed GGUF found (Jpluethe Q4_0-experts-Q8_0) inverts the sensitivity logic (experts HIGHER bit than the rest).
5. No FP8/NVFP4 of the post-trained model for datacenter-adjacent users.

### 2.6 Consumer-value release specs (exact numbers, verifier-checked)

Tensor groups for hybrid assignment: emb 704,645,760; mamba 891,132,608; attn 140,394,240; moe_high 466,959,616; expert 29,374,808,064 (93.02% of all parameters sits in routed experts, the compression target).

RTX 3080 (10 GiB = 10,737,418,240 bytes; 8 GiB variant also checked; 31 GiB host RAM for offload):

| Profile | Assignment | Weight bytes | GiB | Fits 10 GiB | Headroom |
| :--- | :--- | :--- | :--- | :--- | :--- |
| uniform IQ2_XXS | all IQ2_XXS | 8,141,187,731 | 7.58 | yes | 2.60 GiB (quality floor) |
| uniform Q2_K | all Q2_K | 10,361,511,657 | 9.65 | yes | 0.35 GiB (too tight) |
| R3080-A | emb/mamba/attn/moe_high Q8_0, experts IQ2_XXS | 9,914,020,692 | 9.23 | yes | 0.77 GiB |
| R3080-B | high groups Q6_K, experts IQ2_XXS | 9,380,449,607 | 8.74 | yes | 1.26 GiB |
| R3080-C | high groups Q8_0, experts IQ1_M | 8,078,095,188 | 7.52 | yes (also 8 GiB, 0.48 GiB headroom) | 2.48 GiB |
| R3080-D offload | high groups BF16 on GPU, experts IQ3_XS on CPU | 16,569,270,912 total; 4,406,264,448 GPU-resident | 15.43 total; 4.10 GPU | GPU part yes | 5.90 GiB GPU headroom |

Recommended release spec R3080-B (name candidate: Nemotron-Labs-Cascade-3-30B-A3B-R3080B-mlabs): high-sensitivity groups (embeddings, lm_head, all Mamba in_proj/out_proj/conv/state, all attention q/k/v/o, routers, shared experts, all norms) at Q6_K with imatrix; routed experts at IQ2_XXS with imatrix. 8.74 GiB weights, 1.26 GiB headroom for Mamba SSM cache (about 47.6 MiB per sequence across 23 layers in FP32) plus KV cache (6,144 bytes per token across 6 layers in FP16; 196 MB at 32k context) plus ggml runtime. Standard llama.cpp b7418+ / ik_llama.cpp with Nemotron-H support; -ot exps=CPU fallback if a user wants R3080-D quality (BF16 high groups on GPU, 4.10 GiB, experts streamed from pinned host RAM).

Offload decode bandwidth (exact): active expert params per token = 23 layers x 6 experts x 9,977,856 = 1,376,944,128. At IQ3_XS that is 570,140,928 bytes (543.7 MiB) per token over PCIe gen4 at an assumed 25 GB/s = 22.81 ms/token, a ~43.8 tok/s ceiling; at IQ2_XXS, 354,993,408 bytes (338.5 MiB) = 14.20 ms/token, ~70.4 tok/s ceiling. Full-VRAM profiles (A/B/C) avoid this entirely and are decode-bandwidth-bound only on the ~2.2B-parameter high group plus 6 active experts per layer, which is why they are the recommended specs.

Apple Silicon M1 Max (32 GiB = 34,359,738,368 bytes; 64 GiB = 68,719,476,736 bytes; 400 GB/s unified bandwidth):

| Profile | Assignment | Weight bytes | GiB | Fits 32 GiB | Fits 64 GiB |
| :--- | :--- | :--- | :--- | :--- | :--- |
| uniform BF16 | all BF16 | 63,155,880,576 | 58.82 | no | yes (5.18 GiB headroom) |
| uniform Q8_0 | all Q8_0 | 33,551,561,556 | 31.25 | yes, 0.75 GiB headroom (too tight) | yes |
| uniform Q4_K_M | all Q4_K_M | 19,242,807,363 | 17.92 | yes, 14.08 GiB headroom | yes |
| uniform IQ4_XS | all IQ4_XS | 16,775,780,778 | 15.62 | yes | yes |
| MLX uniform 4-bit g64 | all MLX4_G64 | 17,762,591,412 | 16.54 | yes | yes |
| MLX mixed (proposed) | emb 6-bit, mamba/attn/moe_high 8-bit, experts 4-bit (all g64) | 18,687,996,084 | 17.40 | yes, 14.59 GiB headroom | yes |
| MLX mixed aggressive | same but experts 3-bit g64 | 15,016,145,076 | 13.99 | yes, 18.01 GiB headroom | yes |

Recommended release spec M1MAX-1 (name candidate: Nemotron-Labs-Cascade-3-30B-A3B-M1MaxMixed-mlabs), ready to hand to the MacBook team in Moissanite-Labs/quant: MLX mixed-bit, group size 64; embeddings and lm_head at 6-bit; ALL Mamba-2 projections (in_proj, out_proj, conv1d, dt_bias, A_log, D, gated norm), all attention projections, router gates, e_score_correction_bias, shared experts, and all norms at 8-bit (SSM state geometry and router decisions are the sensitivity-critical path); routed experts at 4-bit with sensitivity-weighted per-expert allocation (imatrix or Hessian-damped PC-WSC style weighting over the 128 experts x 23 layers), with an aggressive 3-bit expert variant for 32 GiB machines that want maximum context. Decode bandwidth advantage (exact): active bytes per token under the mixed profile = 2,652,934,188 (2.47 GiB) vs full-model 18,687,996,084 (17.40 GiB), a 7.04x reduction (ratio 1557333007/221077849); at 400 GB/s that is 6.63 ms/token, a ~150 tok/s bandwidth ceiling before compute limits, versus ~21 tok/s if the full model had to be read per token. GGUF alternative for the same machine: uniform Q4_K_M (17.92 GiB) or IQ4_XS (15.62 GiB) via llama.cpp b7418+.

Naming and compatibility rules honored: zero prohibited name prefixes; target suffix -mlabs; every spec above runs on standard runtimes (llama.cpp b7418+, ik_llama.cpp Nemotron-H PR, MLX) with no custom-ingredient fork; no weight files were downloaded into expedition/.

### 2.7 Deeper research and cross-pollination (SOP-19 + SOP-22)

- Cascade RL intersection (direct): REINFORCE-K (arXiv:2612.27713) and Cascade-3 share the NVIDIA async-RL post-training stack; labs-molt implements REINFORCE-K with the k2 estimator at beta 1e-3, and the paper's agent task (35B-A3B MoE, 65k-token episodes, real software environments) is the same model class and task family as Cascade-3's training. Actionable for interp/weft: when reproducing Cascade-RL-style post-training on hybrid Mamba-MoE models, the reverse-KL penalty to recorded rollout log-probs is the stability term that removes the need for kernel porting (TII), and it acts on router/SSM kernel mismatch automatically.
- quant: the paper's second-moment control template (bound E[(error factor - 1)^2] via a log-domain penalty instead of capping the factor) is the conceptual dual of sensitivity-weighted bit allocation; the R3080-B and M1MaxMixed specs above are concrete instances (high-sensitivity groups protected, 93% expert mass compressed). The Tab. 1 bias/variance ledger maps directly onto quant error accounting.
- interp: router e_score_correction_bias (aux-loss-free balancing) and the sigmoid router with norm_topk_prob are interpretation targets; the reverse-KL penalty is a measured-logprob behavior anchor usable as an interpretability probe for policy drift.
- weft (A_safe advantage/KL): group-mean advantage held fixed in differentiation plus a KL trust region on recorded behavior is the same object family as A_safe; the paper's Eq. 13 score-drift term is a concrete failure mode to check in any masked-advantage variant.
- Tidepool (LPI-239): Var_q(w) = chi^2(p||q) and the kappa sandwich are divergence-geometry bounds; candidate exact operator for the KL/G4/G2 wall ledger, status candidate pending Law-5 exact-operator proof.
- DI-1 obstruction (restated): all of the above are training-time or template-level transfers; nothing here changes inference runtime requirements, and no claim of a deterministic variance cap is licensed by the paper (soft constraint only).

---

## Part 3: R4 Verifier (verify_lpi258_operators.py)

- Location: scratch/lpi258_nemotron_cascade3_2612_27713/verify_lpi258_operators.py
- Constraints honored (AST-verified): 0 float constants, 0 assert nodes, 0 em dashes; pure int + fractions.Fraction; transcendental quantities (log, exp) handled with rigorous Fraction interval bounds (atanh series with exact tail bound and power-of-two reduction for log; Taylor series with exact geometric tail bound for exp), so every inequality check is a proof.
- Coverage: 159 checks. Section 1: exact rational identities (change of measure, E_q[w]=1, E_q[ws]=0, Var = chi^2, both paper numeric examples at exact Fraction values 81/100, 99/121, 1/24, Eq. 3 g* = Cov form, Eq. 4 E_q[wAs] = g*, Eq. 12 equality at 1/12, proof identity E_q[w^2 f] = E_p[w f], E_p[w] = 1 + Var, Eq. 13 masked-IS cov+drift decomposition, cap bias formula, Eq. 14 score-centering decomposition, Bernoulli KL lower bound with rigorous logs). Section 2: Theorem 1 with rigorous intervals (kappa monotonicity on a grid, kappa -> 1 near 0 with the |x|e^|x|/2 bound, paper constants 0.52/2.08/3.26/104/1.002/1.06 all confirmed inside rigorous intervals, Eq. 11 per-token and averaged on the paper example, eps^2 = 0.040 confirmed, Eq. 12 bound form, psi per-token and averaged Var <= psi D_KL, phi >= 0 lemma on a grid including the z=0 boundary, Markov out-of-band bound, explicit counterexample where the band is violated and the upper bound provably fails (w = 90: (w-1)^2 = 7921 exceeds the rigorous upper bound of kappa(c)^2 x^2), band-edge containment tests at w = 2 and w = 1/2 where the inequality is an exact equality). Section 3: model conservation (pattern census 23/23/6/0 with exact layer indices, per-block and per-group counts, group sum = 31,577,940,288, index reconciliation diff = 2,944 buffers, total_size identity 2P + 4B = 63,155,886,464, tensor census 6,243, shard count 13, tensor-name spot checks, expert tensor count 5,888, active params 2,875,430,592 core and 3,227,752,128 with lm_head, A3B/30B designation ranges, config anatomy spot checks). Section 4: byte-budget conservation for 13 quant profiles (per-profile group-byte sum equals independent direct computation; parameter census invariant), RTX 3080 10 GiB and 8 GiB fit checks, offload GPU-resident fit, offload per-token bandwidth at IQ3_XS and IQ2_XXS, M1 Max 32/64 GiB fit checks, BF16-exceeds-32 GiB check, MoE active-vs-full decode ratio 7.04x and 6.63 ms/token estimate.
- R4 parity result: python3 -I -B, python3 -I -O -B, python3 -I -B -W error all return rc=0 with empty stderr and byte-identical stdout, SHA-256 d0c78d836b825740346a3253e1c197f18d37173d96a39a8921413c1741853322, 159/159 PASS, 0 FAIL.

---

## Artifact inventory (all in scratch/lpi258_nemotron_cascade3_2612_27713/)

- arxiv_abs.html, arxiv_html_v1.html, arxiv_paper.pdf, arxiv_paper.txt (full text via pdftotext)
- alphaxiv_abs.html
- hf_api_model.json, hf_api_full.json, hf_config.json, hf_index.json, hf_README.md, hf_tokenizer_config.json, hf_generation_config.json, hf_base_config.json
- configuration_nemotron_h.py, modeling_nemotron_h.py (architecture ground truth)
- nvidia_blog_cascade3.html, labs_molt_README.md, molt_reinforce_k_script.sh, molt_loss.py
- portal_input_text.txt, portal_interpose_output.json (SOP-19 result)
- verify_lpi258_operators.py, r4_mode1.txt / r4_mode2.txt / r4_mode3.txt (R4 parity outputs)
- LPI258_LINK_DAG.json, EXCAVATION_LPI258_2612_27713_NEMOTRON_CASCADE3.md (this file), RECEIPT_LPI258.md
- NO model weight files (.safetensors/.bin/.gguf) were downloaded; hf_index.json is metadata only.
