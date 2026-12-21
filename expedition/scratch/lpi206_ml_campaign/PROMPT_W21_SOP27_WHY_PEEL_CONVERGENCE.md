You are running a rigorous **SOP-25 (Expectation-Mismatch Inversion) x SOP-27 (Retrodictive Future-Back Inversion & Recursive "Why?" Peeling)** with the mandatory **Four-Test False-Bedrock Sieve (`T1`–`T4`)** over our Wave 21 empirical findings and freshly excavated portals.

PRIMARY EVIDENCE TO READ (all under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):
1. `REPORT_W21_HF_WAVE1B_QWEN3_DLLM.md` (Wave 1B: Qwen3-0.6B-diffusion 302x final SwiGLU outlier, 2.27e-9 RMSNorm radial/tangent gain, 2.03x-3.40x DSSC speedup vs `<pad>` artifact and naive Q4 KL collapse)
2. `REPORT_W21_HF_WAVE1C_MDLM_OWT.md` (Wave 1C: mdlm-owt DSSC A2/32 3.31x speedup and lower Teacher NLL 3.441->2.562 YET distinct-2 diversity collapse 0.723->0.508 and repetition rise 0.461->0.620; logit-EMA A3 failure)
3. `REPORT_W21_LPI217_BATCH_D1_MACRO_EIGENSWA.md` (MACRO Frobenius/spectral sphere optimization + learned `||gamma||` inverse radial compensation + BF16 norm blowup; Eigen-SWA row-shell spherical renormalization + Kronecker SOAP eigenbasis shrinkage + homogeneous scale gauge transport)
4. `REPORT_W21_LPI217_BATCH_D2_NANOGPT.md` (Convex Dominance I + Optimal Batch Schedules + modded-nanogpt #421/#427: suffix-weighted reciprocal resource allocation $x_i \propto \sqrt{a_i / c_i}$ with $a(t) = \eta(t)^2 / \int_t^T \eta$)
5. `REPORT_W21_LPI215_BATCH_B_SYS.md` (Basalt STQ PAIR1 Hadamard-128 trellis 3.59 bpw KL 0.0353 beating NVFP4 0.0491 on Glimmer 1.5; arXiv:2610.33391v1 modern dLLM stack)

CENTRAL RESEARCH QUESTIONS TO PEEL TO CERTIFIED BEDROCK (NO HAND-WAVING, NO METAPHYSICS, LAW 4 & LAW 5):
A. **The Holospheric / Radial-Gauge Convergence (PI Question #29-#30 + Batch D1):**
   Why do FIVE independently discovered mechanisms across pretraining (MACRO sphere retraction), checkpoint readout (Eigen-SWA row-shell renormalization), interpretability (Paper 2 RMSNorm $J_x = \rho^{-1}(I - xx^\top/(d\rho^2))$ radial blind spot $\varepsilon/\rho^3$), and quantization (Basalt STQ Hadamard-128 spherical rotation + PC-WSC $H_a = H + aI$) all collapse onto the exact same quotient geometry $S^{d-1} = (\mathbb{R}^d \setminus \{0\})/\mathbb{R}_{>0}$?
   - Apply the **4-Test False-Bedrock Sieve (`T1`–`T4`)** strictly:
     - `T1` (Prototype/Capacity/Bug Split): Separate engineering/dtype artifacts (BF16 dynamic range overflow, AdamW weight-decay drift, RMSNorm $\varepsilon$) from structural geometry.
     - `T2` (Basis/Metric/Representation Swap): Test whether the sphere disappears under non-homogeneous activations, unbounded linear-head coordinates, or unnormalized Euclidean metrics. Where is the exact boundary where spherical quotient geometry is an *imprint of our normalization/tooling* vs an *intrinsic minimax invariant of finite-precision projective maps*?
     - `T3` (Dual/Quotient/Inversion Flip): Apply the **PI cancellation/inversion test**: if you *remove* RMSNorm/scale invariance or invert the spherical projection (e.g., gauge-fixed / radial-preserving coordinates), what exact residual structure survives? Derive the exact algebraic obstruction (when does chord shrinkage $\| \frac{1}{2}(u+v) \| < \|u\|$ or radial quantization error become observable vs invisible?).
     - `T4` (True-Bedrock Certificate): State ONLY mathematically provable exact identities / tight inequalities (e.g., exact homogeneous degree-0 Jacobian nullspace, exact Cauchy-Schwarz / Jensen chord-shrinkage gap, exact minimax Wasserstein/KL bound on $S^{d-1}$, exact KKT optimality $x_i \propto \sqrt{a_i/c_i}$). Tag anything unproven explicitly as `OPEN_BOUNDARY` or `FALSE_BEDROCK_SUSPECT`.

B. **The Wave 1B / Wave 1C Diffusion Expectation-Mismatch Inversion (SOP-25):**
   Why did BOTH real absorbing-mask dLLMs show:
   1. Zero committed revocations in stock decoding (contradicting naive "turbulent revocation" intuition on absorbing-mask models, while uniform-state models like `sumi-7b` DO permit revisions)?
   2. Logit-EMA (`A3`) strictly worsening NLL on both models?
   3. Margin-latching (`A2`) speeding up deterministic QA (`2.03x-3.40x`) YET collapsing diversity (`D2: 0.723->0.508`) while *improving* Teacher NLL (`3.441->2.562`)?
   Invert each mismatch into a **1-equation operator** (e.g., absorbing-mask conditional-distribution discontinuity under single-token unmasking, factorized-marginal entropy contraction vs joint sequence entropy $H(X_{1:L}) \le \sum_i H(X_i)$, Teacher-NLL mode-seeking trap), and derive the **Future-Back Inversion (SOP-27 Step 3)**: standing in a solved future where text/code diffusion LLMs beat AR on speed AND quality, what current default assumption in naive dLLM decoding + quantization is obviously broken, and what exact braided operator (`Suffix-KKT schedule` x `Joint-Dependency/PACT Commit` x `Hadamard/PC-WSC Value-Brake Quant`) fixes it?

OUTPUT REQUIREMENT:
Write a rigorous, dense, zero-fluff peel document (<= 85 lines, ZERO em dashes `—`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W21_HOLOSPHERE_DLLM_CONVERGENCE.md`
Include exact equations, explicit `T1`/`T2`/`T3`/`T4` sections with `CERTIFIED_BEDROCK` vs `OPEN_BOUNDARY` tags, and 3 concrete falsifiable predictions (each with exact control/null and numeric kill gate) ready to test in Wave 2 and include in Paper 3 v2.
