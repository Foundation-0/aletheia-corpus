# SOP-27: Why-peel of deixiv

N0 anchor. Source snapshot: [Astra report](REPORT_DEIXIV_ASTRA.md), [evidence DAG](deixiv_link_dag.json), [0039](https://deixiv.org/papers/2026.0039/), [0020](https://deixiv.org/papers/2026.0020/), and repository commit ff583dff6099742dcffd61ac403755a553df0b9a. N0 denotes reported or observed evidence, N1 deductions and proposals, N2 independently supported novelty; no N2 claim is made. Receipt-level exactness does not imply experimental replication. Law 5: an operator transfers only after its domain, assumptions, measured quantities and falsification conditions are specified.

## A. The 21-query obstruction

N0 anchor, L0. 0039 asks how to find a witness separating two formal candidate meanings and when to abstain. Its Lean result is conditional on supplied rules and a list; intent is external evidence.

N1 exact, L1. Syntactically different integer predicates may coincide: x > 3 equals x >= 4. Quotient the 168 encodings by full truth tables before asking for identification.

N1 exact, L2. Rules use k=1..6, four comparisons, and seven modes: base, doubled threshold, AND event, OR event, AND NOT event, AND each row linked, AND common column. A world has integer x, event e and a two by two binary relation L. Clamp x to 0..13: all answers are preserved. The resulting 448 worlds yield 96 behaviors, with 34 singleton, 52 double and 10 triple equivalence classes.

N1 exact, L3. Seven bits is only a cardinality lower bound: a query cannot arbitrarily partition the 96 functions. It must be evaluation at a legal world. Select fixed worlds covering all 4,560 pairs of distinct behaviors; the feasible separating sets have structure imposed by threshold order and event conditions.

N1 exact, L4. At x=0, five distinct strict x<1 modes agree everywhere else; distinguishing five requires at least three binary answers there. For each k=1..6, AND >=k versus AND >k forces x=k with e=1, while the corresponding unless pair forces x=k with e=0: twelve additional worlds. The threshold pairs described below force six further distinct x values: >6 versus doubled >=4 forces x=7; strict versus weak at doubled thresholds force x=8,10,12; >8 versus >=10 and >10 versus >=12 force x=9,11. These disjoint regions require 3+12+6=21. This is a fixed, noiseless, nonadaptive result. An adaptive tree can choose later queries based on prior answers; neither seven nor 21 is established as its optimum.

N1 exact, L5. A matching suite is (x,e,L), with low two bits the first relation row: (0,0,0), (0,1,9), (0,0,5); for x=1..6, both (x,0,5) and (x,1,5); then (7,0,9), (8,0,5), (9,0,5), (10,1,5), (11,1,0), (12,0,5). All 96 restrictions differ, establishing sufficiency. For unknown intention, two possible intentions can share all available evidence, so separation alone cannot authorize a choice.

N1 sieve, T1. The verifier recomputes the finite semantics and the suite; the original C witness and live model run have absent inputs and remain unverified. T2. Truth-table quotient preserves behavior, but moving from integer to real x changes equivalence. T3. Reverse the task to minimum set cover, one constraint per unequal behavior pair. T4. The disjoint-region lower bound and explicit suite match; deleting the sole event-true x=3 row merges AND >3 and AND >=3. FALSE_BEDROCK_SUSPECT: seven information bits imply seven available queries, or this result proves an adaptive optimum.

## B. Output sensitivity, edits and routing

N0 sampled, L0. 0020 compares op6b_kkt_scalar against local_out_mse_kkt. In four small models and group size 64, the archived common-cap rows favor the former 31/32; restricting to exactly equal realized bytes gives 27/28 and a 23.38% geometric mean KL reduction. The one loss is NuExtract signed rotation, branch granularity, nominal 3.25 bits: 0.965676 versus 0.959133. Equal-byte selection is a subset, not randomized causal identification. Nine of ten requested frontier models completed; six predicted winners matched among 14 preselected candidates per model.

N1 anchor, L1. Quantization error matters through its effect on outputs, so rank layers using downstream sensitivity rather than raw weight error alone; allocate extra bits subject to the actual byte budget. This gives a plausible mechanism for the observed ranking, not a proof that it caused every win. Recover the exact score, optimizer, allowed choices and tie handling from pinned 0020 code before implementing a replication; the report alone does not specify the complete rule.

N1 exact, L2. A coordinate rescaling x'=Dx and dual y'=D^-T y leaves y'^T x'=y^T x. Raw coordinate norms need not be invariant. Even invariant pairings omit nonlinear gate changes and approximation error.

N1 exact, L3. If each score changes by at most e, a top-k boundary gap greater than 2e preserves membership; equality permits a tie. This is a local sufficient bound, not an error estimator. For protected linear readout W^T, columns of B in ker(W^T) give W^T B=0, while a target readout can change only if it does not annihilate B. Nonlinear continuations and gate changes require separate measurements.

N1 anchor, L4. Test these operators together: measure sensitivity and actual packed bytes, compare route masks and downstream divergence, and intervene with equal-norm directions inside and outside the protected kernel. 0010 and 0016 motivate routing margins and order tests; 0026 motivates all-rival margins; 0032 and 0038 motivate temporal state and reset controls. Commuting edits can still have a mixed effect: P=diag(1,0), Q=2P commute yet (P+Q)^2-P^2-Q^2=4P.

N1 exact, L5. Modulo 256 determines modulo 64, but the reverse fails: 64 and 256 agree modulo 64 and differ modulo 256. Group size 64 does not establish any backend packing rule. Nemotron-Cascade-3, Muse-Glimmer-1.5 and Inkling-2-Mini need actual supported shapes, scale overhead, offsets, route masks and bytes measured for their own backends. No speed or quality win follows from the residue analogy.

N1 sieve, T1. Freeze samples, score code and intervention budget, and distinguish caps from realized bytes. T2. Rescale coordinates while preserving the dual pairing; compare equal-norm kernel controls. T3. Fix output divergence and ask for minimum actual bytes, then reverse to fixed bytes and compare loss. T4. An unmeasured layer can have an arbitrarily large or small response in two worlds agreeing on all measured layers; an unconstrained sample cannot certify the global winner. FALSE_BEDROCK_SUSPECT: a sensitivity ranking generalizes without calibration, kernel invariance protects the entire nonlinear computation, or mod 64 determines mod 256.

## C. Archive and verification

N0 anchor, L0. dei self-links to GitHub user parcadei. The archive uses static HTML, CSS and JavaScript, a catalog, structured metadata, downloadable papers, receipts and indexed Lean sources. No public review independence or write API was established.

N1 anchor, L1. Static serving needs only immutable files and ordinary hosting; a reader can retrieve the article, inputs, digest and proof source without a dedicated editorial backend. A digest checks bytes against a trusted expected digest, not authorship or scientific truth.

N0 exact, L2. Astra matched 123 directly downloadable files to site hashes; 122 matched repository bytes. The 0007 difference is one provider label, with numerical fields matching. Thirty source hash labels in 0001 reference a mapping, not 30 independently downloaded sources.

N0 exact, L3. All 66 indexed proof modules compiled in the recorded separate build, comprising 2,404 counted declarations. Compilation checks formal statements under the toolchain and axioms, not that paper prose, floating-point experiments or real-world assumptions match those statements. The offline verifier checks recorded build data; it does not rerun Lean.

N1 anchor, L4. At scale, stale indices, broken path joins, version drift, missing sources, trust in published digests, reviewer capacity and costly rebuilds dominate. 0039 has a documented metadata path mismatch and absent stage-0 inputs; the static Lean page and machine index differ in coverage. Availability and provenance require independent mirrors and pinned releases.

N1 anchor, L5. A practical release gate resolves all referenced paths in a clean checkout, pins toolchains and source hashes, rebuilds proofs, tests positive and negative controls, and separates verified bytes, claims and independent reviews. Signatures or independent timestamped mirrors can improve provenance if their trust roots are independently established.

N1 sieve, T1. Re-fetch and hash bytes separately from replaying experiments. T2. Replace a digest with independently acquired source plus reproducible build, and compare mismatches explicitly. T3. Ask what a malicious or mistaken publisher could change while keeping a self-published digest consistent. T4. A wrong result and its matching hash pass byte verification; a deny-all gate can have zero forbidden commits while blocking all valid actions. FALSE_BEDROCK_SUSPECT: hash equality proves truth or zero violations proves utility.

## Complete paper map

N0 anchor. Titles and declaration counts are catalog and index records, not independent validation. See report sections 5 and 6 for each paper's specific limits. Links use the edition ID.

- N0 [0001](https://deixiv.org/papers/2026.0001/): Conditional locality and router boundaries in looped MoE wiring (0 indexed declarations).
- N0 [0002](https://deixiv.org/papers/2026.0002/): Shared Recall, Asymmetric Copy, and the Decode-Control Gap in Hybrid Gated DeltaNet and Full-Attention Models (0 indexed declarations).
- N0 [0003](https://deixiv.org/papers/2026.0003/): Beyond Autoregression: Nonlinear Decoder Leaks in I-JEPA and Non-Canonical Denoising Order in DiT-XL/2 (0 indexed declarations).
- N0 [0004](https://deixiv.org/papers/2026.0004/): Breaking the Observability-Controllability Wall with Fisher-Weighted Multi-Step Control (0 indexed declarations).
- N0 [0005](https://deixiv.org/papers/2026.0005/): Pre-registered mechanistic interpretability scaling laws from 0.8B to 1.1 trillion parameters (0 indexed declarations).
- N0 [0006](https://deixiv.org/papers/2026.0006/): Four walls of post-hoc interpretability and glass brains by design (0 indexed declarations).
- N0 [0007](https://deixiv.org/papers/2026.0007/): Across the Multimodal Projector Seam: Modality Gaps, Hybrid Attention Attribution, and Downweighting Without Erasure (0 indexed declarations).
- N0 [0008](https://deixiv.org/papers/2026.0008/): Distractor Sensitivity, Mid-VLM Patching, and Ring-0 Safety Barriers in Vision-Language-Action Policies (0 indexed declarations).
- N0 [0009](https://deixiv.org/papers/2026.0009/): The Glass Brain Engineering Standard: 14 Formal Cross-Domain Laws, Mechanistic Airworthiness, and Bit-Exact Reversible Surgical Editing (78 indexed declarations).
- N0 [0010](https://deixiv.org/papers/2026.0010/): Neural Networks as Stratified Fiber Bundles: Discrete Gauge Curvature, Chamber Margins, and Block-Diagonal Holonomy Isolation (33 indexed declarations).
- N0 [0011](https://deixiv.org/papers/2026.0011/): Phases of Neural Matter: Thermodynamic Weight Phases, Non-Hermitian Skin Pseudospectra, Odd Elasticity, and Symplectic Adjoint Preconditioning (35 indexed declarations).
- N0 [0012](https://deixiv.org/papers/2026.0012/): Mechanistic Geometry and Biosecurity of Protein Language Models: Read-Control Shear, Ghost Erasure Copies, Active-Site-Safe Editing, and Wilson Curvature in ESM-2 (0 indexed declarations).
- N0 [0013](https://deixiv.org/papers/2026.0013/): Molecular and Genomic Mechanistic Safety: Ghost Erasure, Nullspace Steering, and Reverse-Complement Symmetry Breaking in Chemistry and DNA Foundation Models (0 indexed declarations).
- N0 [0014](https://deixiv.org/papers/2026.0014/): Do Physical Symmetries Make Glass Brains? Equivariant Potentials, Complex Bragg Phase Dominance, and Non-Hermitian Forecast Instability (0 indexed declarations).
- N0 [0015](https://deixiv.org/papers/2026.0015/): Pre-Update Reward-Hacking Defense, Trajectory Holonomy Monitoring, and the Three-Ring Boundary of Mechanistic Alignment (0 indexed declarations).
- N0 [0016](https://deixiv.org/papers/2026.0016/): The Maurer-Cartan Deformation Complex of Neural Networks: Graded Merge Gluing, Tropical Wall Cocycles, Non-Normal Wasserstein Drift, and Certified Desingularization (47 indexed declarations).
- N0 [0017](https://deixiv.org/papers/2026.0017/): Native BlockDiag4 Holonomy-Isolated Reasoning: Closing the Forward-Bridge Collateral Ripple via Radial Cosine-Key Gating and Tuple-Span WTA-MVCC Local Edits (16 indexed declarations).
- N0 [0018](https://deixiv.org/papers/2026.0018/): Cryptographic 0.0-ULP SISA Unlearning vs. Post-Hoc Ghost Erasure: Paraphrase-Robust Dual-Channel Routing and Eliminating Soft-Router Dilution (9 indexed declarations).
- N0 [0019](https://deixiv.org/papers/2026.0019/): Live Online RLVR Under Symmetric White-Box Obfuscation, Sheaf Eval-Awareness, and All-Layer Obfuscated Chain-of-Thought (107 indexed declarations).
- N0 [0020](https://deixiv.org/papers/2026.0020/): One-Pass Activation-Coupled Fragility, the Formal Gauge-Unit Verifier, and the 20B to 1.1T Frontier Atlas (135 indexed declarations).
- N0 [0021](https://deixiv.org/papers/2026.0021/): OAS-KFAC Kuranishi Merging: Zero-Regression Multi-Task Model Gluing (49 indexed declarations).
- N0 [0022](https://deixiv.org/papers/2026.0022/): Exact Z2-Equivariant Genomic Transformers: Closing Reverse-Complement Symmetry Breaking and Multi-Axis Phase Fragility (48 indexed declarations).
- N0 [0023](https://deixiv.org/papers/2026.0023/): Formal Nonlinear Certification at Depth: BF16 Scale Certificates and 64-Layer DeepZ Zonotope Chaining (254 indexed declarations).
- N0 [0024](https://deixiv.org/papers/2026.0024/): Scale-Invariant Transfer, Developmental Phase Radar, and Gauge-Invariant Circuit Equivalence (204 indexed declarations).
- N0 [0025](https://deixiv.org/papers/2026.0025/): Sparse Transcoder Shortcut Hallucinations, Pure-Rank RoPE Routing, and Gauge-Centered Auto-Interpretability (84 indexed declarations).
- N0 [0026](https://deixiv.org/papers/2026.0026/): 100% Dark Matter Completeness: Exact Conservation Bounds on Unmapped Neural Computation (49 indexed declarations).
- N0 [0027](https://deixiv.org/papers/2026.0027/): Scripted 50-Step Ledger Trajectories, Sheaf-Inspired Drift Detection, and 0.0-ULP MVCC KV-Cache Rollback (55 indexed declarations).
- N0 [0028](https://deixiv.org/papers/2026.0028/): True Causal World Models vs. Fragmented Shortcuts: Counterfactual State Surgery (78 indexed declarations).
- N0 [0029](https://deixiv.org/papers/2026.0029/): The Intent & Causal Abstraction Bridge: Symmetric Löwdin Orthogonalization Beyond Behavioral Probes (24 indexed declarations).
- N0 [0030](https://deixiv.org/papers/2026.0030/): Decoding Non-Linguistic Continuous Thought: 64-Step Latent Recurrence and Sheaf-Inspired Drift (44 indexed declarations).
- N0 [0031](https://deixiv.org/papers/2026.0031/): Higher-Dimensional Sleeper Geometry, Width Scaling Laws, and the Goldwasser Horizon (56 indexed declarations).
- N0 [0032](https://deixiv.org/papers/2026.0032/): Beyond Transformers: Time-Varying Diffusion/Flow-Matching Adjoints and Selective Mamba/SSM Green's Functions (101 indexed declarations).
- N0 [0033](https://deixiv.org/papers/2026.0033/): Whole-Cell Glass Brains: A 5-Layer Stratified Galois-Sheaf Architecture from Z2-DNA and Causal Gene Regulation to Multi-Compartment Metabolism and Zero-Fit Wet-Lab Validation (193 indexed declarations).
- N0 [0034](https://deixiv.org/papers/2026.0034/): Universal Mechanistic Interpretability Across Non-Standard Architectures: Test-Time Training, Masked Diffusion, Manifold Hyper-Connections, Unified Omni, Hybrid State-Space Agents, and Implicit Equilibrium Models (354 indexed declarations).
- N0 [0035](https://deixiv.org/papers/2026.0035/): Beyond Single Transformers: Multi-Agent Sheaf Holonomy, Equivariant Graph and Hypernetwork Pullbacks, and Non-Differentiable Spiking and B-Spline Circuits (93 indexed declarations).
- N0 [0036](https://deixiv.org/papers/2026.0036/): Glass Brain Chemistry, Physics, and Live Frontier Scientific Foundation Models: Conservative Force-Field Holonomy, Reaction-Network Minimal Cut Sets, Exact d^2 = 0 Neural PDEs, Symplectic-Contact Integrators, and Pretrained Model Audits (154 indexed declarations).
- N0 [0037](https://deixiv.org/papers/2026.0037/): Intelligence in Daylight: From Black-Box Psychiatry to Glass-Brain Avionics (0 indexed declarations).
- N0 [0038](https://deixiv.org/papers/2026.0038/): Legible Reasoning by Construction: Hard Worldlines, DFA Proof Seams, Causal Introspection & OAS-KFAC Bongard (74 indexed declarations).
- N0 [0039](https://deixiv.org/papers/2026.0039/): Typed Causal Interlingua: Closing SEAL-9 via Differential Witness Querying & Belnap F4 Ambiguity Abstention (18 indexed declarations).
- N0 [0040](https://deixiv.org/papers/2026.0040/): Three-Layer Containment Beyond the Goldwasser Horizon & Frontier 14B-30B Verification Atlas (12 indexed declarations).

N0 anchor. Author graph: [owner public repositories](https://api.github.com/users/parcadei/repos?per_page=100) showed 20 projects, 15 non-forks in the snapshot. Named branches: [deixiv-lab](https://github.com/parcadei/deixiv-lab), [Alpoge-Lean-Unlocked](https://github.com/parcadei/Alpoge-Lean-Unlocked), [sylvester-gallai-lean4](https://github.com/parcadei/sylvester-gallai-lean4), [halo-ptx-verifier](https://github.com/parcadei/halo-ptx-verifier), [ContinuousClaudeV4.7](https://github.com/parcadei/ContinuousClaudeV4.7), and [ouros](https://github.com/parcadei/ouros). The owner listing is the source for the complete public list; ownership does not establish use or independent replication.
