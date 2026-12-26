# Portal 690 · Nibbling | H4_ML_NON_CLAUDE

**Decision.** Test the cost of shortening verified proofs on our existing model. The strongest transferable evidence is lower generation cost. The 12-point gain on related tasks drops to −0.5 points on unseen benchmarks at high effort. No training, inference, weight retrieval, publication or spend here.

## Stage A · What the release establishes

Full stripped [report](p690.html.txt) from [Base Labs](https://labs.baseten.co/articles/nibbling-open-source-post-training), [model card](card1.txt) from [HF](https://huggingface.co/baselabs/nibbling), [dataset card](card2.txt) from [HF](https://huggingface.co/datasets/baselabs/nibbling-environments). The appendix below includes every HTML table. Figures are described at published precision, without digitizing curves. HF snapshots in nibbling.json and nibbling-environments.json include revisions and complete sibling lists. Both gates deny anonymous raw files. The rendered cards remain visible. config.denied.txt and tokenizer.denied.txt record the responses. **No direct Nibbling config or task payload inspection.** Use the [parent config](https://huggingface.co/thinkingmachines/Inkling-2-Small/raw/main/config.json) and [tokenizer metadata](https://huggingface.co/thinkingmachines/Inkling-2-Small/raw/main/tokenizer_config.json) saved as base_*.json under the card's unchanged-architecture/tokenizer statement.

### Model

594B text/image Inkling 2 Small MoE, Inkling2ForConditionalGeneration. Parent model_type inkling2 vs child API inkling2_mm_model. 48 × width 4608, 48 Q / 8 KV heads of 128, five 1024-window layers then one global per six-layer attention residual block. 384 routed experts, eight selected, zero shared, intermediate 2304, route scale 8. Vision 23 × 1024, 16 heads, temporal/native patches 2/20, merge 2, projector hidden 4096. Parent MTP 5 × 4608, block 8, Markov rank 256. Parent ceiling 1,048,576 vs student run 262,144. Fast tokenizer, unpadded/padded 200058/201024, EOS 200006, child EOS <|content_model_end_sampling|>, pad <|endoftext|>. Use child API config.chat_template_jinja including SGLang tool name in header. Test serialized IDs before replay. HF counts 384,784,697,600 stored elements across BF16/F32/F8_E4M3/U8, a packed representation unsuitable for inferring logical parameter count. 24 weight shards listed only. Parent Apache-2.0, child noncommercial research restrictions including outputs and hosted use per card.

### Environment and selection

Nine distributed families, 19,884 train + 958 held out. Vendor tasks add 114 + 10, giving 19,998 + 968 over ten. audit.json counts all 20,842 distinct paths, validates every SHA256(task ID) two-hex prefix, and samples 11 metadata records. Viewer splits returned 401. Split counts come from the card, with no public per-path membership manifest. Each environment/[collection/]xx/id.tar.gz expands under tasks/id to instruction.md, task.toml, environment/ and tests/. Licenses below plus CC-BY-SA-4.0 for adapted passages and underlying repository terms for issue tasks.

Six authored families target 20–50% success, checking scaling with effort and model size. Vary shortest paths, variable counts and nonlinearities. For issue repair across seven languages retain 1,568/13,698 (739/2,661 MiMo, 663/7,364 Nebius, residual 166/3,673 Abundant). The report links SWE-rebench while the release credits V2. After noisy single reviews, fork state following each of five attempts, argue higher/lower/unchanged and jointly adjudicate 15 arguments. This audits labels, separate from training-time tests. Knowledge work uses 5,955 training prompts. HealthBench grader guards forged turns and instructions, preserves canary. MultiChallenge uses nonce fencing, injection guards and directness rubric. Both are training data. Exact verifier internals remain gated.

### Training in order

* Modified MILES full fine-tuning. Three domain GRPO teachers, then one fresh base student. No DPO or SFT stage reported for the main policy. SWE updates draw 40 issues + 8 vendor tasks × 16 attempts, randomized low through xhigh. Low/high/xhigh mean 41K → 28K and .64 → .67 on 87 tasks, xhigh 67K → 42K.
* Knowledge starts with three medium-effort subteachers, transfers across four efforts by MOPD (most gains by ~50 updates), then grader RL for brevity. Teacher low .67/1.3K vs base xhigh .53/5.4K. Matched effort +7–16 points and 6–34% fewer tokens. High authoring .46 → .70 with 40% savings, MultiChallenge .72 → .89.
* Science selects five of 18 by disagreement across four medium attempts. Medium → xhigh averaged +24K for +.02. Low/high for 250 updates then all five efforts for 192 more. Add repaired Exact Math at 350. Original four minimal/medium/xhigh gains .21/.13/.17 then .27/.20/.20. Two tries per model per effort on 440 tasks, missing grades zero.
* Final transfer uses first 48 completed groups × eight per update. See Article 2 below. No task reward. Re-evaluation uses one attempt, equal environment weight overall, pooled SWE in domain plot. High 30.7K → 18.5K, 62 → 74 vs teachers 74.7. Unseen high 45 → 44.5 at 65% tokens, xhigh 44.4 → 45.3 at 91/142 relative length. Four coding rows include three score losses. No confidence intervals or causal attribution to individual changes. No measured staleness frontier or alternative compaction ablation. Single penalty per effort stopped hard tasks early.

### Compute and systems evidence

Training Jobs CPUs orchestrate, Workstations for iteration, RL Rollouts/BIS on distributed replicas, Harbor microVM per attempt. Up to 400 B200 per run, 8–24 trainer nodes × eight, up to 40 inference replicas × eight. Maxima need not coincide. No total chip-hours, dollar budget or complete training token count. One Adam step per batch, FP32 moments offloaded to CPU streamed in 1 GiB chunks (~68 GiB expert masters + gradients/GPU, 25 GiB last-stage logits/microbatch). PP8 noninterleaved 1F1B, stages numbered as reported 1 gets seven layers, 7 gets five, others six. CP/EP within NVLink there. Layout peaks below. One quantized input per destination saved 5%, split full-attention backward ~3× faster, fused centering 157.5 → 112.8 GiB.

R3 expert IDs (two bytes each) plus top-32 scores ~1 KB/token, 4,000 concurrent, 15 GB/min. Local mmap NVMe, shared stage-specific slices and prefetch gave 652 → 254 s/update on 16-node 1024-sample offline replay. MegaMoE plus SGLang attention 1.9–3.6× decode at concurrency 64–128. Lengths 727 to 2.3M, initially discarded 39% tokens on whole-group expiry. Route predicted >2× mean to 16 vs 128 concurrency. Reported 227 vs 120 tokens/s/request and 367 vs 1500/GPU with differing prefix regimes. Standby after 1 s idle, ~80% CPU saving, illustrative 8.8/37 minutes billed.

BDN compressed XOR ~5 GB per 394 GB served. Continue decoding until application (<1 s). Median/p90/p99 sync 23.2/28.1/51.8 s vs hour-plus lag. Figure 5 over 188 updates reward .42 → peak .77, median KL .00256. Keep canonical scales and fixed-address CUTLASS 128×4 mirror (+3.8 GB/GPU) for graph reuse. Frozen 1.71B DSPARK proposes seven, bonus eighth if all accepted, residual draw on first rejection. Little acceptance change over 286 steps. Once-tuned draft +4–6% accepted/step through coding/chat KL .037/.125, +2.4% end-to-end.

## Stage B · Bare operators and Law 5

1. For trajectory i let uᵢ = qᵢ − λCᵢ model affine pricing, C = outputs + new inputs/5 + 50 × tool seconds for code, outputs alone elsewhere. λ depends on effort and sometimes environment. Exact prices, floors and wrong-answer handling outside the described cases are undisclosed. Science binary specialization for budget B < limit L is q clamp((L−C)/(L−B),0,1), initial B rewarded-length p75, manually adjusted. This hinge is only piecewise affine.
2. Maximize E[u]. Broadcast Aᵢ = uᵢ − mean(u) across generated tokens, no sequence length normalization. Distinct teacher correction centers policy scores with importance weights truncated at 2, no extra ratio clip, entropy bonus or KL penalty. Positive weight alone preserves sign but a centered gradient is a vector. The cap cannot certify small policy drift. Public reference implementation path miles/backends/training_utils/loss/hub/score_centering_loss.py in the Miles receipt is not proof of the modified run's switches.
3. On student paths maximize expected sum log(T_domain(y|s)/P(y|s)), negative trajectory reverse KL given common transitions and support. Local token advantage one fifth that log ratio on sampled token only. It can reward useful pieces of failed trajectories. Centering off in final transfer, maximum lag 16, temperature 1, constant LR 0.000002. First-finished admission and lag censoring can bias task mix even with perfect token ratios. Log attempted vs accepted counts by effort and duration. After 200K request summary while tools run, append results and continuation, wait another 32K before dropping pre-trigger history. Split into overlapping session tree with terminal reward shared. Loss masking of overlap unspecified.
4. Quantize per-forward FP32 routed masters to NVFP4 layers 0–39, MXFP8 40–47, BF16 backward products with FP32 accumulation and straight-through gradients. Replay sampled routes. On captured layer inputs router, experts and combination matched bitwise, attention still differed. For packed states x, x' recover x' = x XOR (x XOR x'). Applying a canonical delta directly to permuted bytes fails unless the delta is permutation-invariant. Refresh mirror after applying.

### ⧅ Two-point gauges and ⧇ obstructions

Turn-zero command used abstract.txt and the requested title. interpose_p690.json returned 1/7, Optimization & Quantization, matching packed/quantization and post-training. S77/S31/S67/S175d are retrieval candidates only. Architecture, biology, history, physical, pure math and governance had no hit. No evidence for evolutionary updates follows from the keyword.

* **SiliGoedel-V3.3b / SGQ4.** ⧅ Aᵢ−Aⱼ = qᵢ−qⱼ−λ(Cᵢ−Cⱼ), invariant to a common offset. For equal zero-quality attempts costing 10 and 60 at λ=1/100, raw A = (+1/4,−1/4). ⧇ With binary science hinge both wrong rewards are zero and no wrong can exceed the nonnegative mean. The counterexample applies conditionally to affine charging, never establishes an observed release bug. [Local preregistration](../sgq4_v2c/PREREG_SGQ4_V2C.json) records min(0,r−mean r) on r≤0 with 0/6,561 violations over ternary length eight. B4 uses θ₀ + .20d₂ + 2(d₄ − d₂⟨d₂,d₄⟩/⟨d₂,d₂⟩) for nonzero d₂. Orthogonal parameter merging does not implement log-ratio transfer.
* **Proposed correction.** Use independent correctness flags W, since net reward sign can mislabel costly correct answers. Project A onto sum z=0 and zᵢ≤0 for W. Then zᵢ=min(0,Aᵢ−t) on W, otherwise Aᵢ−t. Remove positive constrained entries and recompute t as remaining mean until feasible. Removal lowers the mean, so removed entries stay binding. Residual A−z = t1+μ with μ nonnegative on binding coordinates only certifies the unique Euclidean projection by convexity. All-wrong groups collapse to zero and lose relative feedback. Clip then naively recenter can reintroduce positive wrong signs. [Verifier](verify_portal690_nibbling_ops.py) uses a separate 9⁴ grid, 516 wrong positive coordinates, 378 groups losing centering under simple clipping, zero violations for either sign guard. Certificate checks KKT and binary hinges, with no empirical performance claim.
* **Portal 683 / MoEResQ / siliquant#193.** ⧅ At fixed input compare route(Q₂) vs route(Q₁) across limbs, then Q₂ vs Q₂. [Witness](../portal683_moe_router_flip/MOE_ROUTER_FLIP_SUMMARY.md) moves match 0 → 1 despite Q₂ already having 141061/43 times lower standalone error. If each logit changes by ≤ε, a gap >2ε suffices to preserve top-k. ⧇ Forced route replay hides free-running flips. Capture pre-override gaps, conditional layer differences and end-to-end drift separately. Symmetric arithmetic is a real convergence, with no evidence they used our residual algorithm.
* **Hone / Portal 682.** ⧅ Compare intermediate vs final predictions at identical prefix. [Local audit](../portal682_loop_halting/LOOP_HALTING_SUMMARY.md) has five small-step false halts and a wrong attractor. ⧇ A draft with acceptance min(1,P/Q) plus normalized (P−Q)₊ residual recovers target mass min(P,Q)+(P−Q)₊. Recurrence or early exit alone lacks this guarantee. No shared loop weights demonstrated.
* **SiliQuant.** ⧅ Compare candidate residual costs eᵀ(H+ρI)e at fixed calibration and change only ρ ([PC-WSC witness](../p670_int4_fp4_crossover/FINDINGS.md)). Mean-centered FWHT separates m=mean(x), rotates x−m1 and restores m after inverse. ⧇ Neither regularized selection nor this rotation follows from NVFP4 use. Equal quantization format alone cannot align scales, packing, accumulation or routes.

### SOP-23 · proposed upstream tests

[Publisher at audited revision](https://github.com/basetenlabs/rl-rollouts/blob/ac0c1c8f090d5d8bc483a229453a2cdfe4a2f311/publish_checkpoint.py#L365-L384) checks only key sets on full publication. Synthetic actual {a:S1,b:S2} vs declared {a:S2,b:S1} passes key equality, then encode_delta groups by the incorrect anchor. Require exact name→file equality before publish. Also pass new_dir=args.new during delta verification to activate unchanged-tensor completeness checks, or offer a strict mode. A missing changed entry can otherwise escape that local check. Static findings only. The historical wire spelling is explicitly intentional.

Authors reported query-count credit, shared verifier state, numerical equivalence errors, an absolute counting penalty replaced by relative error, FreeCAD version mismatch, and input/tool substitution. Regression suite should demand invariant grade under redundant queries and equivalent forms, isolate grader state, specify zero-target handling for relative error, pin CAD runtime, and compare equal-cost input/tool substitutions. No assertion that gated graders still fail.

### One credit decision · preregistered paired proof-budget evaluation

Use one private Baseten Training Job for inference only on one H100 80GB if authorized and covered. Use the already controlled SiliGoedel SGQ4 B4 checkpoint. Avoid gated dependencies and separate serving spend from cheap local proof checking. Highest expected information per credit because one generation produces both budget arms and directly tests deployable savings before any RL. Credit balance, expiry, eligibility and model transfer permissions unverified.

Freeze model, tokenizer, container, prompts, verifier and Lean dependency hashes before launch. Use the first 200 distinct test_pure_init IDs sorted by SHA256 of UTF-8 ID, evaluation only, no tuning. Eight independent seeds 690000+8i+j (zero-based), temperature .8, top-p .95, identical prompt, no tools. Generate once to EOS or 2048 new tokens, save first 1024 prefix for paired arm. No budget hint. Accept only complete outputs with natural EOS within arm limit and fresh sandboxed Lean verification against unchanged statement and allowed axioms. Reject truncation, malformed, timeout (60 s per proof), tamper or checker errors. No repair. This estimates hard stopping, not learned efficiency. Prefix savings are counterfactual decode tokens, not measured billing savings.

Kill before launch absent explicit spend approval, approved transfer, confirmed credits, enforceable zero cash spill and quote ≤ min(5% remaining credits, USD 25 equivalent) including startup/storage. Enforce one GPU, 60 min or budget limit whichever earlier, no retries, teardown on exit. After 8 prompts stop if projected cost/time exceeds cap, seed/hash mismatch, OOM, missing logs or verifier failure on controls. No early efficacy look. Halt on any accepted invalid proof. Incomplete run inconclusive. Primary paired pass@8 loss counts long-only solved IDs. Advance only if long ≥122/200, short loses ≤2 IDs, short ≥120/200, total decoded tokens including failures ≤75% of long, zero accepted violations. Publish neither data nor checkpoints. Report discordances, both rates and total tokens per solved ID. A pass warrants separate replication, no automatic spend.

## Public discovery ledger

[Link DAG](link_dag.json) has three roots, 67 additional direct destinations and 2,974 second-hop URLs. All 70 source pages responded HTTP 200. Edges store source, defragmented target and full href. Cross/back links are preserved separately. Scope is article and rendered card hyperlinks, then static page links and PDF URI annotations, excluding same-document anchors. Dynamic JavaScript-only links may be absent. Empty extracted link lists include the Notion shell. No author profile links on the article byline, so no inferred personal identities. [Organization list](basetenlabs_public.txt) includes 108 public repositories. [HF portfolio](portfolio.json) enumerates models/datasets/spaces/collections for baselabs 6/4/0/0 and baseten 77/0/0/14 via paginated public endpoints.

[Receipts](repo_receipts/) cover 136 repository paths including benchmark dependencies. 135 public responses, 134 distinct canonical repositories, one unresolved [404](https://github.com/abundant-ai/oddish). No inference of privacy from 404. PR arrays give number, title, head SHA and base branch. Branch maps include default. GitHub REST pagination is a moving snapshot. keyFiles is a path filter on the untruncated default tree, not a review of every code revision. Null license means no API identification. All four direct repos default to main.

| Direct link | Other branches | Open PRs | License | Relevant evidence |
|---|---:|---:|---|---|
| [Publisher](https://github.com/basetenlabs/rl-rollouts) | 0 | 0 | unidentified | publish_checkpoint.py and docs/training-loops.md |
| [Miles](https://github.com/radixark/miles) | 3211 | 957 | Apache-2.0 | score centering wrapper cited above |
| [Harbor](https://github.com/laude-institute/harbor) → harbor-framework/harbor | 259 | 701 | Apache-2.0 | src/harbor/verifier/verifier.py |
| [SWE-gen](https://github.com/abundant-ai/SWE-gen) | 16 | 2 | Apache-2.0 | collection README and language siblings |

## Reported tables

Article 3 gives high-effort scores (%) with output tokens. Card tables 2–3 use thousands of tokens, table 4 uses percent of parent high-effort length. Task ranges are preserved as published.

## Article 1 

| Environment | Task | Train | Held out |
|---|---|---|---|
| Scientific and visual reasoning |  |  |  |
| Causal Structure Lab | Recover a causal graph given a limited number of experiments | 7,564 | 113 |
| Graph Navigation | Find the cheapest route on a graph over several turns | 1,915 | 113 |
| Visual Block Counting | Count the cubes, including those obscured by other cubes | 1,662 | 113 |
| Exact Math | Solve a math problem exactly, without tools | 797 | 85 |
| Parametric CAD | Design a part in FreeCAD which we can subsequently resize | 500 | 16 |
| Knowledge work |  |  |  |
| Structured Authoring | Write a document subject to constraints on syntax, language and content | 1,016 | 150 |

## Article 2 

| Setting | Value |
|---|---|
| Student initialization | Inkling 2 Small (base) |
| Teachers | One per domain, each scoring only its own domain’s episodes |
| Environments | 10: 5 scientific and visual reasoning, 3 knowledge work, 2 software engineering |
| Episodes per update | 384 (first 48 groups to finish) |
| Teacher signal | Log-probability of the sampled token |
| β | 0.2 |
| Learning rate | 2 × 10⁻⁶, constant |
| Score centering | Off |
| Maximum lag k | 16 |
| Context | 262,144 tokens, with compaction |
| Sampling | Temperature 1.0 |

## Article 3 

| Benchmark | Tasks | Inkling 2 Small | Nibbling |
|---|---|---|---|
| SWE-bench Pro | 661 | 60.1 (53K) | 59.0 (34K) |
| SWE-Atlas RF | 65–66 | 50.0 (64K) | 44.6 (38K) |
| SWE-Atlas QnA | 123–124 | 43.1 (43K) | 40.3 (26K) |
| Terminal-Bench 4.0 | 54–55 | 16.7 (226K) | 18.2 (149K) |
| ATLAS-Finance v1.1 | 100 | 52.9 (172K) | 51.9 (121K) |
| Tau3 Banking | 97 | 37.1 (8K) | 38.1 (7K) |
| Harvey LAB | 197–200 | 80.9 (82K) | 80.1 (48K) |
| EnterpriseOps-Gym | 644–645 | 41.6 (3K) | 40.2 (3K) |
| BrokenArXiv | 51–52 | 58.8 (106K) | 64.1 (63K) |
| CritPt v2 | 48 | 52.1 (93K) | 54.2 (46K) |
| HLE-Diamond | 999 | 22.7 (30K) | 21.6 (19K) |
| ZeroBench | 434 | 41.0 (18K) | 38.2 (10K) |
| Humanity’s Sixth Sense | 430 | 30.2 (5K) | 29.8 (3K) |
| GDP.pdf v2 | 100 | 17.0 (16K) | 21.0 (11K) |
| PerceptionBench | 2,998 | 64.5 (8K) | 63.8 (4K) |

## Article 4 

| Layout | Context | Parallelism | Peak PyTorch allocated memory per GPU |
|---|---|---|---|
| 6 × B200:8 | 256K | PP6 × CP8 × EP8 | 154.1 GiB |
| 8 × B200:8 | 256K | PP8 × CP8 × EP8 | 140.7 GiB |
| 12 × B200:8 | 1M | PP4 × CP24 × EP24 | 142.6 GiB |

## nibbling 1 

| Model | Parameters | Description |
|---|---|---|
| Inkling 2 Small | 594B MoE | General-purpose base model |
| Nibbling | 594B MoE | Distilled from three domain teachers for shorter reasoning at the same or higher accuracy |

## nibbling 2 

| Effort | Inkling 2 Small | Teachers | Nibbling |
|---|---|---|---|
| Low | 55.3 (10.6K) | 68.5 (8.3K) | 69.3 (8.0K) |
| Medium | 61.7 (19.7K) | 70.6 (13.0K) | 71.0 (12.7K) |
| High | 62.0 (30.7K) | 74.7 (19.6K) | 74.0 (18.5K) |
| Xhigh | 61.3 (43.4K) | 74.0 (24.4K) | 73.8 (22.8K) |

## nibbling 3 

| Domain | Environments | Inkling 2 Small | Teacher | Nibbling |
|---|---|---|---|---|
| Scientific and visual reasoning | Visual Block Counting, Exact Math, Graph Navigation, Causal Structure Lab, Parametric CAD | 67.1 (40.4K) | 79.6 (23.9K) | 80.0 (23.9K) |
| Knowledge work | MultiChallenge, HealthBench, Structured Authoring | 55.5 (4.4K) | 71.1 (3.0K) | 68.1 (2.9K) |
| Software engineering | 77 issues and 10 cyber tasks, pooled | 67.6 (44.3K) | 68.5 (31.8K) | 75.6 (26.8K) |

## nibbling 4 

| Effort | Inkling 2 Small | Nibbling |
|---|---|---|
| Low | 38.4 (36%) | 37.8 (28%) |
| Medium | 42.5 (63%) | 41.2 (44%) |
| High | 45.0 (100%) | 44.5 (65%) |
| Xhigh | 44.4 (142%) | 45.3 (91%) |

## nibbling 5 

| Benchmark | Tasks | Inkling 2 Small | Nibbling |
|---|---|---|---|
| SWE-bench Pro | 661 | 60.1 (53K) | 59.0 (34K) |
| SWE-Atlas RF | 65–66 | 50.0 (64K) | 44.6 (38K) |
| SWE-Atlas QnA | 123–124 | 43.1 (43K) | 40.3 (26K) |
| Terminal-Bench 4.0 | 54–55 | 16.7 (226K) | 18.2 (149K) |

## nibbling-environments 1 

| Domain | Environment | Folder | Train | Held out | License |
|---|---|---|---|---|---|
| Scientific and visual reasoning | Visual Block Counting | visual-block-counting/ | 1,662 | 113 | Apache-2.0 |
|  | Exact Math | exact-math/ | 797 | 85 | Apache-2.0 |
|  | Graph Navigation | graph-navigation/ | 1,915 | 113 | Apache-2.0 |
|  | Causal Structure Lab | causal-structure-lab/ | 7,564 | 113 | Apache-2.0 |
|  | Parametric CAD | cad-parametric/ | 500 | 16 | Apache-2.0 |
| Knowledge work | HealthBench (Harbor + hardened grader) | healthbench-v1/ | 4,826 | 150 | MIT (OpenAI) |
|  | MultiChallenge (Harbor + hardened grader) | multichallenge-2603/ | 113 | 141 | CC-BY-4.0 (Scale AI) |
|  | Structured Authoring | structured-authoring/ | 1,016 | 150 | Apache-2.0 (source passages CC-BY-SA-4.0) |
| Software engineering | Issue Fixing | swe-issue-fix/ | 1,491 | 77 | Per-collection (Apache-2.0 / CC-BY-4.0; underlying repos retain original licenses) |
