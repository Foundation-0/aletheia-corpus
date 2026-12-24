# LPI-330: Exact-Operator Transfer — Verge, Counterfactual-Harness, & ACO+Bees Metaheuristics -> Optimal ML Inference

## PI Directive (2026-12-24, LPI-330)
Investigate applying our own proven math & proof-search optimization engines — specifically **Verge**, **counterfactual-harness**, and our **ACO + Bees Algorithm** convergence from our `math0` blog write-up (plus any adjacent formal certs in `speculative-tree-certs` / `gptq-hessian-cholesky-quant-certs`) — directly to our ML inference-ceiling attack (`CrystalSpec-W2-4B` / `MLS-W4` on `Qwen3-4B` + fused Triton `BK=128` kernel, `$129.19` war chest).

## Primary Portals to Inspect Directly (Law 1 — Read Actual Source, Bounded Slices!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/03-stripping-aco-and-bees-for-exact-proof-search.md` (the exact math0 blog write-up on stripping ACO + Bees + Verge for exact search).
2. `[REDACTED_SECRET:unix_home_path]/Projects/verge` and `[REDACTED_SECRET:unix_home_path]/Projects/verge-stability` (inspect core search/obstruction/pheromone/bees/budget modules; bounded slices `<=120L`).
3. Counterfactual-harness / counterfactual sensitivity modules: check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s26-counterfactual-world-models-holonomy/` AND locate any `counterfactual-harness` directory under `[REDACTED_SECRET:unix_home_path]/Projects` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition` (or `gh repo list ahrazzle` / `Foundation-0` / `siliconcordat` / `Moissanite-Labs` if needed, bounded).
4. Our existing formal inference/speculation certs:
   - `[REDACTED_SECRET:unix_home_path]/Projects/astra-w6u-speculative-tree-certs`
   - `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4y-speculative-certs`
   - `[REDACTED_SECRET:unix_home_path]/Projects/gptq-hessian-cholesky-quant-certs`
5. Our just-landed inference blueprints:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/BLUEPRINT_L1_NEON.md` (`CrystalSpec-W2-4B`: `Q2 {-3,-1,+1,+3}` + `{L0,L34,L35}` W4 islands + W4 16K-vocab 1L tree drafter)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/BLUEPRINT_L3_MISTRAL.md` (`MLS-W4`: `W4A16_g128` + manifold-locked W4 drafter)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/BLUEPRINT_L2_ASTRA.md` (if present by the time you read)

## Strict Law-5 Discipline (Stage A -> Stage B — ZERO Vocabulary Smuggling!)
Do NOT metaphorically rename standard heuristics as "ants" or "bees." For EACH technique (`Verge`, `counterfactual-harness`, `ACO+Bees` from the math0 blog, and `speculative-tree-certs`), perform the 4-Step Bare-Form Transfer Test:
1. **Stage A (Strip Labels):** Extract the exact bare mathematical operator (objective, state space, pheromone/elite/scout update rule, obstruction/counterfactual certificate, pruning condition) verbatim from the source code/writeup.
2. **Stage B (Exact Inference Homomorphism):** Map that EXACT operator onto a real, unsolved bottleneck in our `CrystalSpec-W2` / `MLS-W4` inference stack — test BOTH regimes:
   - **Offline Co-Design (Zero Decode-Loop Overhead!):**
     - **Mixed-Precision + Format + Group-Size + Rotation-Block + Triton-Schedule Co-Search** over the `36 × 7 = 252` linear matrices of `Qwen3-4B` (choosing `Q2 {-3,-1,+1,+3}` vs `Q3` vs `W4`, Hadamard block size, group size `g64/g128`, AND `(BM, BN, BK, warps, stages)`):
       - Can **Counterfactual-Harness** detect **pairwise/multi-layer compensation & epistasis** (where greedy per-layer Hessian diagonal fails — e.g. quantizing `L_k` and `L_{k+1}` jointly vs separately) via paired counterfactual KL / task-flip interventions?
       - Can **Verge + ACO/Bees** (dual pheromone + elite-site local patch search + scout exploration + obstruction/lower-bound pruning) beat naive `{L0, L34, L35}` hand-picked islands AND standard greedy sensitivity (AWQ/GPTQ/HAWQ-v3/SqueezeLLM ILP) by a measurable margin on `(KL / PPL / GSM8K)` at **EXACT EQUAL MEASURED GPU LATENCY** (not proxy bit-count!)?
   - **Online Decode-Loop Optimization (Must Pass Strict Overhead Roofline!):**
     - **ACO + Bees + Counterfactual Speculative Tree Construction:** Standard EAGLE-3 uses a fixed static tree or greedy top-k expansion. Can our stripped ACO/Bees operator + `speculative-tree-certs` exact optimal tree theorem dynamically shape the speculative verification tree (depth vs width, elite paths vs scout forks, per-context/per-domain pheromone calibration of conditional acceptance `alpha(h, H)`) in **`< 30 microseconds` on GPU** (strictly cheaper than 1% of a draft step!) to beat static EAGLE-3 trees on expected accepted tokens `tau` at fixed verify budget `M`?
     - **Counterfactual Early-Exit / Dynamic Draft-Length Stopping (`Verge` obstruction certificate):** Stopping drafting immediately when a counterfactual/lower-bound certificate proves marginal `E[delta tau] / delta_t` drops below verify-and-advance!
   - **Wait — Is There a 3rd Operator?** (e.g., applying Verge/ACO+Bees to **Quantization Rotation / Codebook / Hadamard Sign-Flip Optimization** or **Distillation Curriculum / Hard-Token Mining** over our `$87` Nebius Token Factory budget so every Nebius dollar maximizes student-draft KL closure!)
3. **Brutal Kill Filter (Self-Adversarial Audit):**
   - Kill ANY transfer that is slower than its own compute overhead (e.g., Python-side ACO inside the token loop -> instant kill unless GPU-resident `< 30 us`), or where simple greedy/DP/knapsack provably matches ACO+Bees (state exact conditions where greedy fails — e.g., non-additive pairwise layer epistasis or non-separable Triton latency curves!).
4. **Concrete `$0` Local (RTX 3080) or `<= $1.00` Modal Stage-1 Kill Gate:**
   - Specify the exact falsifiable experiment (matched greedy/static/uniform baselines, exact metric, pass/kill numerical threshold, `R4`-verifiable) that proves whether the `LPI-330` math-to-inference transfer delivers real net gain BEFORE committing Stage-2 dollars!
