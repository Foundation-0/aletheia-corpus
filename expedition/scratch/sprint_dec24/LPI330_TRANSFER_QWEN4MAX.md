# LPI-330 — Strict Law-5 Exact-Operator Transfer: Verge / Counterfactual-Harness / ACO+Bees / Speculative-Tree-Certs → ML Inference Ceiling

**Author perspective:** Qwen4Max, independent adversarial transfer auditor (not the brief's author).
**Date:** 2026-12-24. **Discipline:** Law 1 (read actual source, bounded slices), Law 5 Stage A→Stage B (zero vocabulary smuggling), brutal self-adversarial kill filter.
**Target stack:** `CrystalSpec-W2-4B` (L1) / `MLS-W4` (L3) on `Qwen3-4B` (36 layers × 7 projections = 252 linear matrices) + fused Triton `BK=128` kernel; `$129.19` war chest; local RTX 3080 Laptop 8 GiB (sm_86).

---

## 0. Executive Verdict (up front)

| Source operator | Stage B homomorphism | Verdict | Exact reason |
|---|---|---|---|
| **Verge Gate-3 Bees skeleton** (multi-site, elite forage, shrink-on-stall, abandonment sparing pinned blocks, blame-guided joint moves, negative-only refutation memory) | Offline mixed-precision/format/group/schedule co-search over 252 matrices under a **separable measured-latency knapsack** + **non-separable quality** | **CONDITIONAL SURVIVE** | Survives **only if** measured pairwise layer epistasis is real & structured (Gate A) **and** it beats greedy+2-opt at equal measured latency (Gate B). No pheromone. |
| **Verge pheromone / trails / evaporation / Physarum / electrical routing** | any | **DIE** | Blog ablation: removed; trails on unverified progress *harmed* trap blocks (Holm-significant). Re-introducing them is vocabulary smuggling. |
| **Verge Gate-0 Rayleigh-first / certified-orbit exclusion / terminal firewall** | Offline obstruction pruning + R4 receipt discipline | **SURVIVE (as discipline + bound)** | Firewall → search cannot self-certify; Rayleigh → cheap necessary-condition prune; certified orbits → **no certified symmetry exists in co-search space**, so hard orbit exclusion does NOT transfer. |
| **Counterfactual-harness gates** (`decoy_collapse`, `equivariance`, `positive_control`, `frame_parity`, `smoothed_slice_geomean`, `prereq_dag`) | Hard-zeroing verification backbone for co-search selection + L1/L3 Stage-1/2 spend gating | **SURVIVE (strongest unconditional upgrade)** | Domain-agnostic exact-`Q` predicates; literal homomorphism onto (searched-config gain vs shuffled-selection decoy) and (domain-shift equivariance). No speed claim; prevents false-positive Stage-2 spend. |
| **Track-S26 holonomy** (residual reuse, Lie-bracket observability, gauge non-identifiability) | Literal decode operator | **DIE (as operator)** | JEPA world-model theorems, not LLM decode. Transferable content = the *warning* that additive residual reuse fails under interaction (= epistasis) + paired-intervention measurement design. N0 mechanism (DiD / factorial design). |
| **Speculative-tree-certs `yield_dp.allocate` + attained fractional bound** | Online tree construction | **SURVIVE as optimality CERTIFICATE; KILLS ACO/Bees** | Verified theorem: unit-cost parent reach ≥ child reach ⇒ fractional knapsack bound **attained** ⇒ greedy-by-reach is **exactly optimal**. Witness: upper == optimum at M=6/10/16. No search can beat it. |
| **ACO+Bees + counterfactual online tree shaping** | Online decode loop | **DIE (provably dominated + overhead)** | Dominated by one-line greedy sort (theorem above). Python-side ACO > 100 µs ≫ 30 µs roofline. Even GPU-resident it cannot beat the attained bound. |
| **`_best_depth` marginal-gain stopping / `optimal_iid` termination bound** | Dynamic draft-length stopping | **SURVIVE** | Exact 1-comparison rule; verified stopping depth d=7 at α=0.85, c=0.12 (score 2.6359, declines after). <1 µs. |
| **Verge/ACO rotation / Hadamard sign-flip / codebook search** | Offline rotation optimization | **DIE** | No exact checker, no certified symmetry, no blame, no independent blocks → none of the verified-surviving structure exists. SpinQuant-style learned rotation + random Hadamard dominates. |
| **GPTQ Hessian/Cholesky certs** (KKT compensation + lattice obstruction) | Within-layer compensation | **SURVIVE (already in stack); motivates search** | Verified obstruction: greedy column order misses nearest lattice point (441/100 vs 281/100). Within-layer, NOT cross-layer epistasis. |
| **verge-stability `extremal_prices`** (price predicts basis; verifier needs neither prices nor pivot history) | Search/certificate separation | **SURVIVE (as discipline)** | Sensitivity heuristic = "prices"; held-out KL/latency = "certificate". Bad sensitivity only costs evaluations, never invalidates the verified config. |

**Bottom line:** The strongest *verified* LPI-330 upgrade is **not** a nature-inspired optimizer. It is (1) the **counterfactual-harness hard-zeroing gate backbone** (unconditional), (2) an **exact-greedy/DP-calibrated adaptive speculative tree + marginal-gain depth stopping** with per-domain α calibration (unconditional, single-digit gain, <1 µs), and (3) a **conditionally-surviving epistasis-aware Bees co-search** that must earn its place against greedy+2-opt at equal measured latency. Everything pheromone-flavored dies. Online ACO/Bees dies by theorem.

---

## 1. Sources Inspected (Law 1 — actual source, bounded slices)

| Portal | Files read | Key lines |
|---|---|---|
| math0 blog | `scratch/math0_blog_writeups/03-stripping-aco-and-bees-for-exact-proof-search.md` (full, 1 slice) | ablation table; G(K,s) theory; Failure 1–4 |
| Verge | `verge/verge/meta_search.py` (419 L, 4 slices ≤120 L); `verge/verge/meta_firewall.py` (185 L, 1 slice) | `meta_search.py:36-39,139-198,200-330,333-403`; `meta_firewall.py:24-66` |
| verge-stability | `verge-stability/verge/extremal_prices.py` (368 L, 1 slice ≤120 L) | `:1-5,108+` (price/cert separation, `verify_lp` duality gap) |
| Counterfactual track | `track-s26-.../COUNTERFACTUAL_HOLONOMY_REPORT.md` (1 slice) | Thm 1–4; residual reuse; Lie bracket; gauge |
| **counterfactual-harness** | located local clone `scratch/sprint_dec24/cfh_pr1_fix/counterfactual_harness/{gates,prereq_dag}.py` (full); built per `BRIEF_BUILD_COUNTERFACTUAL_HARNESS_OPUS56.md`, shipped `Foundation-0/counterfactual-harness` PR #1 (`SUMMARY_COUNTERFACTUAL_HARNESS_PR.md`) | `gates.py:38-120,186-230`; `prereq_dag.py:31-89` |
| Speculative tree certs | `astra-w6u-speculative-tree-certs/README.md` + `src/yield_dp.py` (full); `astra-w4y-speculative-certs/README.md` + `speculative_certs/tree.py` (full) | `yield_dp.py:13-95`; `tree.py:30-37,139-216` |
| GPTQ certs | `gptq-hessian-cholesky-quant-certs/README.md` (1 slice) | KKT Δ*; obstruction table |
| Inference stack | `gpu_async_hardware_mcp/kernels_v5.py` (226 L, header + grep); `qwen_v5.py` (grep) | `kernels_v5.py:8-10,34,78-96`; `qwen_v5.py:10,15-29,32` |
| Blueprints | `BLUEPRINT_L1_NEON.md` (full); `BLUEPRINT_L3_MISTRAL.md` (full, 2 slices). **`BLUEPRINT_L2_ASTRA.md` ABSENT** (only `council_l2_astra.log` / `prompt_council_l2_astra.txt` exist) | L1 §2.2–2.3, §3; L3 §2.4, §5 |

**Harness location note:** No standalone `counterfactual-harness` dir exists under `[REDACTED_SECRET:unix_home_path]/Projects` top level. It was built in `/tmp/counterfactual-harness`, pushed to `Foundation-0/counterfactual-harness` (PR #1, head `1eecbd94`), then `/tmp` deleted per brief. The **local working clone is `scratch/sprint_dec24/cfh_pr1_fix/`** (gates.py, prereq_dag.py, sandbox.py, perturb.py, etc.). All operator extraction below is from that clone's actual source.

---

## 2. Stage A — Bare Mathematical Operators (labels stripped, verbatim from source)

### 2.1 Verge (`meta_search.py`, `meta_firewall.py`)
Regime-gated exact-oracle search, **integers and `Fraction` only**, single terminal certificate gate. Constants (`:36-39`): `SITES,ELITE,SCOUTS,NEP,NSP = 3,1,6,8,4`; `ALPHA=4/5` (neighbourhood shrink); `STLIM,NEUTRAL_CAP,MIX_DEN = 10,5,10`.

- **Gate 0 (monotone pencil, `:90-110`):** Rayleigh-first — score each candidate by its lower bound `rayleigh(i)`, test the max-bound candidate first, then multi-mode Lakatos tightening. *Operator: analytic lower-bound ordering before any oracle call.*
- **Gate 1 (finite layer, `:139-160`):** two-stage — stage 1 test one representative per orbit key; stage 2 sweep every unvisited candidate without replacement. Hard orbit exclusion iff `certified_sound`. *Operator: symmetry-quotient sweep + sound fallback for unsound labels.*
- **Gate 2 (soft orbit, `:182-198`):** **negative-only** update `rep[keys[i]] = ratio` (`ratio = max(2, isqrt(n))`) on an **exact refutation**; sampling weight ∝ `1/rep`. Port leverage joins only when four measured predicates hold (`:120-137`). *Operator: refutation-only repulsion; no positive trail.*
- **Gate 3 (BlamedPartialRestartBees, `:200-330`):** product space `q`. `probe` pins coordinates whose block the checker certified `closed` **iff `separable_cert`** (`:225-235`). `forage` (`:249-285`) moves on `blame`-marked free coordinates, joint move size `r = min(len(pos), randint(1, ngh))`, 1/`MIX_DEN` chance to ignore blame. `recruit` (`:287-313`) shrinks radius `ngh ← max(1, ALPHA·ngh)` on stall, resets on closure growth, moves immediately on strict quotient descent. `run` (`:315-330`) keeps `SITES` sites, elite `NEP` / scout `NSP` foragers, abandons at `stag ≥ STLIM` or `dead` **sparing pinned/closed blocks**, replaces worst with best scout. *Operator: multi-site blame-guided local search with certified-block pinning, shrink-on-stall, abandonment sparing solved blocks. NO pheromone, NO score accumulation for unverified moves (class docstring `:208`).*
- **Gate 4 (`verify_terminal`, `meta_firewall.py`):** the **only** certificate exit; receives `(problem, fixed settings, proposed proof)`, **no argument for scores/sites/search state**; replays in exact arithmetic, rejects floats, checks per-goal axiom entitlement (`di1_per_goal`). `OracleFeedback` (`:24-30`) = `(defect:int≥0, blame:tuple[bool], closed:tuple[bool], separable_cert:bool, refutation_witness)`. *Operator: search cannot self-certify; exact blame + certified closure are the only feedback.*

**Blog ablation (verified survivors vs dead):** KEPT = exact checker blame, keeping solved blocks + cross-site sharing, decomposition prepass, negative-only orbit repulsion, two-stage orbit sweep. REMOVED = trail on unverified progress (significant harm on G(16,8), raw p=3.8e-6 / 1.5e-5), inter-layer trail, local evaporation, Physarum, dead-site repulsion; electrical routing OFF by default (helps S1, hurts S2 when `k_p > w`). G(K,s) theory: keeping solved blocks makes cost **linear** in K (exact mean 4020 at K=32) vs **exponential** for whole-site abandonment (≥5.9e13). Suite C: greedy blame-following **matched** full search (18/20 both) — *warning that Bees machinery may not beat simple greedy.*

### 2.2 Counterfactual-harness (`cfh_pr1_fix/counterfactual_harness/gates.py`, `prereq_dag.py`)
All arithmetic `Fraction`; **a gate that could not have failed is reported as failed** (vacuity guard).
- `decoy_collapse_gate` (`:38-72`): pass iff `|decoy − chance| ≤ ratio·(real − chance)`, `0 ≤ ratio < 1`; `real ≤ chance` ⇒ fail ("no real signal to collapse"). Else **hard-zero**.
- `equivariance_gate` (`:96-120`): pass iff `max(base − perturbed) ≤ max_drop`; missing required perturbation ⇒ fail; `max_drop ≥ base` ⇒ fail (vacuous). Else hard-zero.
- `positive_control_gate`, `frame_parity_gate` (`:123-150`): known-good must be recognised; expected frame count must match exactly.
- `smoothed_slice_geomean` (`:186-230`): clamp each slice `[nop_floor, physical_ceiling] → [0,1]`, score = `∏(s_i+eps)^{1/n} − eps` (eps=1/20), **× int(all gates passed)**; exact integer-Newton root for decimal floor.
- `score_prerequisite_dag` (`prereq_dag.py:31-89`): milestone credit = `weight·score` iff **all prerequisites verified**, else 0; one failed upstream removes all downstream credit; `ungrounded` lists met-but-ungrounded milestones.

### 2.3 Speculative-tree-certs (`astra-w6u/src/yield_dp.py`, `astra-w4y/speculative_certs/tree.py`)
- Rejection law: `β = Σ min(p_x,q_x) = 1 − TV(p,q)`; residual `r_x = (p_x−q_x)_+ / (1−β)`; output `m_x + (1−β)r_x = p_x` **exactly**.
- `allocate(parents, masses, budget, costs)` (`yield_dp.py:13-95`): reach `w_0=1, w_j = w_i·a_j`; `E_0 = Σ w_i`; exact-cost subtree DP merge (omit child or add one exact-cost entry), `O(|T|B²)` rational ops; tie → lower spend → smaller bitset. **Fractional knapsack upper bound** drops ancestry, buys in decreasing `reach/cost` (`:78-87`). Prefix-witness + bound-consistency checks (`:89-94`).
- **Attained-bound theorem (w6u README "Yield and budget"):** *"For unit costs a parent always has at least its child's weight, so a topological tie break makes this bound attainable."* Weighted counterexample: cost-3 parent blocks cost-1 child at budget 2 → optimum 7/5, relaxed bound 9/5 (**not** attained).
- `iid_expected(α,γ) = (1−α^{γ+1})/(1−α)` (`tree.py:30-37`). `_best_depth` (`:139-160`): adding level d gains `survival[d]`, costs `c·k^d`; gains weakly decrease, costs weakly increase ⇒ **once marginal gain cannot improve the average, stop** (exact). `optimal_iid` (`:186-216`): all-accepted ceiling bounds every larger width ⇒ width search terminates; `c·k ≥ 1` ⇒ even level 1 cannot beat baseline.

### 2.4 GPTQ certs / verge-stability / inference stack
- GPTQ KKT: `Δ* = −δ·G_{:,q}/G_{qq}`, cost `δ²/(2G_{qq})`; **obstruction:** left-to-right 441/100, descending-diag 301/100, min-OBQ 501/100 vs exhaustive lattice minimum **281/100** — greedy column order is provably suboptimal *within a layer*.
- `extremal_prices.py:1-5`: *"A finite pool of bids predicts a basis. Inaccurate predictions only cost pivots. The verifiers need neither prices nor the solver's pivot history."* `verify_lp` checks signs/equalities/**duality gap** on original data.
- Stack: `kernels_v5.py:34` W4 dequant `(code|0x6400) bitcast fp16 − 1031.0 = code−7` (codes 0..14 → −7..7); `:78-96` `_gemv` B=1 stride 16, 8 fp32 accumulators; `:8-10` `_linear` B≥2 `BM/BN/BK/SPLIT` constexpr, `tl.dot`. `qwen_v5.py:10` `PROTECTED=(0,26,27)` (28-layer 1.5B; 4B generalizes to {L0,L34,L35}); `:15-29` `inverse_factor` Hadamard→damped Gram (0.01·mean diag)→reverse Cholesky→`R=inv(U)`, `G⁻¹=RᵀR`; `:32` `gptq` per-128-panel. L1: 2.29 bpw, 1.24 GB target + 83.8 MB W4 16K-vocab drafter, depth-5 **16-node** tree (M=16 in one `tl.dot`). L3 §2.4: speedup `E[τ]/(γc+1)`, c=0.10–0.20, α target ≥0.80.

---

## 3. Stage B — Exact Inference Homomorphism (both regimes tested)

### 3.1 Offline Co-Design (zero decode-loop overhead)

**State space.** `x ∈ ∏_{k=1}^{252} {Q2_4level, Q3, W4} × {g64,g128} × {Had-block 64,128} × {(BM,BN,BK,warps,stages)}`. This is a `COMBINATORIAL_PRODUCT` → Verge **Gate 3**.

**The exact structural cleavage (this is the whole game):**
- **Latency is SEPARABLE.** At fixed batch, decode time = `Σ_k t(format_k, schedule_k)` + attention/norm overhead. Each matmul's kernel time is independent of other layers' weight formats (fusion boundaries aside). This is a **certified separable knapsack constraint** — the one piece of exact structure the co-search space genuinely has.
- **Quality is NON-separable.** KL/PPL of a joint config ≠ Σ per-layer KL, because quantizing `L_j` changes the input distribution to `L_k` (residual-stream coupling). This is **epistasis**.

**Homomorphism map (exact, not metaphor):**
| Verge operator | Co-search instance | Status |
|---|---|---|
| product-space Bees | format/group/schedule assignment | valid |
| `blame` feedback | per-matrix error attribution from GPTQ feedback / per-layer KL gradient | **approximate, NOT certified** (GPTQ certs give within-layer KKT, not cross-layer blame) |
| `closed` + `separable_cert` pinning | Jacobian islands {L0,L34,L35} locked W4 | **empirical, NOT a certified solved block** — pinning is a heuristic prior, must be ablated |
| negative-only refutation memory | drop configs whose measured KL exceeds budget | valid (measured refutation) |
| certified orbit exclusion | — | **NO certified symmetry** (Hadamard is orthogonal but per-group scales + finite precision break exact equivalence) → hard orbit exclusion does NOT transfer |
| terminal firewall | held-out re-eval in fresh process, preregistered thresholds, R4 receipt | valid (discipline) |
| Rayleigh-first lower bound | per-format SQNR/MSE floor prune (e.g. 4-level Q2 MSE 0.11996 vs ternary 0.19205) | valid as **cheap necessary-condition** prune, NOT a sharp KL certificate |

**Where greedy provably FAILS (the only justification for search):** greedy sensitivity knapsack (AWQ/HAWQ-v3/SqueezeLLM-ILP) assumes **additive** quality. If pairwise epistasis `E({j,k}) = KL({j,k}) − KL({j}) − KL({k})` is non-zero and structured (adjacent-layer compensation), the additive relaxation is wrong and greedy mis-allocates bits. The GPTQ obstruction (441/100 vs 281/100) is a *verified within-layer* witness that greedy compensation misses the lattice optimum — suggestive, but **not** a cross-layer proof.

**Where greedy provably MATCHES (the kill condition):** if quality is additive, the **fractional-knapsack upper bound is attained** (same theorem as §3.2, applied to the additive quality relaxation) ⇒ greedy-by-sensitivity-per-byte is optimal ⇒ **no metaheuristic can beat it**. The blog's Suite C (greedy blame matched full search 18/20) is the empirical echo. Therefore:

> **Offline transfer survives IFF measured epistasis breaks additivity AND Bees beats greedy+2-opt at equal measured latency. Otherwise ship greedy (N0, already prior art).**

**Track-S26 connection (honest N0):** residual reuse `ẑ_RR(a') = z_obs(a) + μ(a') − μ(a)` is *exactly* "predict joint-config KL from single-layer KLs" (DiD). Track-S26 Thm 3 proves it fails when the Lie bracket `[X_a,X_ε] ≠ 0` / self-advection `Dg·g ≠ 0`. The quantization analog: `[quantize L_j, quantize L_k] ≠ 0` **is** epistasis. The 2-step commutator extrapolation → paired intervention inclusion-exclusion. This is classical factorial design (N0); our contribution is the **exact-`Q` hard-zeroing measurement protocol** (harness gates), not a new estimator.

### 3.2 Online Decode-Loop (strict overhead roofline) — THE DECISIVE KILL

**Proposed (brief):** ACO+Bees+counterfactual dynamic tree shaping, per-context pheromone calibration of α(h,H), <30 µs GPU.

**Bare-operator test.** Online tree construction = choose prefix-closed subtree maximizing `E[L] = Σ reach(node)` under verify budget M (=16, one `tl.dot` tile) with draft cost `c·depth` (batched tree drafting: all nodes at a depth are one drafter pass). For fixed depth, this is **exactly `yield_dp.allocate` with unit costs**.

**Verified theorem kills the metaheuristic.** w6u README: unit-cost parent reach ≥ child reach (mass ≤ 1) ⇒ fractional knapsack order respects ancestry ⇒ **bound attained ⇒ greedy-by-reach with ancestor closure is EXACTLY optimal.** Read-only rational witness (`yield_dp.allocate`, heavy-tailed profile top .70 / 2nd .08 / 3rd .03, β=.81, chain depth 6 + leaf forks, 19-node superset):

| budget M | DP optimum E[L] | fractional upper | attained? | nodes |
|---|---|---|---|---|
| 6 | 3058819/1000000 = 3.0588 | 3.0588 | **YES** | 7 |
| 10 | 3264019/1000000 = 3.2640 | 3.2640 | **YES** | 11 |
| 16 | 16850513/5000000 = 3.3701 | 3.3701 | **YES** | 17 |

- **DP vs static fixed 16-node tree:** 3.3701 vs 3.2462 → **+0.1239 tokens = +3.82%**.
- **Low-confidence profile** (top .50 / 2nd .15 / 3rd .08): DP16 2.4300 vs static 2.4144 → **+0.65%**, upper == optimum again.

> **Conclusion:** under unit verify-budget the optimum is attained by a one-line greedy sort. **ACO, Bees, pheromone, counterfactual tree search cannot beat it — provably.** Python-side ACO is >100 µs ≫ 30 µs roofline (instant kill); even a GPU-resident metaheuristic is dominated by the attained bound. **KILL.**

**What DOES survive online (the real, modest lever):**
1. **Per-domain / per-depth α(h,H) calibration → greedy/DP tree shape.** Offline: measure α profiles (math/code/chat × depth) from the trained W4 drafter; run `allocate`/greedy to emit optimal shapes per (domain, α-bucket, M). Online: **table lookup (<1 µs)** + prefix closure. This adapts the tree to the *actual* mass profile, beating a single static EAGLE-3 tree on **mixed-domain** workloads. Gain = the +0.65–3.8% witnessed (single-digit, honest). In-domain gain ≈ 0 if the static tree was already tuned to that domain.
2. **Marginal-gain depth stopping (`_best_depth`).** Exact rule: stop adding depth when `survival[d+1]/(c·k^{d+1})` cannot improve `E/(1+c·depth)`. Witness α=17/20, c=3/25: score peaks at **d=7 (2.6359)**, declines d=8 (2.6135). Online: **1 comparison (<1 µs)**. This is the verified "obstruction certificate" the brief asks for — but it is the standard optimal-stopping condition (N0/N1: SpecDec++-class adaptive draft length), our contribution is the exact verified implementation + calibration.
3. **Overhead roofline:** lookup + comparison < 2 µs total vs 30 µs budget → **passes by >15×**. A GPU-resident greedy sort of ≤16 nodes is <5 µs if done online. CUDA-graph capture (L3 §2.5) removes launch overhead.

**Honest cost-model caveat:** the attained-bound theorem holds for **unit** verify cost. It breaks if verify cost is non-linear in M or draft cost is per-node (w4y weighted counterexample: optimum 7/5 < bound 9/5). In our weight-bound B=1 stack verify cost ≈ constant for M≤16 ⇒ unit ⇒ theorem applies. At B≥8 speculation decays to 1 (L3 §1.5) and the tree lever is irrelevant (regime dispatch: dense W4 gemm).

### 3.3 Third Operator? (rotation / codebook / curriculum)
- **Hadamard sign-flip / rotation / codebook search via Verge/ACO: DIE.** No exact checker (quantization MSE is float, no certificate), no certified symmetry, no blame, no independent blocks. The blog's open question ("whether a trail earns its place when no symmetry or independent block is known") is exactly this regime — and the verified answer is that *exact structure won where it existed; without it, nothing was detected*. SpinQuant-style learned rotation + random Hadamard (already in `inverse_factor`) dominates. The discrete rotation-block-size choice is already inside the §3.1 co-search; a separate sign-flip search adds nothing verified.
- **Distillation curriculum / hard-token mining ($87 Nebius): MODEST, gates only.** The harness gates transfer as a **spend-control probe**: before $83 corpus spend, a $2 probe tests whether teacher-trajectory selection beats a random subset of equal size (`decoy_collapse_gate`) and survives domain shift (`equivariance_gate`). The mining itself is standard (N0); the verified contribution is the hard-zeroing gate that kills a vacuous selection signal before dollars are committed. `prereq_dag` gates Stage-2 credit on Stage-1 verification.

---

## 4. Brutal Kill Filter (self-adversarial audit, exact conditions)

| Transfer | Kill condition (exact) | Disposition |
|---|---|---|
| Online ACO/Bees/pheromone tree | unit verify cost ⇒ fractional bound attained ⇒ greedy optimal (theorem + witness upper==optimum); Python ACO >100 µs > 30 µs | **KILLED (provably dominated + overhead)** |
| Pheromone trails / evaporation / Physarum / routing | blog ablation removed; trails harmed traps (Holm-sig) | **KILLED (smuggling)** |
| Verge rotation/sign-flip/codebook search | no certified symmetry / checker / blame / blocks | **KILLED** |
| Track-S26 holonomy as decode operator | JEPA theorems ≠ LLM decode; only measurement-design transfer | **KILLED as operator; N0 design survives** |
| Offline Bees co-search | **IF** Gate A epistasis < threshold OR Gate B fails to beat greedy+2-opt at equal measured latency | **CONDITIONAL — killed if additive** |
| Hard orbit exclusion offline | no certified symmetry in format space | **KILLED (two-stage/soft at best)** |
| Certified-block pinning of islands | islands empirical, not `separable_cert` | **DOWNGRADED to heuristic prior; must ablate** |
| Greedy sensitivity knapsack | additive quality ⇒ attained bound ⇒ optimal | **SURVIVES as the baseline to beat** |
| Adaptive tree (greedy/DP-calibrated) + depth stopping | always valid; <2 µs; single-digit gain | **SURVIVES** |
| Harness gates + prereq-DAG spend gating | domain-agnostic exact predicates | **SURVIVES (strongest unconditional)** |

**Sharp condition where greedy fails (the only search justification):** non-additive pairwise/multi-layer epistasis `E({j,k}) ≠ 0` structured by residual-stream adjacency, OR non-separable Triton latency curves (fusion/schedule coupling). Both are **empirical measurements**, not assumptions. Gate A measures the first; the latency model measures the second.

---

## 5. The Strongest Verified LPI-330 Upgrade (what ships)

**Package name:** `Verified-Transfer Inference Layer` (braided onto CrystalSpec-W2-4B / MLS-W4, not a replacement).

1. **`cfh-gates` backbone (unconditional, N1).** Wrap L1/L3 Stage-1/2 evaluation in `counterfactual_harness.gates`:
   - `decoy_collapse_gate(real=searched-config KL gain, decoy=shuffled-layer-selection KL gain, ratio=1/2)` — kills vacuous sensitivity signals.
   - `equivariance_gate(base=in-domain gain, perturbed={math→code, code→chat, chat→math}, max_drop=…)` — kills domain-overfit configs.
   - `positive_control_gate` (known-good W4 config must score), `frame_parity_gate` (all 600 seqs scored).
   - `smoothed_slice_geomean` over {WT2 PPL, GSM8K, HumanEval, code-KL} slices so one weak slice cannot hide.
   - `score_prerequisite_dag`: Stage-2 spend credit = 0 unless Stage-1 gates verified. Exact-`Q` receipts, R4 3-mode parity.
2. **`exact-tree` adaptive speculation (unconditional, N1).** Offline per-domain α(h,H) calibration → `yield_dp.allocate`/greedy optimal shapes per (domain, α-bucket, M=16) + `_best_depth` stopping. Online <2 µs lookup + comparison, CUDA-graph captured. Publish the **attained-bound optimality certificate** alongside (a verified "this tree is optimal for this mass profile" claim no static EAGLE-3 release makes). Expected **+0.65–3.8% τ** on mixed-domain at equal M (witnessed), ~0 in-domain.
3. **`epistasis-co-search` (CONDITIONAL, N1/N2).** Verge Gate-3 Bees skeleton (blame-guided joint moves, pinned-island prior, negative-only refutation memory, shrink-on-stall, abandonment sparing pinned) over the 252-matrix product space under separable measured-latency knapsack. **Ships only if Gate A + Gate B pass.** Beats hand-picked {L0,L34,L35} + greedy sensitivity IFF epistasis is real. Target **0.2–0.5 PPL WT2 at equal 2.29 bpw / equal measured latency**, or **0.05–0.15 bpw savings at equal PPL** (hypothesis, gated).
4. **Killed:** all pheromone; online ACO/Bees; rotation/sign-flip search; holonomy-as-operator; residual bit-plane self-spec (already dead, L1 §1 / L3 §1.4).

**Why this is the strongest *verified* upgrade:** items 1–2 are unconditionally valid (no epistasis assumption), cheap, and carry exact optimality/verification certificates. Item 3 is the high-reward arm, falsified before Stage-2 dollars. This maximizes expected verified gain per dollar and honors Law 5 (no metaphor survives).

---

## 6. Stage-1 Kill Gate (≤ $1.00, $0 local + ≤ $0.85 Modal, R4-verifiable)

Pre-register thresholds (SHA-256 before launch), matched nulls mandatory, no post-hoc relaxation. All receipts via `counterfactual_harness.gates` (exact `Q`), 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error` byte-identical), ≥12 planted faults caught, 0 bare asserts.

### Gate A — Epistasis reality ($0 local RTX 3080, ≤10 min, Qwen3-1.7B FP16 fits 8 GiB)
- W4-quantize single layers on 6 candidates {L0,L1,L17,L18,L34,L35}; measure KL vs FP16 on 64 held-out seqs for all 6 singles + 15 pairs + 15 **random non-adjacent decoy pairs**.
- `E({j,k}) = KL({j,k}) − KL({j}) − KL({k})`. `real = mean|E|` adjacent; `decoy = mean|E|` random.
- **PASS** iff `real ≥ 0.05 nats` AND `decoy_collapse_gate(real, decoy, ratio=1/2)` passes (decoy ≤ ½·real). **KILL offline Bees transfer** if fail → ship greedy sensitivity knapsack (N0). *This is the literal counterfactual-harness decoy gate on layer selection.*

### Gate B — Co-search beats greedy+2-opt (≤$0.85 Modal L40S 22 min, or $0 local on 1.7B, ≤15 min)
- Reduced space: 12 layers × {Q2,W4} × {g64,g128} (or full 252 × 3 formats if kernel ready). Measure per-format kernel latency once; latency(config) = Σ (separable). Fix latency budget L* = hand-picked-island config latency.
- Arms at **equal measured latency**: (a) greedy sensitivity knapsack, (b) greedy+2-opt pairwise repair, (c) Verge-Bees co-search. 20 paired seeds, KL/PPL on 64 seqs.
- **PASS** iff `KL(c) ≤ KL(a) − 0.10 nats` AND `KL(c) ≤ KL(b) − 0.03 nats`, exact two-sided sign-flip Holm p<0.05. **KILL** if fail → ship (b) or (a). *Bees must beat the simpler 2-opt baseline, not just greedy — blog Suite C warning.*

### Gate C — Adaptive tree beats static ($0 marginal, exact rational, piggyback L3 Stage-1 α telemetry)
- From L3 Stage-1 measured per-domain α(h,H) profiles, compute `yield_dp.allocate`/greedy optimal tree vs static EAGLE-3 tree at M=16, per domain + mixed mixture.
- **PASS** iff mixed-domain `E[τ]` gain ≥ **+5%** AND online overhead < **30 µs** (CUDA-event timed lookup+comparison; target <2 µs). **KILL online transfer** if gain <5% → ship static tree (still lossless). *Witness already shows +3.8% high-conf / +0.65% low-conf, so this gate is genuinely at risk of killing — honest.*
- **Total: $0 local + ≤$0.85 Modal = ≤$0.85 < $1.00.** Gates A/C are $0; B reuses L3's $0.85 L40S slot. No new cloud spend before L1/L3 Stage-1 passes.

---

## 7. Exact Expected Gain (honest, conditional)

| Lever | Gain | Evidence | Condition |
|---|---|---|---|
| Adaptive tree (mixed-domain) | **+0.65–3.8% τ** at M=16 → ~+0.5–3% E2E tok/s B=1 | rational witness §3.2 (DP16 3.3701 vs static 3.2462; low-conf 2.4300 vs 2.4144) | Gate C ≥5% may KILL; in-domain ≈0 |
| Depth stopping | optimal d=7 vs blueprint d=5 at α=.85,c=.12 (score 2.6359 vs 2.5952, **+1.6%**) | exact `_best_depth` witness | always valid |
| Offline co-search | **0.2–0.5 PPL WT2** at equal 2.29 bpw, OR **0.05–0.15 bpw** at equal PPL → ~2–5% tok/s at equal quality | HYPOTHESIS | Gate A epistasis + Gate B margin |
| Harness gates | **$0 speed**; avoids wasting $29.50+ Stage-2 on a decoy-failing config | exact hard-zeroing | unconditional |
| Online ACO/Bees | **0 (negative after overhead)** | attained-bound theorem | KILLED |

**Stacked honest ceiling:** L3's ≥7× E2E vs FP16 AR is unchanged in headline; LPI-330 adds a **verified single-digit % tree refinement + conditional co-search quality headroom + a hard-zeroing verification backbone**, not a new multiplier. Any claim of "ACO/Bees gives 20%+ decode speedup" is falsified by the attained-bound theorem and must not be made.

---

## 8. Honest N0/N1/N2 & Risks

- **N0:** greedy sensitivity knapsack (AWQ/HAWQ/SqueezeLLM); adaptive draft length (SpecDec++); rejection sampling / speculative tree yield (Leviathan et al.); DiD / factorial epistasis measurement; learned rotation (SpinQuant).
- **N1 (verified local synthesis):** attained-bound **optimality certificate** shipped with the adaptive tree; exact-`Q` hard-zeroing gate backbone on inference co-search; per-domain α-calibrated greedy/DP tree with <2 µs verified overhead; epistasis-gated Bees co-search with measured-latency knapsack.
- **N2 (conditional):** epistasis-aware co-search beating greedy+2-opt at equal measured latency **only if** Gate A+B pass and no prior (HAWQ-v3 ILP, SqueezeLLM) already captures the same non-additive effect. Downgrade to N1 if matched.
- **Risks:** (1) epistasis negligible → offline arm dies (Gate A catches, $0). (2) tree gain <5% → online arm dies (Gate C catches, $0). (3) Bees ≈ 2-opt → ship simpler (Gate B catches). (4) islands pinning is empirical not certified → must ablate pinning in Gate B. (5) non-unit verify cost at large M breaks attained-bound theorem → re-derive DP for the actual cost curve before claiming optimality. (6) local 1.7B epistasis may not transfer to 4B → Gate B confirms on 4B W4 manifold.

---

## 9. Receipt

- Sources: §1 (all bounded ≤400 L/slice; Verge ≤120 L/slice per brief). `BLUEPRINT_L2_ASTRA.md` confirmed absent.
- Harness operators extracted from local clone `cfh_pr1_fix/counterfactual_harness/` (shipped `Foundation-0/counterfactual-harness` PR #1).
- Rational witnesses computed read-only via `astra-w6u-speculative-tree-certs/src/yield_dp.py` (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`), no files written by the computation.
- Verdict: **online ACO/Bees KILLED by theorem; pheromone KILLED by ablation; rotation search KILLED (no structure); offline Bees CONDITIONAL; harness gates + exact adaptive tree + depth stopping SURVIVE as the strongest verified upgrade.** Stage-1 ≤$0.85 falsifies all conditional arms before Stage-2 dollars.
