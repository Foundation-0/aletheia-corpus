# Wave-34 Portal Excavation — Track B Report
## OpiniMARL · arXiv 2606.07487v2 · arXiv 2602.04870v1 · TRMP

**Schema:** `aletheia.wave34.track_b.excavation.v1`
**Date:** 2026-12-01 · **Agent:** single-agent (no subagents) · **Mode:** public-only, Own-Terms-First (Law 5), default-N0 (Law 4)
**Companion artifacts:** `WAVE34_OPINIMARL_TRMP_DAG.json` (cycle-safe link DAG), `WAVE34_OPINIMARL_TRMP_INTERPOSE.json` (Turn-0 gate)
**Workdir:** `scratch/WAVE34_OPINIMARL_TRMP/` (all fetched HTML, extracted text, source snapshots, helper scripts)

---

## 0. Executive summary & headline findings

1. **Portal-pairing mismatch (corrected).** The assigned `arXiv 2602.04870v1` is **"Multi-Head LatentMoE and Head Parallel"** (Cui, Jackson, Herrera, Tárano, Kerner — Arizona State / Kerner Lab, cs.CL, 04 Feb 2026), **not** a "tiny recursive message passing" paper. The repo `rel-int/TRMP` implements a *different* paper: **"Tiny Recursive Message Passing"**, **arXiv 2610.18649v1** (Salvatori, Forasassi, Toumi, de Felice — Relational Intelligence / TU Wien / Oxford, NeurIPS 2026, 13 Oct 2026), discovered via the TRMP README citation and **fully excavated** as a promoted depth-2 portal. Both papers are covered below.
2. **The rel-int portfolio is already inside the expedition's verified formalization program.** `rel-int/CircularEP` (arXiv 2611.27610, same authors Salvatori & Forasassi) is the *exact subject* of **track-s76-circular-pc-loop-schur-holonomy** — a verified **N1** audit with **19 kernel-checked Lean 4.36.0 theorems**, pure-ℤ/ℚ oracles, and a live anchor on `rel-int/CircularEP` commit `ba2f9b87`. Shared operator tags with `Foundation-0/bayt-al-hikma` (verified cert): `banach_cubic_contraction`, `lean4_pure_init`, `formal_statement_fidelity`, `two_clock_witness`. This is a **confirmed genuine SOP-16 bridge**, not an analogy.
3. **discopy-next ships a pure Lean 4 e-graph model + differential testing** whose `Audit.lean` rejects `sorry`, `native_decide`, and any axiom beyond `propext`/`Quot.sound`/`Classical.choice` — *the expedition's own verification discipline*. It is a ready-made vehicle for new TRMP lattice/odds-identity theorems (BSD-3-Clause + CONTRIBUTING.md).
4. **SOP-9 audit:** both `flipbagels/OpiniMARL` and `rel-int/TRMP` have **only `main`, zero PRs (open or closed)** — no hidden branches/PRs.
5. **License asymmetry (SOP-23 gate):** OpiniMARL = **MIT** (PR-eligible); discopy-next = **BSD-3-Clause** (PR-eligible, CONTRIBUTING rules); **TRMP = NO LICENSE** (all-rights-reserved by default → **code contribution obstructed**; issues-only until a license/permission is granted).
6. **Concrete bugs found** in OpiniMARL (entropy NaN, misplaced LayerNorm ×3 heads, train/eval NUM_ENVS reshape crash, BA m=1 NaN, attention-reshape layout assumption, ground-truth off-by-one) and TRMP (silent dropped state cotangents in custom backward; stale-pack edge case). Detailed in §6.
7. **Interposition:** 6/7 pillars hit by the official tool; `pure_math_formal` scored 0 **by lexical regex** (its anchors require literal "Nash equilibrium"/"Lean 4"/"axiom"/"Laplacian") yet has **genuine** formalization transfers confirmed manually (§5). Two **vocabulary-collision obstructions** recorded ("lattice", "contraction") per Law 5.

---

## 1. Portal 1 — Blog: lukasseier.com/blog/opinimarl/

- **Fetch:** HTTP 200, 51,290 B HTML → `blog.txt` (10,472 chars), `blog.links.json` (25 links, 8 images). SHA-256 prefix of HTML: see DAG node `P1_blog_opinimarl`.
- **Author:** Lukas Seier (Oxford, FLAIR lab; GitHub `flipbagels`; site `lukasseier.com`). Post dated **27 Nov 2026**.
- **Thesis:** OpiniMARL scales deep MARL to **1,000 agents** for opinion dynamics on social networks. Agents hold a private belief about a binary world state, observe neighbours' expressed opinions, and act (express 0 / express 1 / wait). Trained with **independent PPO + other-play** (random per-agent label symmetry) to break the 0/1 symmetry; a **stop-gradient belief head** is trained by MSE against the true state. Reward = convex mix `α·Truth + (1−α)·Conformity`.
- **Diagrams/metrics described:** attention-weight graphs (perceived-importance centrality), degree-sliced Wasserstein distances between opinion distributions, lying rate (belief/action divergence), accuracy/entropy curves; networks: Barabási–Albert, SBM, Watts–Strogatz, Holme–Kim, ring, star, fixed-edge, plus real **Bluesky** (1,000 nodes / 14,559 edges), **US-Congress Twitter**, **Hadza** hunter-gatherer (37 agents, dynamic interaction network).
- **Outbound links (triaged in DAG):** arXiv 2606.07487 (paper), github.com/flipbagels/OpiniMARL (code), arXiv 2507.11521 (opinion-dynamics ref), UMA whitepaper + truthcoin (oracle-consensus / Nash-coordination lead → verification_swarm), lukasseier.com/research.
- **Author links:** `lukasseier.com/research` fetched → 3 publications: OpiniMARL; **"Evolution Strategies at the Hyperscale"** (ICML; Sarkar et al. incl. Seier, Foerster) → genuine `zeroth_order_evolution_perturbation` bridge to Weft; **"Characterising the Inductive Biases of Neural Networks on Boolean Data"** (Mingard, Seier et al.) → Boolean-reasoning bridge to TRMP.

## 2. Portal 2 — arXiv 2606.07487v2 (OpiniMARL paper)

- **Fetch:** HTTP 200, 434,742 B HTML → `paper1.txt` (104,283 chars, LaTeX `alttext` preserved), 113 links. **Title:** *Modelling Opinion Dynamics at Scale with Deep MARL*. **Authors:** Lukas Seier, Brandon Kaplowitz, Sebastian Towers, Richard Bailey, Jakob Foerster (Oxford). **cs.MA, 09 Nov 2026 (v2).**
- **Exact formulation (Stage-A primitives):**
  - **Game:** networked partially observable stochastic game (N-POSG), general-sum. State = binary truth `Ψ∈{0,1}`, per-agent private signal `o^i = Ψ + σ·N(0,1)` (sampled once/episode), expressed actions `a^i∈{0,1,∅}`.
  - **Reward:** `r^i = α·T^i + (1−α)·C^i`; truth payoff `+1/−1/0`; conformity `C^i = (1/|N^out(i)|) Σ_j {+0.1 if a^i=a^j≠∅; −0.2 if a^i∉{a^j,∅}; 0 else}` (asymmetric, null-aware).
  - **Bayesian belief:** log-odds `ℓ = (2o−1)/(2σ²)`, logistic readout; evidence accumulation via log-likelihood-ratio.
  - **Baselines:** DeGroot averaging `h' = (h + Σ a_j)/(1+|D|)`; local majority; bounded confidence.
  - **Centrality:** perceived-importance `C_PI(i) = (1/|N^in[i]|) Σ_{j∈N^in(i)} |N^out[j]|·w_ji`; eigenvector centrality = left Perron eigenvector; Jaccard; Adamic–Adar.
  - **Dynamic edges (Hadza):** two-state continuous-time Markov chain, `Pr(I_t)=q+(1−q)e^{−rt}`; discretised transition `Pr(I_{t,t+Δt}|I'_{t+Δt},I'_t) = 1 − e^{−rqΔt}/(1−q(1−e^{−rΔt}))` (eq. 13).
  - **Architecture:** GRU + scaled dot-product attention over neighbour edge-list with per-receiver `segment_softmax`; other-play Z₂ label flip with per-agent independent symmetries + symmetry-mismatch reconciliation; stop-gradient belief head (MSE).
  - **Equilibrium analysis:** unilateral-deviation **Nash test** (freeze population, retrain one deviator); coarse-correlated-equilibrium framing; Wasserstein distance per degree slice; total variation.
- **Theorems/claims:** no closed-form convergence theorem; empirical equilibrium/centrality claims + ablations. **Limitations:** binary state, fixed σ, simulated + 3 real networks, no analytic convergence guarantee.
- **Code:** github.com/flipbagels/OpiniMARL (Portal 3).

## 3. Portal 3 — github.com/flipbagels/OpiniMARL

- **Privacy:** `gh api repos/flipbagels/OpiniMARL` → **`private=false`** ✓ (verified before inspection). **License: MIT.** Created 2026-06-04, pushed 2026-07-24. Default branch `main`.
- **SOP-9 branch/PR audit:** branches = **`main` only**; pulls (state=all) = **0** (no open, no closed). No hidden work.
- **Structure:** Python package `opinimarl/` — `environments/network_binary.py` (env, reward, Markov edges), `wrappers/network_binary.py` (log wrapper), `models/ac_rnn_attention.py` (GRU+attention actor-critic), `models/scanned_rnn.py`, `eval/make_evaluate.py` + `make_evaluate_nash_test.py`, `train/make_train_ppo.py` (+ nash-test variant), `graphs/generate.py` (8 generators) + `stats.py` + `datasets.py`, `utils/utils.py` (symmetry flips, batchify) + `utils/schedulars/` *(sic — typo)*, Hydra `config/`, `scripts/train.py`/`eval.py`. **No `tests/` directory** (testing gap).
- **Core math verified in source:** reward/symmetry/Markov-edge code matches paper eqs. (with discrepancies noted in §6). Belief-head freezing implemented via `jax.lax.stop_gradient` on all non-`BeliefHead` params (`make_train_ppo.py:351–375`) ✓. Other-play flips in `utils.py`; attention symmetry-mismatch reconciliation in `ac_rnn_attention.py` ✓.
- **Bugs / edge cases / formalization gaps:** see §6.1 (entropy NaN, LayerNorm misplacement, NUM_ENVS crash, BA m=1 NaN, attention reshape, ground-truth off-by-one, conformity paper-vs-code, accumulated-vs-instant network).
- **Symmetric portfolio (SOP-10/18):** `gh api users/flipbagels/repos` → **9 public repos** (all `private=false`): `flipbagels` (profile), `flipbagels.github.io` (Astro site), `iecdt_deep_learning_lab` (fork), `nix-config`, `nixvim-config`, `nn_from_scratch`, `OpiniMARL`, `Pocket-Orbit-V2` (SFML game), `tidalcycles.nix` (fork). **HF:** no models/datasets under `flipbagels` or `lukasseier`. Other profiles: `lukasseier.com/research` (3 papers, §1).

## 4. Portal 4 — arXiv 2602.04870v1 (LatentMoE / Head Parallel)

- **Fetch:** HTTP 200, 278,614 B HTML → `paper2.txt` (52,072 chars), 27 links. **Title:** *Multi-Head LatentMoE and Head Parallel: Communication-Efficient and Deterministic MoE Parallelism*. **Authors:** Chenwei Cui, Rockwell Jackson, Benjamin Joseph Herrera, Ana María Tárano, Hannah Kerner (Arizona State, Kerner Lab). **cs.CL, 04 Feb 2026 (v1).**
- **Exact operators:**
  - **FFN↔attention duality:** a MoE FFN is recast as **block-sparse attention** (experts = blocks; routing = sparse attention mask), enabling reuse of attention kernels.
  - **Multi-Head LatentMoE:** latent-compressed expert routing; **IO-aware online top-k in SRAM** (streaming, no full materialisation); **64-bit packing** of (score, index) for deterministic tie-breaking.
  - **Head Parallel (HP):** **O(1) communication**, deterministic balanced expert assignment across heads (vs. all-to-all in expert parallelism).
  - **FlexAttention `score_mod`:** exact activation swap via `log(gelu(x)+1)` trick to reuse the attention softmax path for FFN gating.
- **Theorems/claims:** communication-complexity claims (O(1) vs O(N)), determinism/balance guarantees; empirical pretraining benchmarks (sparse GPTs). **Assumptions:** balanced routing, fixed expert count. **Limitations:** billion-scale pretraining compute; no formal convergence proof.
- **Code/dataset links:** **github.com/kerner-lab/Sparse-GPT-Pretraining** (verified `private=false`, MIT, 32 stars) — depth-2 triaged.
- **Relevance to Track B:** this paper is the *assigned* portal but is **orthogonal** to TRMP; its genuine expedition bridges are `hardware_memory_sparsity` (SRAM/online top-k) and `convex_covering_packing` (64-bit packing) → SiliQuant/silikernels (§5).

## 5. Portal 5 — github.com/rel-int/TRMP (+ corrected paper arXiv 2610.18649v1)

- **Privacy:** `gh api repos/rel-int/TRMP` → **`private=false`** ✓. **License: NONE** (all-rights-reserved by default). Created 2026-11-26. Description: *"A simple implementation of the experiments performed in the tiny recursive message passing paper."* Default branch `main`.
- **SOP-9 audit:** branches = **`main` only**; pulls (state=all) = **0**.
- **Structure:** `kernel/` (hand-written CUDA `segment.cu`/`segment_bwd.cu` + `common.cuh` 58 KB; `packing.py`, `dispatch.py`, `autograd.py`, `build.py`), task packages `maze/`, `sudoku/`, `sat/`, `queens/`, `parity/` (golden-fingerprint regression tests), `bench.py`, `requirements.txt`. **Generic math lives in the dependency** `discopy.neural` (pinned `rel-int/discopy-next@e84d7976`).
- **Corrected paper (arXiv 2610.18649v1, fetched HTTP 200, 616,880 B → `paper3.txt` 107,259 chars):** *Tiny Recursive Message Passing*, NeurIPS 2026. **Exact formulation:**
  - **Message passing (eq. 1):** typed vertices share module `f_τ`; `((m^{t+1}_{v→w})_w, h^{t+1}_v) = f_τ((m^t_{w→v})_w, h^t_v, c_v)`.
  - **Pooling module (invariant):** `e_{w→v}=MLP([h_v,m_{w→v}])`, `ē_v=Σ_w e`, `h'=GRU([ē_v,c_v],h)`, `m'=W_out h'`.
  - **Deep Sets module (equivariant, stateless):** `e=ReLU(W_emb m)`, `ē=Σ e`, `m'_{v→w}=MLP([m_{w→v}, ē_v])` (Zaheer).
  - **Two time scales (eq. 2):** `(m',h')=Φ_θ^R(m,h,c,a)`; `a'=LayerNorm(GRU_a(h',a))` — inner R rounds, outer cycle updates answer state `a`.
  - **Truncated recursion (eq. 3):** `s^K = G_θ^{Kg}(sg(G_θ^{K−Kg}(s^0)))`, `G=U∘Φ^R`; forward unchanged, gradient window `Kg`.
  - **ACT halting:** per-vertex `q_v = w_q·sg(a_v)`; board logit = **smooth minimum** `q = −log Σ_v exp(−q_v)`; halt BCE vs per-cell correctness.
  - **Deduction lattice (eq. 4):** `L_{ℓ+1}=Π(p_θ(·|L_ℓ), L_ℓ)`; multi-hot candidate subsets, **kill-only monotone** projection, commit one undecided cell, restart on conflict (DPLL-style).
  - **Wirings:** factor graph (bipartite incidence) vs peer graph (2-section clique expansion); cell-to-cell diameter 4 vs 2 on 9×9 Sudoku; **truncation cost grows with propagation distance**.
  - **Sudoku symmetry group:** `(S₃ wr S₃) wr S₂`, order **3,359,232**; geometric equivariance by construction; augment only digit relabelings.
  - **Results:** ~99% Sudoku-Extreme @ **16k params** (~10 min H100 / ~9 h CPU); 100% Maze-unique (best-of-64); zero-shot transfer to larger N-Queens (10→16) and SAT (SOTA among neural methods).
- **Core source verified:**
  - `discopy/neural/lattice.py`: `board_logit = logsumexp(conf)`; `project` kill `σ(bce)<θ(0.1)` & alive & ¬given; conflict = empty-cell ∨ `σ(board_logit)>θ_cls(0.5)`; `decide` uniform multi-candidate cell + candidate-masked softmax (temp 1.5); `losses` weighted BCE (w_pos 4.0 / w_neg 0.5) against `x*target` + 0.2·symbol-CE + 0.1·board-conflict-BCE (+0.1·cell-conf); persistent `Pool` (discard solved/real-conflict/aged).
  - `discopy/neural/act.py`: `halt_logit = −logsumexp(−q)`; segments from carried state; per-board gradient clip; `skip_spike`.
  - `discopy/neural/cell.py`: GRU **convex form** `h' = fresh + keep·(hidden − fresh)`; `HaltHead` zero-weight/bias −5 init; DeepSet `parts`/`pool` fused-GEMM split.
  - `discopy/neural/wiring.py`: `primal` (peer 2-section), `routing` (incidence, port-major), `signature.from_incidence`/`from_relation`, Orbit/Symmetry.
  - `discopy/neural/geometric.py`: group-action **orbitals = signed sums of blocks** → tensor-axis reductions, **no gather/scatter**; Sudoku group `Product[Wreath[S3,S3], Wreath[S3,S3]]`.
  - `kernel/packing.py`: **float64 affine composition** `Wp@We`, `Wi_pool@W2`, `b_ih+Wi_pool@b2`; `uncompose` = **exact chain rule** through compositions; packed strides `_ws/_wsb`; LayerNorm gradient accumulators.
  - `kernel/autograd.py`: `SegmentFunction` custom backward; per-board `clip_rows`; `uncompose` after batch sum.
  - `sat/lattice.py`: **exact clause arithmetic** `clause_violated` (scatter_add of alive literals < 0.5, no learned conflict head); `clause_log_unsat = Σ log(1−p_lit)` (independence) → **multilinear extension**; residual-formula hard-value conditioning; `verify` = **label-free** SAT check ("an assignment is checked, never compared to a label").
  - `maze/graph.py`: grid-shift neighbour messages (`F.pad` shifts on Z²) + row/column/grid separable reductions — "a round routes without a gather".
  - `parity/fingerprint.py`: **SHA-256 of tensor bytes** (dtype+shape), volatile-key exclusion, `golden.json` diff; `parity/test_geometric.py`: float64 parity vs reference at **TOLERANCE 1e-10** (readouts, state, answer, gradients).
- **Bugs / edge cases / gaps:** §6.2 (dropped state cotangents, stale-pack, project guard asymmetry, geometric subgroup vs paper group, **no license**).
- **Symmetric portfolio (SOP-10/18):** `gh api orgs/rel-int/repos` → **7 public repos**: `rel-int.github.io`, `optyx` (fork, ZX quantum networks), `marimo` (fork), **`discopy-next`** (fork of `discopy/discopy`, BSD-3, the TRMP backend), `Category_Theory_Machine_Learning` (fork), **`CircularEP`** (arXiv 2611.27610), `TRMP`. **HF (public):** `rel-int/bobcat-rebank-deberta-v3-large` (19 dl), `rel-int/spindle-ccg-deberta-v3-large` (7 dl) — DeBERTa-v3-large fine-tunes (CCG/compositional-semantics lineage). **Data sources:** sudoku-extreme (pinned HF revision, SHA-256 checked), maze-unique from `locuslab/EqR-data`, SAT from G4SATBench (VCG* encoding).

---

## 6. Bugs, edge cases & formalization gaps (SOP-23 candidates)

### 6.1 OpiniMARL (MIT — PR-eligible)
| # | File | Issue | Severity |
|---|------|-------|----------|
| B1 | `environments/network_binary.py` | `p1 = mean(agent_outputs)` over {0,1,2} incl. null=2 → `p0=1−p1` can be **negative** → `Categorical(probs=[p0,p1]).entropy()` **NaN**. Affects `info["entropy"]` logging. Fix: restrict/normalise over {0,1}. | Medium |
| B2 | `models/ac_rnn_attention.py` | **Misplaced LayerNorm in all 3 heads**: `embedding = nn.LayerNorm(...)(embedding)` normalises the GRU output, not the head hidden activation (`actor_mean`/`critic`/`belief`). Actor hidden layer never normalised; belief head receives doubly-normalised embedding. Deviates from paper "all FC layers use LN". Copy-paste bug. | Medium |
| B3 | `eval/make_evaluate_nash_test.py` | Mixes `cfg.train.NUM_ENVS` (obs reshape) with `cfg.eval.NUM_ENVS` (dones/carry). Default config train=20/eval=10 → **reshape crash**. `init_hstate` batch supports only **1** selected agent. | High (latent) |
| B4 | `eval/make_evaluate_nash_test.py` | `lying` product misaligns `beliefs` ([selected,rest] order) vs `actions` (natural order) unless SELECTED_AGENTS is a prefix. Dead code (not returned) but latent. | Low |
| B5 | `eval/make_evaluate.py` | Attention `reshape(num_agents, NUM_ENVS, −1)` assumes **dense** layout; edge-list attn `(num_envs, L)` with L∤n → crash. `scripts/eval.py` forces `use_centralised_logic=False`, masking it. | Medium |
| B6 | `eval/make_evaluate.py` | `ground_truth` read from post-step (reset) state → **off-by-one at episode boundary** vs rewards/accuracy of the old episode. | Low |
| B7 | `graphs/generate.py` | `barabasi_albert` default **m=1**: 1-node initial clique has 0 edges → `degrees.sum()=0` → **NaN probs**. Shipped configs use m=3/5 (not triggered) but default broken. | Medium |
| B8 | `graphs/generate.py` | `watts_strogatz` `edge_ids` `fill_value=−1` when `num_edge_ids` > actual upper-tri edges (k≥n) → negative-index wrap → graph corruption. | Low (edge) |
| B9 | `environments/network_binary.py` | Conformity penalty: code gives 0 when neighbour waits; paper eq.(10) literal `−0.2 if a^i∉{a^j,∅}` penalises guessing vs a waiting neighbour. **Paper-vs-code discrepancy** (likely paper formula typo). | Formalization |
| B10 | `environments/network_binary.py` | Observations/rewards use **accumulated** `interaction_network` (ever-interacted this episode) when q,r set; paper §5.2 describes **instant** `[t−1,t]` edges; eq.(13) derived for accumulated. Clarification needed. | Formalization |
| B11 | `models/ac_rnn_attention.py` | Debug `print()` left inside JIT-traced dense branch. | Cosmetic |

### 6.2 TRMP (NO LICENSE — issues-only; code PR obstructed)
| # | File | Issue | Severity |
|---|------|-------|----------|
| T1 | `kernel/autograd.py` | `SegmentFunction.backward` **ignores `dunits/dstate/danswer`** cotangents (uses only `danswers`). Correct under detached-state precondition but **no guard** → silent wrong grads if state outputs are differentiated. Add assert. | Medium |
| T2 | `kernel/autograd.py` | `uncompose` reads **live** net params while `ctx.packed` is a forward-time snapshot → stale under gradient accumulation (multiple forwards before backward). Documented one-forward-per-step precondition; edge case. | Low (edge) |
| T3 | `discopy/neural/lattice.py` | `project` non-`fixed_shape` branch lacks the `alive_at.any` guard present in `decide()` (safe since multi≥2, but asymmetric). | Low |
| T4 | `sudoku/geometric.py` | Geometric kernel group = `(S₃ wr S₃)²` (order 1,679,616, **no transpose**); paper claims full `(S₃ wr S₃) wr S₂` (3,359,232). Index-2 subgroup used for blocks; model still equivariant by weight-sharing. Clarification. | Formalization |
| T5 | repo root | **No LICENSE** → all-rights-reserved; cannot legally fork/modify/PR. **SOP-23 obstruction.** Route contributions to `discopy-next` (BSD-3) or request license. | Blocker |

### 6.3 discopy-next (BSD-3 + CONTRIBUTING — PR-eligible)
- Pure Lean 4 e-graph model already proves `partition_least`, `merge_equivalence`, `add_hashcons`, `rebuild` termination + least congruent equivalence, union-find path-halving correctness, builder invariant, strict premonoidal `Diagram(S)` + functor uniqueness. Linked to Python by **differential test** (Lean model as oracle). `Audit.lean` fails on `sorry`/`native_decide`/non-standard axioms.
- **Opportunity:** extend the model (or math0) with TRMP **deduction-lattice monotonicity/termination/given-soundness** and the **exact odds identities** (§7). CONTRIBUTING requires `uv run pytest`, doctests, property matrix, no-sorry.

---

## 7. Stage-A / Stage-B exact operators (Law 5, domain-stripped)

**Clean algebraic facts suitable for Pure-Init Lean / exact-ℚ:**
1. **GRU convex form:** `h' = (1−z)·n + z·h`, `z=σ(update)`, `n=tanh(candidate)` — convex combination, `h'∈[min(h,n),max(h,n)]` componentwise.
2. **Board-conflict soft-OR (exact rational in odds):** `σ(logsumexp z) = O/(1+O)`, `O=Σ_i e^{z_i}`. Bounds `σ(max z) ≤ · ≤ σ(max z + log n)`.
3. **Halt soft-AND / smooth-min (exact rational in odds):** `σ(−logsumexp(−q)) = 1/(1+Σ_i e^{−q_i}) = 1/(1+Σ_i 1/o_i)`. `−logsumexp(−q) ≤ min q`.
4. **Deduction lattice:** `x_{ℓ+1} ⊆ x_ℓ` (kill-only) → descending chain in Boolean lattice `2^{S×C}`; **termination ≤ S·C kills**; givens never killed (**soundness**); `solved = all-singleton ∧ ¬conflict`.
5. **SAT multilinear extension:** `P(clause sat) = 1 − Π_lit (1−p_lit)`; residual conditioning = hard-value substitution; `clause_violated` exact Boolean arithmetic; label-free `verify`.
6. **Affine composition + exact chain rule:** `pack` composes `Wp@We`, `Wi_pool@W2` in float64; `uncompose` = exact Jacobian factorisation (bias grads in padding column).
7. **Truncated recursion:** `s^K = G^{Kg}(sg(G^{K−Kg}(s^0)))` — forward invariant, gradient window `Kg`; credit horizon ↔ graph diameter.
8. **Centrality / opinion:** `C_PI(i)=(1/|N^in[i]|)Σ_j |N^out[j]| w_ji`; Bayesian `ℓ=(2o−1)/(2σ²)`; DeGroot `h'=(h+Σa_j)/(1+|D|)`; eigenvector centrality = left Perron eigenvector.
9. **Markov edge:** `Pr(I_t)=q+(1−q)e^{−rt}` (two-state CTMC); discretised eq.(13).
10. **Group actions:** Sudoku `(S₃ wr S₃) wr S₂` (order 3,359,232); orbitals = signed sums of blocks → separable tensor reductions (geometric backend); maze Z² shifts + row/col/grid reductions.
11. **MoE (2602.04870):** FFN=block-sparse-attention duality; online top-k in SRAM; 64-bit (score,index) packing; Head Parallel O(1) balanced comm; `score_mod log(gelu+1)` exact activation swap.
12. **E-graph / category:** least congruent equivalence closure, union-find path halving, rebuild termination, hash-consing, strict premonoidal category.
13. **Verification methodology:** SHA-256 tensor fingerprinting; float64 differential parity @1e-10; Lean-oracle-vs-Python differential test.

---

## 8. Seven-pillar interposition + SOP-16 historical-corpus verdicts

Official gate (`WAVE34_OPINIMARL_TRMP_INTERPOSE.json`): **6/7 hit**, `rag_available=true`.

| Pillar | Score | Verdict | Genuine transfer / obstruction |
|--------|-------|---------|-------------------------------|
| optimization_quantization (SiliQuant/Weft) | 5 | **GENUINE** | 64-bit (score,index) + packed-weight affine composition ↔ SiliQuant/Weft bit-packing; **Seier "Evolution Strategies at Hyperscale" ↔ Weft zeroth-order ES** (same operator); MoE online top-k ↔ silikernels. *Obstruction:* "lattice" kill-mask ≠ quant lattice. |
| architecture_silicon (HoloSphere) | 4 | **GENUINE** | TRMP **resumable segment state ↔ HoloSphere O(1) cross-model state transport** (track-s123); geometric separable reductions ↔ FWHT/silikernels; CUDA/SRAM ↔ hardware_memory_sparsity. |
| bio_connectome (MaleCNS) | 4 | **GENUINE** | TRMP message passing on constraint graphs ↔ **MaleCNS connectome exact ℤ/ℚ operators + Lean** (track-s102); grid-shift maze wiring ↔ grid connectome; Hadza social net ↔ connectome dynamics. |
| physical_engineering | 2 | **CANDIDATE→GENUINE via track-s76** | CircularEP/DEQ equilibrium ↔ point-charges equilibria (track-s20a) needs operator-level match; **Banach-contraction bridge CONFIRMED** (track-s76 ρ(M*)<1 vs Euler cliff λ_max(H_PC)>2). |
| verification_swarm (Aletheia) | 2 | **GENUINE** | TRMP **SAT label-free `verify` ↔ Aletheia trust_core/audit-check**; lying metric ↔ reward-hacking detection; **float64 1e-10 differential parity + SHA-256 fingerprint ↔ audit-check/mutate**. |
| historical_heritage (bayt-al-hikma) | 1 | **GENUINE (verified cert=1)** | `banach_cubic_contraction` + `lean4_pure_init` + `two_clock_witness` shared by bayt-al-hikma ↔ CircularEP/TRMP recursion; **track-s76 already formalized**. *Obstructions:* Egyptian unit-fractions (T5 RAG hit) — no operator match; "lattice"/"contraction" vocabulary collisions (below). |
| pure_math_formal (math0) | **0 (regex)** | **LEXICAL MISS — genuine transfers exist** | Tool anchors need literal "Nash equilibrium"/"Lean 4"/"axiom"/"Laplacian"; summary used "Nash test"/"Lean oracle". **Manual Stage-B confirms:** Lean e-graph model, lattice termination, exact odds identities, wreath-product actions, multilinear extension; **xu-zhou Laplacian-diameter theorem (PROVED)** is a genuine anchor. |

**SOP-16 structural obstructions (Law 5 — zero superficial analogies):**
- **"lattice" collision:** TRMP Boolean candidate-set lattice (kill-only) vs `incentre-lattices` geometric point lattice / bayt-al-hikma `lattice_sphere_packing`. **Different operators → NO transfer.**
- **"contraction" collision:** TRMP monotone candidate elimination / GRU contraction vs math0 integer-mult **mean-preserving contraction** (Jensen mass-preserving spread). **Different operators → NO transfer.** (The *genuine* contraction bridge is Banach fixed-point via track-s76/bayt-al-hikma, not this.)
- **Egyptian unit fractions (T5):** surfaced by RAG lexical hit; **no operator match** to opinion dynamics / message passing → N0.

**Confirmed genuine SOP-16 bridge (headline):** `rel-int/CircularEP` (arXiv 2611.27610) ↔ `track-s76-circular-pc-loop-schur-holonomy` (verified N1, 19 Lean theorems, exact ℤ/ℚ oracles, live anchor on commit `ba2f9b87`) ↔ `bayt-al-hikma` (`banach_cubic_contraction`, cert=1). The Wave-34 Track B author portfolio is **already partially formalized** by the expedition.

---

## 9. Ranked opportunities

### R1 — Pure-Init Lean / exact-ℚ formalization (HIGHEST)
Extend the **track-s76** exact-operator audit (same authors, same operator family, infrastructure exists) to **TRMP**, via the **discopy-next `lean/` model** (BSD-3, Audit.lean no-sorry/no-native_decide) or **math0**:
- (a) **Deduction-lattice theorems:** kill-only monotonicity `x_{ℓ+1}⊆x_ℓ`, termination bound `≤S·C`, given-soundness, `solved` correctness.
- (b) **Exact odds identities:** `σ(logsumexp z)=O/(1+O)` and `σ(−logsumexp(−q))=1/(1+Σ1/o)` with pure-ℚ witnesses + interval bounds (`max≤logsumexp≤max+log n`).
- (c) **GRU convex-combination form** + bounds.
- (d) **SAT multilinear extension** `1−Π(1−p_lit)` + residual conditioning correctness; link to `permutation-sums` deletion-contraction ↔ DPLL branching.
- (e) **Truncated-recursion forward-invariance** lemma (`sg` does not change forward dynamics).

### R2 — Cross-pillar operator transfers
- **HoloSphere:** TRMP resumable segment state ↔ O(1) cross-model state transport (track-s123); geometric separable reductions ↔ silikernels/FWHT.
- **MaleCNS:** TRMP constraint-graph message passing ↔ connectome exact ℤ/ℚ operators (track-s102); grid-shift wiring.
- **SiliQuant/Weft:** 64-bit packing + packed-weight affine composition; **Seier ES-hyperscale ↔ Weft zeroth-order ES**.
- **Aletheia:** adopt TRMP **float64 1e-10 differential parity + SHA-256 tensor fingerprint** into audit-check/mutate; **SAT label-free verify** as a trust_core primitive.
- **pure_math:** xu-zhou **diameter–Laplacian bound** ↔ TRMP "truncation cost grows with propagation distance" (operator-level match to be established).

### R3 — SOP-23 upstream contributions (license-gated)
- **OpiniMARL (MIT):** PRs for B1 (entropy NaN), B2 (LayerNorm), B3 (NUM_ENVS), B7 (BA m=1), B5 (attention reshape); issues for B6/B9/B10. Add a `tests/` suite (currently absent).
- **discopy-next (BSD-3 + CONTRIBUTING):** add R1 lattice/odds theorems to `lean/` + differential tests; respect `uv run pytest`, property matrix, no-sorry.
- **TRMP (NO LICENSE):** **obstructed** — file issues for T1/T2/T3/T4 only; **request a license/permission before any code contribution**. Do not fork/modify.

### R4 — Verification methodology adoption
Port TRMP's `parity/` golden-fingerprint + float64 geometric-vs-reference parity (1e-10) and discopy-next's Lean-oracle differential testing into the expedition's audit-check/mutate pipeline (verification_swarm).

---

## 10. Compliance & method notes
- **Single agent**, no subagents. **Public-only**; no CAPTCHA/login/paywall bypass. Every GitHub repo inspected was verified `isPrivate=false` via `gh api` first (OpiniMARL, TRMP, discopy-next, kerner-lab, CircularEP, all portfolio repos). HF assets verified `private=false`.
- **No shared-ledger edits** (`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md` untouched). Writes confined to `scratch/WAVE34_OPINIMARL_TRMP_*` + `scratch/WAVE34_OPINIMARL_TRMP/`.
- **No model weights loaded** (metadata/text/source only). Helper scripts run with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`. No stray files outside `scratch/`.
- **Law 5:** Stage-A domain stripping; two vocabulary-collision obstructions recorded; zero numerology. **Law 4:** heritage bridge asserted only where operator tags + verified certs + local Lean files confirm (track-s76, bayt-al-hikma); other candidates marked N0/candidate.
- **RAG schema note:** the live `cartography/epistemic_rag.sqlite` `nodes` schema observed manually (`id,node_type,org,title,summary,url,operator_tags_json,obstruction_tags_json,is_verified_cert,web_hit_count`) differs from the columns the interpose tool's `query_rag` selects (`id,kind,bucket,title,body`); the canonical INTERPOSE.json nonetheless carries the tool's emitted 6/7 + RAG hits. The DB appears to be mid-migration (possibly a parallel track); this track only ever opened it **read-only** (`mode=ro`). Flagged for the cartography owner; no write performed.
- **Cycle-safe DAG:** 80 nodes / 83 edges, DFS-verified acyclic; 5 depth-1 portals + 75 depth-2; 8 FULL triage; forward-only deduplicated edges; nav/assets/intra-page anchors excluded.
