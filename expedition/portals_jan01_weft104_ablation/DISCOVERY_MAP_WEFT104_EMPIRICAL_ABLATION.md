# Controlled 6-Arm SM_86 Neural Ablation & Structural Why-Peel for `Moissanite-Labs/weft-loom#104`

## 1. Executive Summary & Promotion Verdict

- **Target Issue:** `Moissanite-Labs/weft-loom#104` (*Research: language-independent conceptual computation vs token inference*).
- **Verdict:** **`ESCALATE_TO_PR`** (`Moissanite-Labs/weft-loom`, Record lane under `experiments/conceptual-residual-ablation-2027-01/` per `CONTRIBUTING.md` & `REVIEWING.md`, plus `ESCALATE_TO_PROVER` option for a companion pure-`Init` Lean `4.37.1` formalization of Mechanisms `M1–M4`).
- **Why Earlier CPU Pass Returned `DO_NOT_PROMOTE` (`issuecomment-8281848583`) & How This Study Retires All 4 Blockers:**
  1. *Deterministic rule-table lookup (`std = 0.000000` across seeds)* $\to$ Replaced by **64 genuinely trained PyTorch neural models** (`8` architectures $\times$ `8` paired seeds `101..808`) trained with `AdamW` on **NVIDIA GeForce RTX 3080 Laptop GPU (`SM_86`, TF32 disabled)**, matched within **`0.13%` total parameters** (`86,196`–`86,307`) and matched epoch/batch budgets (`28` epochs).
  2. *$n = 5$ statistical power ceiling ($p_{\text{Holm}} \ge 5 \times 2^{-5} = 0.15625 > 0.05$)* $\to$ Expanded to **$n = 8$ paired seeds** ($2^{-8} = 0.00390625$), achieving **`8/8` paired wins** with Holm–Bonferroni adjusted **$p_{\text{Holm}} = 0.01953 < 0.05$** (FLOPs/correct) and **$p_{\text{Holm}} = 0.02344 < 0.05$** (accuracy).
  3. *Hardcoded `"` / `~` query-glyph gate* $\to$ Replaced by a **learned epistemic collision-impurity gate** taking `[1 - C_2(p_draft), H(p_draft)/log(27), quote_mask, unk_density]` (instantiating the Rényi-2 collision-purity functional from `Moissanite-Labs/diffusion#12` Pillar 2 with **zero** `requires_residual` gold boolean and **zero** query-glyph heuristics, verified live via adversarial poison mutation).
  4. *Synthetic negation toggle without token deletion* $\to$ Replaced by **live surface negation-token deletion and neural re-parse**, achieving **`100.0% ± 0.0%` polarity flip** across all conceptual graph arms (`93.75% ± 11.57%` on the token transformer baseline).

---

## 2. Controlled 8-Arm × 8-Seed SM_86 Empirical Matrix

### 2.1 Experimental Protocol & Hygiene Receipts
- **Hardware & Precision:** NVIDIA GeForce RTX 3080 Laptop GPU (`compute_capability = 8.6`), PyTorch `2.15.0+cu132`, `allow_tf32 = False`, executed exclusively under `host_resource_guard.py --pool heavy --min-mem-gib 12 --require-gpu-idle`.
- **Timing Scope:** All wall-clock latencies are explicitly scoped as **`UNCONTROLLED_LAPTOP_NOT_CLAIMED`**; architecture-level efficiency comparisons use exact deterministic FLOP counts (`flops_per_correct`) and peak allocated CUDA memory (`peak_vram_bytes`).
- **VRAM & Checkpoint Hygiene:** `vram_allocated_before_bytes = 0`, `vram_allocated_after_bytes = 0`, **`vram_leak_bytes = 0`**, **`weights_written_to_disk = 0`** (`WEIGHTS=0`).
- **Zero-Gold-Leakage Adversarial Gate:** Every arm passed live mutation testing where `gold_answer`, `gold_answer_concept`, `diagnostic_gold_C`, `diagnostic_gold_R`, and flipped `requires_residual` were poisoned prior to `sanitize_deployable_view`, yielding bit-identical predictions (`zero_gold_leakage_mutation_verified = true`).
- **Dataset Splits:**
  - Shared multilingual benchmark fixture `shared/triad_fixture.jsonl` (`1,797` rows, `SHA256 = d96f2dbaf201b0062b826008cea4565c6c1b2a8db265a675a6e2c98648b8a597`): `train_worlds = 852` (`ar, en, ja, tr`), `val_worlds = 304`, `test_unseen_worlds = 548` (unmodified), `test_unseen_lang_sw = 77` (unmodified zero-shot Swahili), `test_heldout_family = 16` (unmodified `nested_passive` `taughtby`), `negation_reparse_subset = 16`.
  - Train-only in-vocabulary relational composition curriculum `train_compositional_curriculum_aux = 240` (built strictly from `train_worlds` vocabulary and train-only entity chains `w00..w05`; verified `0` held-out tokens `taughtby/met/one/unseen/passive/via/was` and `0` test entities).
  - Structural OOD generalization probes: `test_permuted_hop = 64` (unseen-world multi-hop chains across `ar, en, ja, tr` with permuted clause presentation order and dispersed filler up to $L \approx 235$) and `test_ood_2hop_passive = 64` (de-confounded 2-hop composition combining `taughtby` with swapped parent clauses where candidate mentors alternate equiprobably between `ENT_2` and `ENT_3`).

### 2.2 Primary 8-Seed Empirical Results (`mean ± std`, $n = 8$ paired seeds `101..808`)

| Arm (`weft-loom#104` Mapping) | Params (`FFN`) | `unseen_worlds` Acc (`n=548`) | Semantic vs Residual Acc | Fetch Rate | FLOPs / Correct | Peak Train VRAM | Eval Latency (`UNCONTROLLED`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`arm_c_adaptive_residual`** (`#104` Arm D: Adaptive $C + \text{top-}k\,R$) | `86,307` (`75`) | **`99.75% ± 0.29%`** | `99.73%` / **`100.00%`** | **`14.76% ± 0.21%`** | **`696,622 ± 2,165`** | `158.4 MiB` | `30.11 ± 0.72 ms` |
| **`arm_b_output_residual`** (`#104` Arm C: Output-Only $R$) | `86,196` (`84`) | `99.45% ± 0.54%` | `99.42%` / `100.00%` | `0.00%` (head `100%`) | `807,698 ± 4,438` | `162.9 MiB` | `23.30 ± 0.29 ms` |
| **`arm_a_invariant_only`** (`#104` Arm B: Pure $C$, $R$ discarded) | `86,244` (`96`) | `94.00% ± 0.25%` | `99.83%` / **`0.00%`** | `0.00%` | `769,309 ± 2,034` | `151.8 MiB` | `21.65 ± 1.70 ms` |
| **`arm_d1_dual_cross_attn`** (`#104` Arm E1: Norm-Gated Dual $C \leftrightarrow R$) | `86,196` (`72`) | `99.54% ± 0.53%` | `99.56%` / `99.22%` | `100.00%` | `5,649,052 ± 29,980` | `1,157.7 MiB` | `38.36 ± 0.34 ms` |
| **`arm_d2_dual_split_gdn`** (`#104` Arm E2: 4-Chunk Split RoPE-GDN) | `86,196` (`72`) | `99.86% ± 0.19%` | `99.88%` / `99.61%` | `100.00%` | `5,630,867 ± 10,676` | `1,168.2 MiB` | `48.82 ± 1.64 ms` |
| **`arm_e_nongraph_latent`** (`#104` Arm F: Flat Continuous Latent) | `86,244` (`96`) | `89.99% ± 1.28%` | `95.57%` / **`0.00%`** | `0.00%` | `803,772 ± 11,714` | **`134.1 MiB`** | **`14.38 ± 0.34 ms`** |
| **`arm_f_token_transformer`** (`#104` Arm A: RoPE Token Transformer) | `86,244` (`96`) | `95.12% ± 1.92%` | `94.82%` / `100.00%` | `100.00%` | `5,847,172 ± 115,699` | `1,149.9 MiB` | `27.46 ± 0.36 ms` |
| **`ctrl_shuffled_graph`** (Null Control: Arm C + Deranged Graph) | `86,307` (`75`) | `98.86% ± 1.34%` | `98.79%` / `100.00%` | `15.01% ± 0.74%` | `703,356 ± 10,595` | `158.4 MiB` | `31.32 ± 0.15 ms` |

### 2.3 Structural Generalization, Zero-Shot Transfer & Re-Parse Interventions (`mean ± std`, $n = 8$ seeds)

| Arm | `L=512` Long-Filler Acc | Dispersed Clause-Permuted Multi-Hop (`n=64`) | Zero-Shot Swahili All / Quote (`n=77`) | Held-Out 1-Hop `nested_passive` (`n=16`) | OOD 2-Hop Passive (`n=64`) | Live Negation-Deletion Re-Parse Flip (`n=16`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`arm_c_adaptive_residual`** | `100.00% ± 0.00%` | **`65.62% ± 11.08%`** | `69.81% ± 7.88%` / `39.29%` | `3.12% ± 8.84%` | `43.75% ± 32.73%` | **`100.00% ± 0.00%`** |
| **`arm_b_output_residual`** | `100.00% ± 0.00%` | `78.12% ± 18.90%` | **`71.27% ± 6.45%`** / `33.93%` | `6.25% ± 17.68%` | `60.94% ± 40.88%` | **`100.00% ± 0.00%`** |
| **`arm_a_invariant_only`** | `100.00% ± 0.00%` | **`82.03% ± 19.32%`** | `38.64% ± 12.14%` / `0.00%` | `0.00% ± 0.00%` | `59.38% ± 34.56%` | **`100.00% ± 0.00%`** |
| **`arm_d1_dual_cross_attn`** | `97.92% ± 3.86%` | `72.66% ± 14.92%` | `65.42% ± 6.94%` / `44.64%` | `12.50% ± 35.36%` | `26.56% ± 24.49%` | **`100.00% ± 0.00%`** |
| **`arm_d2_dual_split_gdn`** | `100.00% ± 0.00%` | `61.72% ± 11.78%` | `63.96% ± 5.80%` / `42.86%` | `12.50% ± 35.36%` | `70.31% ± 17.60%` | **`100.00% ± 0.00%`** |
| **`arm_e_nongraph_latent`** | `100.00% ± 0.00%` | **`29.69% ± 7.28%`** | `27.60% ± 15.20%` / `0.00%` | `0.00% ± 0.00%` | `48.44% ± 4.42%` | **`100.00% ± 0.00%`** |
| **`arm_f_token_transformer`** | `100.00% ± 0.00%` | **`28.91% ± 10.53%`** | `60.71% ± 10.27%` / `50.00%` | **`34.38% ± 48.07%`** | `32.81% ± 16.28%` | `93.75% ± 11.57%` |
| **`ctrl_shuffled_graph`** | `97.92% ± 5.89%` | **`42.19% ± 11.45%`** | `69.32% ± 6.90%` / `41.07%` | `0.00% ± 0.00%` | `54.69% ± 22.10%` | **`100.00% ± 0.00%`** |

### 2.4 Paired 8-Seed Exact One-Sided Sign Tests (Holm–Bonferroni Adjusted)

| Hypothesis / Paired Contrast ($n = 8$ seeds) | Wins | Losses | Ties | Raw Sign $p$ | Holm-Adjusted $p$ | Decision ($\alpha = 0.05$) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`Arm C` < `Arm F` (`token_transformer`) FLOPs/correct (`8.39x` gain)** | `8` | `0` | `0` | `0.00390625` | **`0.01953125`** | **SIGNIFICANT WIN** |
| **`Arm C` < `Arm D1` (`dual_cross_attn`) FLOPs/correct (`8.11x` gain)** | `8` | `0` | `0` | `0.00390625` | **`0.01953125`** | **SIGNIFICANT WIN** |
| **`Arm C` < `Arm D2` (`dual_split_gdn`) FLOPs/correct (`8.08x` gain)** | `8` | `0` | `0` | `0.00390625` | **`0.01953125`** | **SIGNIFICANT WIN** |
| **`Arm C` < `Arm E` (`nongraph_latent`) FLOPs/correct (`1.15x` gain)** | `8` | `0` | `0` | `0.00390625` | **`0.01953125`** | **SIGNIFICANT WIN** |
| **`Arm C` < `Arm B` (`output_residual`) FLOPs/correct (`1.16x` gain)** | `8` | `0` | `0` | `0.00390625` | **`0.02343750`** | **SIGNIFICANT WIN** |
| **`Arm C` > `Arm F` (`token_transformer`) `unseen_worlds` accuracy** | `8` | `0` | `0` | `0.00390625` | **`0.02343750`** | **SIGNIFICANT WIN** |
| **`Arm C` > `Arm A` (`invariant_only`) `unseen_worlds` accuracy** | `8` | `0` | `0` | `0.00390625` | **`0.02343750`** | **SIGNIFICANT WIN** |
| **`Arm C` > `Arm E` (`nongraph_latent`) `unseen_worlds` accuracy** | `8` | `0` | `0` | `0.00390625` | **`0.02343750`** | **SIGNIFICANT WIN** |
| **`Arm C` > `Arm F` (`token_transformer`) `test_permuted_hop` accuracy** | `8` | `0` | `0` | `0.00390625` | **`0.02343750`** | **SIGNIFICANT WIN** |
| **`Arm C` > `Arm E` (`nongraph_latent`) `test_permuted_hop` accuracy** | `8` | `0` | `0` | `0.00390625` | **`0.02343750`** | **SIGNIFICANT WIN** |
| **`Arm C` > `ctrl_shuffled_graph` `test_permuted_hop` accuracy** | `7` | `0` | `1` | `0.00781250` | **`0.03125000`** | **SIGNIFICANT WIN** |
| `Arm D1` > `Arm D2` (`dual_split_gdn`) `test_permuted_hop` accuracy | `6` | `1` | `1` | `0.06250000` | `0.12500000` | Directional trend (non-sig.) |
| `Arm C` > `Arm B` (`output_residual`) `test_ood_2hop_passive` accuracy | `4` | `4` | `0` | `0.63671875` | `1.00000000` | **HONEST NULL** (see §3.2 L1) |

---

## 3. Honest Wins AND Honest Losses / Boundary Conditions

### 3.1 Confirmed Architectural Wins
1. **Pareto Dominance of Typed Conceptual Graph + Sparse Collision-Impurity Residual Gating (`Arm C`):**
   - `Arm C` achieves **`99.75% ± 0.29%`** on `test_unseen_worlds` (`100.00%` on `failure_control` quotes and anagram puns, `100.00%` on `contradiction_correction`, `logical_entailment`, and `relational_reasoning`), firing its residual gate on only **`14.76% ± 0.21%`** of inputs.
   - Relative to the parameter-matched ordinary RoPE Token Transformer (`Arm F`, `95.12% ± 1.92%`), `Arm C` improves accuracy by **`+4.63` percentage points (`8/8` seeds)** while cutting FLOPs/correct by **`8.39x`** (`696,622` vs `5,847,172`) and peak training VRAM by **`7.26x`** (`158.4 MiB` vs `1,149.9 MiB`).
   - Relative to always-on Dual-Stream Cross-Attention (`Arm D1`, `99.54%`), `Arm C` matches accuracy while cutting FLOPs/correct by **`8.11x`** and peak VRAM by **`7.31x`**.
   - Relative to Output-Only Residual (`Arm B`, `99.45%`), `Arm C` reduces FLOPs/correct by **`1.16x` (`8/8` seeds)** because `Arm B` unconditionally runs the $O(L D^2)$ surface span pointer over all $L$ tokens on `100%` of inputs whereas `Arm C` bypasses residual decoding on `85.24%` of inputs.
2. **Causal Necessity of Directed Relational Graph Topology Over Continuous Latent Bottlenecks & Token Attention (`test_permuted_hop`):**
   - Inspecting `triad_fixture.jsonl` uncovered an unpermuted positional shortcut in standard `multi_hop_recall` (`hop_d1` always mapped to `ENT_3`, `hop_d2` to `ENT_2`, `hop_d4` to `ENT_0`). When evaluated on `test_permuted_hop` (where the 4 parent clauses are shuffled and separated by dispersed filler across chunks), `arm_f_token_transformer` collapses to **`28.91% ± 10.53%`**, `arm_e_nongraph_latent` (same `12 × 48` bottleneck budget, symmetric pooling) collapses to **`29.69% ± 7.28%`**, and `ctrl_shuffled_graph` (per-row deranged entity edges) drops to **`42.19% ± 11.45%`**, whereas typed directed graph arms hold **`65.62%–82.03%`**.

### 3.2 Honest Losses & Empirical Failure Boundaries (Kept Explicitly Visible per `REVIEWING.md`)
1. **Loss L1 — Small-Corpus Subword Bifurcation on Unseen Fused Passive Compounding (`test_heldout_family` & `test_ood_2hop_passive`, `p_Holm = 1.0`):**
   - When trained strictly from scratch on `852` fixture rows + `240` in-vocabulary compositional rows (`0` occurrences of `"taughtby"`, `"met"`, `"unseen"`, or `"passive"`), hashed character n-grams face a **`7.5 : 1` active-stem prior imbalance** (`count("taught") = 90` active occurrences vs `count("by") = 12` passive occurrences in `train_worlds`). Because `"taughtby"` activates *both* the active prefix stem (`^ta, ^tau`) and the passive suffix (`by$`), neural seeds bifurcate sharply between `0%` (active-stem attractor) and `100%` (passive-suffix attractor), yielding `43.75% ± 32.73%` (`Arm C`) vs `60.94% ± 40.88%` (`Arm B`) on `test_ood_2hop_passive` (`4` wins / `4` losses, null) and `3.12%`–`34.38%` on 1-hop `test_heldout_family` (where `arm_f_token_transformer` actually leads at `34.38% ± 48.07%`).
   - *Structural takeaway:* Our exact algebraic oracle (`M2` below) proves unconditionally that *given* a resolved morphological passive operator $T_r = T_{\text{active}}^\top$, reasoning-time residual integration (`Arm C`) achieves `24/24` (`100%`) 2-hop recovery while **every** output-only decoder (`Arm B`) is bounded above by `1/2` (`50%`). However, scratch character-hash embeddings on `<1,100` sentences do **not** reliably segment unseen compound morphology without pretrained subword/morphological lexicalization.
2. **Loss L2 — Eager-PyTorch Short-Sequence Kernel-Launch Latency & Ultra-Short $L \le 5$ Setup Overhead:**
   - Despite `Arm C`'s `8.39x` FLOP reduction and `7.26x` VRAM reduction over `Arm F`, uncontrolled eager-PyTorch GPU evaluation latency across `test_unseen_worlds` (`85%` short sequences $L \in [6, 16]$) is **`30.11 ± 0.72 ms`** for `Arm C` vs **`27.46 ± 0.36 ms`** for `Arm F` and **`14.38 ± 0.34 ms`** for `Arm E`. On short sequences, Python/CUDA small-kernel launch count (`topk`, `gather`, `scatter_add_`, conditional 2-stage gating) dominates arithmetic FLOPs until sequence length enters the long-context regime ($L \ge 128$), or until graph extraction + gating is fused into a single custom Triton/CUDA kernel. Moreover, exact FLOP polynomial analysis (`M3`) certifies that for ultra-short $L \le 5$ ($L + L_q \le 13$), an $M = 12$-node conceptual graph has higher raw FLOPs than a token transformer ($L^*(\rho = 1/5) = 7$).
3. **Loss L3 — Zero-Shot Unseen Language Lexical Gap (`test_unseen_lang_sw`):**
   - On zero-shot Swahili (`0` Swahili training sentences), `Arm B` (`71.27%`) and `Arm C` (`69.81%`) beat `Arm F` (`60.71%`), `Arm A` (`38.64%`), and `Arm E` (`27.60%`) by `9`–`42` percentage points via delexicalized entity-slot structure and span copying, yet still drop `~30` points below seen-language accuracy (`99.75%`) whenever task resolution hinges on unaligned Swahili lexical predicates (`sw_nounclass`, `kusikia`). Conceptual reasoning is only as language-independent as the encoder mapping surface predicates into $C$.

---

## 4. `SOP-27` Mathematical Why-Peel (`N0 / N1 / N2`) & Exact R4 Diagnostic Receipts

Verified in `verify_weft104_structural_mechanisms.py` (`SHA256 = 45e67df5083ee0ded7d912c1c438828f7bfdd93d5991556d8156742b43c5619a`, `0` floats, `0` bare `assert`s, `893` exact `int`/`Fraction` checks, R4 3-mode byte-identical stdout `b50d2ccdcf9e1dd0e3f771820f4c540cabf1157518d498beee49218b974afa09`, canonical payload `3e71a39627425cefbe642cd43a8c2e61569cbacaf397c37e6f1fecff5ad57ee8`):

1. **`[N2]` Mechanism M1 — Quotient Fiber Bayes-Risk Floor & Pushforward $C_2$ Purity Inflation (Explains `Arm A` `94.00%` Ceiling & `0.00%` Residual/Swahili-Quote Score):**
   - Partitioning `train_worlds` by `align_group_id` yields `222 / 228` cross-lingually answer-invariant groups and `6 / 228` surface-divergent quotation fibers (`nur / light / hikari / isik`), plus `2`-way anagram fibers (`darasa / adrasa`) and unseen OOV Swahili quotes (`mwanga / mto / upepo`).
   - Any strictly invariant map $C(x_1) = \dots = C(x_k) = c$ collapses the conditional posterior across the $k$-element fiber $F_c$, forcing exact conditional Bayes error $\ge 1 - \max_{i \in F_c} p_i / q_c$ (`3/4` on uniform 4-way quotes, `1/2` on 2-way anagrams, `3/152` irreducibly across the 228 training groups, and **`1` (`100%` error)** on unseen-language OOV quote targets outside $V_{\text{train}}$), while strictly inflating collision purity by $\Delta C_2 = q_c^2 (1 - \sum_{i \in F_c} (p_i / q_c)^2) > 0$ (`81/81` non-uniform rational fibers verified; directly dual to `Moissanite-Labs/diffusion#12` Pillar 2).
2. **`[N2]` Mechanism M2 — Non-Commutative 2-Hop Composition Obstruction Separating Output-Only Residuals (`Arm B`) from Reasoning-Time Residual Access (`Arm C`):**
   - On 2-hop chains composing a residual-conditioned role operator $T_r \in \{T_{\text{active}}, T_{\text{active}}^\top\}$ with a conceptual parent-hop operator $P_w$, $P_w T_{\text{passive}} \neq T_{\text{passive}} P_w$.
   - An $r$-blind reasoning core maps distinct worlds $(P_A, P_B)$ to the **identical** core state $z_{\text{core}} = P_A v_0 = P_B v_0 = e_{\text{Lobab}}$ *before* the output head observes $r$, proving that **every** output-only decoder $\operatorname{Dec}(z_{\text{core}}, r)$ is bounded above by **`1/2`** on collided world pairs, whereas reasoning-time residual application $P_w (T_r e)$ recovers **`24 / 24`** entity permutations identically.
3. **`[N2]` Mechanism M3 — 4-Chunk Split-Stream RoPE-GDN Sign-Inversion Drift (`Arm D2`) & Exact Pareto FLOP Crossover $L^*(\rho)$:**
   - Extending `weft-loom#105` (single-stream GDN invariants) and `Moissanite-Labs/diffusion#12` Pillar 1 (2-step split-stream RoPE $\times$ ReLU defect) to the **4-chunk sequential frame scan** implemented in `Arm D2`: under constant value $v_t = 1$ across quarter-turn rotary phases, single-stream unrotated GDN conserves unit output $1$ across **`48 / 48`** positive key/gate configurations, whereas 4-chunk Split-Stream RoPE-GDN drifts on **`48 / 48`** configurations and reaches negative sign-inversion **`-7/4 < 0`** (explaining `Arm D2`'s `-10.94` point degradation relative to `Arm D1` on multi-chunk `test_permuted_hop` and `48.82 ms` latency).
   - Exact FLOP polynomials ($D=48, F=96, M=12, k=6, L_q=8$) prove ultra-short overhead at $L = 2$ ($L + L_q = 10 < M = 12$) followed by sharp monotone crossovers **$L^*(0) = 6$, $L^*(1/5) = 7$, $L^*(1) = 10$**, reaching `111520 / 15381` (**`7.25x`**) theoretical FLOP gain at $L = 128$ and `37024 / 1629` (**`22.73x`**) at $L = 512$ ($\rho = 1/5$).
4. **`[N2]` Mechanism M4 — Permutation-Symmetric Flat Continuous Latent Role Collapse (`Arm E`):**
   - Permutation-symmetric bag cross-attention equates $(u, r_{\text{rel}}, v)$ with $(v, r_{\text{rel}}, u)$ across **`6 / 6`** entity pairs (forcing $\ge 1/2$ role-swap Bayes risk and explaining `Arm E`'s collapse to `29.69%` on `test_permuted_hop`), whereas directed 3-window bilinear edge operators satisfy exact antisymmetry $s(u \to v) = -s(v \to u) \neq 0$ (`6 / 6` separated).

---

## 5. Artifact Inventory & Next-Step Unlock Horizon (`U-1..U-3`)

| Artifact (Relative to Study Directory) | SHA-256 | Gate Receipt |
| :--- | :--- | :--- |
| `run_weft104_sm86_ablation.py` | `cb5f5c58a82699a2fd35d1bec4abe9b29598c239cd14e104efbc2a951aa4d0a5` | `AST_ASSERTS=0`, `PRIV=0`, `WEIGHTS=0`, `VRAM_LEAK=0 B` |
| `RECEIPT_WEFT104_SM86_ABLATION.json` | `e1770f0104967606d917cc4c4a404fbe189055d00450ed989acb2c6aade4dadf` | Canonical metrics `7d41219fa2015dfe296cf3344a5885b5448e3716e79c76f3585fd43e63d93090` |
| `verify_weft104_structural_mechanisms.py` | `45e67df5083ee0ded7d912c1c438828f7bfdd93d5991556d8156742b43c5619a` | `0` floats, `0` bare `assert`s, R4 3/3 stdout `b50d2ccdcf9e...` (`893` checks) |

- **`U-1` (`ESCALATE_TO_PR` $\to$ `Moissanite-Labs/weft-loom` Record Lane):** Stage `experiments/conceptual-residual-ablation-2027-01/` (`README.md` passing `apros --dupes --strict 0/0`, `run_weft104_sm86_ablation.py`, `verify_weft104_structural_mechanisms.py`, `RECEIPT_WEFT104_SM86_ABLATION.json`, `SHA256SUMS.txt`) closing the empirical benchmark mandate of `weft-loom#104` with honest wins and honest boundaries.
- **`U-2` (`ESCALATE_TO_PROVER` $\to$ `Moissanite-Labs/weft-loom` Pure-`Init` Lean `4.37.1` Companion):** Formalize `M1` (quotient fiber Bayes-risk floor & pushforward $C_2$ jump), `M2` (`24/24` vs `1/2` non-commutative 2-hop output-residual obstruction), `M3` (4-chunk Split-Stream RoPE-GDN `-7/4` sign inversion vs `48/48` single-stream conservation & exact $L^*(\rho)$ crossovers), and `M4` (flat-latent role collapse vs antisymmetric bilinear separation).
- **`U-3` (Pretrained Subword Anchor Follow-Up for Loss L1 & L3):** Pair the `Arm C` collision-impurity gate with a frozen multilingual BPE/subword lexical anchor (`D=64..128`) + fused Triton sparse-fetch kernel to test whether pretrained subword segmentation resolves the `7.5:1` `"taughtby"` bifurcation (`L1`) and Swahili predicate gap (`L3`) while eliminating eager short-$L$ kernel launch overhead (`L2`).
