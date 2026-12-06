# Wave-5 Exact-Operator Stage-1 Report — Clean-Room Multi-Agent DAG/Ownership Guard (`W9`) & Hybrid SWA/YaRN + QK-Norm Quantization Stability (`W10`)

- **Study Root:** `$HOME/Projects/expedition/studies/astra-dag-aion/`
- **Worker / Assignment:** `astra-dag-aion` (`#6979`)
- **Date (UTC):** `2026-12-06`
- **Operational Envelope:** `$0.00` GPU/API spend | `H4` compliant (`0` Claude/Anthropic calls; driven via Devin `fusion`, `swe-2-1-xhigh`, and `swe-2-flash-medium` + independent host verification) | CPU-only offline (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`) | `0` PyTorch | `0` weight downloads | Peak Python RSS **`23.63 MiB`** (`<< 300 MiB` cap) | Strict `AGPL-3.0` clean-room wall (`0` lines copied from `novaspivack/eos`).

---

## 1. Executive Summary & Verdicts (`Law-4` / `SOP-22b`)

| Track | Experiment ID | Verdict | Novelty | Pure-`Init` Lean `4.36.0` (`0`w) | `leanchecker --fresh` | Python `3x -I` / UT / R5 / Peak RSS |
|---|---|---|---|---|---|---:|
| **`W9`** | `EXP-MNM-EOS-ALETHEIA-DAG-GUARD-BRAID` (`EV=21/1`) | **`STAGE1_PROMOTED`** | `N0+N1` | `DAGGuardCert.lean`: **`118/118 []`** (`0` priv, `0` disallowed) | **`2/2 RC=0`** (`48.03s` / `68.00s`) | `3/3` bit-exact (`e7919ca05502`), `16/16` UT, `9/9` R5, `22.36 MiB` |
| **`W10`** | `EXP-AION-23B-SILIQUANT-QAT-TARGET` | **`PARTIAL`** (`SOP-22b` scoped) | `N0+N1` | `SWAYaRNQKNormCert.lean`: **`180/180`** (`132 []`, `15 [p]`, `1 [Q]`, `32 [p,Q]`; `0` priv, `0` disallowed) | **`2/2 RC=0`** (`55.42s` / `48.94s`) | `3/3` bit-exact (`8e95a3c68ab2`), `8/8` UT, `7/7` R5, `23.63 MiB` |
| **TOTAL** | `studies/astra-dag-aion/` | `1 PROMOTED + 1 PARTIAL` | `N0+N1` | **`298/298` public** (`250 []`, `48 <= {propext, Quot.sound}`), `0` warnings | **`4/4 RC=0`** | `6/6` bit-exact, `24/24` UT, `16/16` R5, max **`23.63 MiB`** |

---

## 2. Track `W9` — Clean-Room Multi-Agent DAG/Ownership Guard & CAS Commutativity (`w9_dag_ownership_guard/`)

### 2.1 Lean `4.36.0` Pure-`Init` Certificate (`DAGGuardCert.lean`, `118/118 []` literal empty axioms)
All `118` public theorems (`0` private, `0` imports, `0` warnings, `AXIOMS_LOG_EXACT_MATCH=1`, `leanchecker --fresh` `RC=(0,0)`) certify:
1. **Exact Disjoint-Ownership Commutativity & Sequential Wave Permutation Invariance:**
   - Static disjoint-patch commutation (`disjoint_patch_commutation`), structural vector commutation without `funext` (`vec_two_write_structural_commutation`), and **true sequential state-dependent framed-worker commutation** (`framed_worker_sequential_commutation`: when `Disjoint a b` and `wa, wb` read/write strictly inside `a, b`, `execWorker wb (execWorker wa s)` agrees pointwise with `execWorker wa (execWorker wb s)` even though the second worker reads the state modified by the first!).
   - **Arbitrary Wave Permutation Invariance (`execWave_permutation`):** for any `ListPerm xs ys` of a pairwise-disjoint wave `WaveDisjoint xs`, sequential execution yields the exact same `StateEq` final state.
   - **Prefix-Glob Ownership Soundness & Completeness (`nonoverlap_exclusive`, `overlap_has_common_extension`):** `prefixOverlap p q = false` implies no path matches both `p` and `q`, while `prefixOverlap p q = true` constructively yields a common extension witness.
2. **Overlap Collision Witness & Clean-Room `PlanNode` Model of the Acyclic-Only Validator Defect (matching dossier-reported `plan.ts` P1):**
   - **Universal sequential overlap order collision (`overlap_sequential_order_collision`):** for any shared key `a key = true ∧ b key = true` and `v1 ≠ v2`, explicit valid framed workers yield `v2` in `wa; wb` order vs `v1` in `wb; wa` order (`¬ StateEq`).
   - **Clean-room `PlanNode` model of the acyclic-only validator defect (matching dossier-reported `plan.ts` P1; certifies the clean-room `PlanNode` model boundary, not upstream AGPL-3.0 `plan.ts` source — `witness_naive_success_guarded_failure_collision`, `dedupNat_mem_iff`, `dedupNat_noDup`):** explicit active-worker witness with shared path `[0]` and duplicate needs `[0, 0]` passes acyclic-only `naiveValid = true` while failing `guardedValid = false` (`dupFreeNatB = false`, `prefixOverlap = true`) and colliding on key `0`.
3. **Acyclic Topological Execution, Phase-Funnel, `Pause > Resume` Lattice, CAS Serializability & `1x -> 8x <= 9x` Gate:**
   - **Acyclicity & Cycle Obstruction:** `pathPlus_irreflexive_of_rank` (`HasTopoRank -> ¬ PathPlus u u`) and explicit 3-cycle refutation `cycle3_has_no_topo_rank`.
   - **Phase-Funnel No-Skipping & Transitive Reduction:** `steps_edge_bound` (`phase v <= phase u + k`), discrete intermediate value theorem `steps_discrete_ivt` (every intermediate phase `phase u < q < phase v` must be visited), explicit phase-skip violation `phase_zero_two_violation`, and reachability-preserving edge substitution `edge_closure_substitution`.
   - **`Pause > Resume` Join-Semilattice:** `ctrl_merge_algebra` (commutativity, associativity, idempotence, `.paused` absorption), permutation-invariant fold `ctrlFold_permutation`, and strict epoch-barrier theorem `resumeAt_correctness` (`resumeAt p i = .running ↔ p < i`).
   - **CAS Serializability & Fencing:** `casCommit_succeeds_iff`, `casCommit_rejection_correctness`, **`concurrent_stale_head_rejected_no_lost_update`** (after winner advances `headHash` to `h0 + 1`, concurrent stale proposal at `h0` returns `none` and `commitOr` preserves winner's log), `zombie_epoch_lt_rejected`, `acceptedTrace_fold_stateeq`, and `rebased_two_step_chain` (disjoint rebase reaches `headHash + 2` and identical `StateEq`).
   - **Exact `1x -> 8x <= 9x` Budget & Compositional Scaling Gate:** `retry_budget_ceiling` (`init <= B ∧ esc <= 8*B -> init + esc <= 9*B`), `retry_budget_saturation`, `retry_budget_overflow`, `linear_scaling_8x_le_9x` (`8x <= 9x`), `quadratic_scaling_64x_gt_9x` (`64x > 9x` for `c, n > 0`), and the exact `O(n log n)` biconditional **`nlogn_scaling_8x_le_9x_iff`**: `workNLogN a b (k + 3) <= 9 * workNLogN a b k ↔ 24 * b <= a + b * k`.

### 2.2 Independent Python Stdlib Oracle (`verify_w9_dag_guard.py`, `w9_results.json`)
- **Exhaustive Small-State Checks:** `676` disjoint static patch cases, `64` local worker-table cases (all functions `{-1,1} -> {-1,1}`), `384` sequential 4-worker wave executions (`24` permutations × `16` states), `64` shared-key collisions, `225` ordered binary-tree prefix pairs.
- **Exhaustive Graph & Phase Checks:** All `4,096` loopless labelled 4-node graphs (`543` DAGs, `3,553` cyclic; Kahn == DFS == transitive-closure cycle check; `468` redundant edges removed with exact reachability preservation; all `1,536` topological executions confluent under incomparable-pair disjointness); `512` graph/phase assignments (`388` accepted, `1,772` walks); all `120` control-message orders (`600` prefixes) match the causal lattice oracle.
- **Seeded CAS Concurrency Simulator (`12` seeds `901..912`, `2,400` traces):** `14,400` accepted intents, `26,006` rejections (`3,305` head-only, `1,797` epoch-only, `6,239` pause-only), `2,400` disjoint rebase pairs, **`0` lost updates** (under explicit quiescent retry drain after epoch-`+3` resume).
- **Scaling & `9/9` R5 Adversarial Controls:** `6,656` retry cases, `136` linear (`8x`), `112` positive quadratic rejections (`64x`), `7,000` `n log n` cases (`4,380` accepted matching `24b <= a + bk`). All `9/9` R5 controls rejected: `prefix_equality_bypass`, `unframed_read`, `hidden_three_cycle`, `identical_content_replay`, `head_without_claim_epoch`, `same_epoch_last_resume_wins`, `one_extra_retry`, `acyclic_phase_skip`, and `same_level_only` (proving equal-level disjointness is insufficient when incomparable cross-level workers share keys).

### 2.3 Honest Scope Boundaries (`W9`)
- Liveness (`0` lost updates across randomized interleavings) assumes an explicit quiescent drain (a newer-epoch resume followed by one retry of each uncommitted intent on the live head); all safety invariants (no stale overwrite, zombie-epoch fencing, `Pause > Resume` dominance, trace serializability) hold unconditionally.
- `RepoLog` models an atomic monotonic head counter and single-epoch barrier, not cryptographic SHA-256 collision resistance or POSIX `fsync`/`flock` kernel crash recovery.
- **Clean-room `PlanNode` model boundary (not upstream AGPL-3.0 `plan.ts` source):** `witness_naive_success_guarded_failure_collision` (`DAGGuardCert.lean:766-867`) certifies the bespoke clean-room Lean `PlanNode` / `naiveValid` / `guardedValid` model matching the dossier-reported `plan.ts` P1 acyclic-only validator defect; upstream `AGPL-3.0` `novaspivack/eos` `plan.ts` source is intentionally excluded under the clean-room wall and no formal TypeScript-to-Lean semantic equivalence theorem is claimed.

---

## 3. Track `W10` — Hybrid `7` YaRN / `21` SWA + QK-Norm Quantization Stability (`w10_swa_yarn_qknorm/`)

### 3.1 Lean `4.36.0` Pure-`Init` Certificate (`SWAYaRNQKNormCert.lean`, `180/180` public theorems)
All `180` public theorems (`132 []`, `15 [propext]`, `1 [Quot.sound]`, `32 [propext, Quot.sound]`; `0` private, `0` disallowed axioms, `0` warnings, `AXIOMS_LOG_EXACT_MATCH=1`, `leanchecker --fresh` `RC=(0,0)`) certify:
1. **Universal Cauchy-Schwarz, QK-Norm Logit Ceiling & Outlier-Invariant Quantization Perturbation:**
   - `lagrange_identity` (`dot q k ^ 2 + crossSumSq q k = normSq q * normSq k`), `cauchy_schwarz`, `holder_l1_linf`, `l1_l2_cauchy`.
   - `qknorm_logit_ceiling` (`normSq q <= Bq ∧ normSq k <= Bk -> dot q k ^ 2 <= Bq * Bk`) and exact scale cancellation `outlier_scale_cancellation` (`M^2` cancels algebraically for any pre-norm scalar outlier `M`).
   - Unnormalized collapse: `unnormalized_outlier_blowup` and **`midrise_unbounded_error`** (for any `b >= 1` and cap `C`, midrise quantization with half-step `h = C + 2` has peak `M = (2^b - 1) h > C` and forces distance `>= h > C` from `0` and `>= C + 1 > C` from `1` at every grid level `j < 2^b`).
   - Quantized logit perturbation bounds strictly independent of pre-norm outlier scale `M`: `dot_bilinear_error`, `three_squares_ineq`, **`quantized_logit_perturbation_bound`** (`(dot (q+dq) (k+dk) - dot q k)^2 <= 3 * (Bq*ek + eq*Bk + eq*ek)`), **`kv_only_logit_perturbation_bound`** (`<= Bq * ek`), and **`coord_bounded_kv_perturbation`** (`<= Bq * d * delta^2`).
2. **Exact `Aion-2.3B` Architecture, Hybrid KV Ratio, `L = 3W` Crossover & Direct-Mask Sensitivity Separation:**
   - **Exact Parameter Catch:** `aionYarnLayers = [2, 3, 4, 9, 13, 15, 16]` (`7` sorted layers `< 28`, `21` SWA layers, `28 = 4 * 7`); `arch_embedding_product` (`200029 * 2048 = 409,659,392`), `arch_corrected_subtotal_eq` (`409,659,392 + 28 * 67,113,216 = 2,288,829,440`), and **`arch_final_total_eq`** (`2,288,829,440 + 2,048` final RMSNorm `= 2,288,831,488`).
   - **Exact Hybrid KV Footprint (`hybridKV L W = 7*L + 21*min L W`, `fullKV L = 28*L`):** `hybridKV_short_zero_savings` (`L <= W -> hybridKV L W = fullKV L`), `hybrid_lt_full_strict` (`W < L -> hybridKV L W < fullKV L`), `full_lt_four_hybrid` (`0 < L, 0 < W -> fullKV L < 4 * hybridKV L W`), `hybrid_exact_gap_w` (`W <= L -> 4*hybridKV L W - fullKV L = 84*W`), exact `W = 2048` ratios (`2048 -> 1/1`, `4096 -> 5/8`, `6144 -> 1/2`, `32768 -> 19/64` = `70.3125%` savings), and formal asymptotic `1/4` convergence `hybridKV_asymptotic_quarter`.
   - **Exact `L = 3W` Symmetric Mixed Crossover (`SOP-22b` Discovery):** `mix42sym_lt_unif3` (`0 < L < 3W -> bitsMix42Sym < bitsUnif3`), `mix42sym_eq_unif3` (`bitsMix42Sym (3W) W = bitsUnif3 (3W) W`), and **`unif3_lt_mix42sym`** (`3W < L -> bitsUnif3 < bitsMix42Sym`, proving symmetric `4b/2b` costs **`+13/57` (`+22.81%`)** MORE total KV bits than uniform `3b` at `L = 16W`!).
   - **Unconditional Asymmetric `SiliQuant` Dominance:** `mix42k2v_lt_unif3` (`42L + 84 min(L,W) < 42L + 126 min(L,W)` for ALL `L > 0, W > 0`), `mix32k2v_lt_unif32`, and `mix32k2v_lt_unif3`.
   - **Direct-Mask Visibility & Simplex Output Bound:** `layer_visibility_separation`, `visibleLayerCount_seven` (for any `tk + W <= tq`, exactly `7` of `28` layers — all `7` YaRN, `0` SWA — directly attend to `tk`, `4x` per-layer concentration), and universal **`simplex_attention_output_bound`** (`|dot ph vh - dot p v| <= l1Diff ph p * Vmax + S * epsV`).

### 3.2 Independent Python Stdlib Oracle & 28-Layer Synthetic Proxy (`verify_w10_swa_yarn.py`, `w10_results.json`)
- **Exact `Fraction` Checks & `7/7` R5 Controls:** `72` exact rational vector trials across `n = 0..8` and `8` seeds; exact checkpoint table at `W = 2048` (`1024 -> 1`, `2048 -> 1`, `4096 -> 5/8`, `6144 -> 1/2`, `16384 -> 11/32`, `32768 -> 19/64`, `262144 -> 131/512`); all `7/7` R5 controls rejected (`cauchy_schwarz`, `normalized_ceiling`, `layers`, `memory_saving`, `sym_crossover`, `visibility`, `output_bound`).
- **Exp A — QK-Norm vs Unnormalized under Heavy-Tail Radial Outliers (`L = 128`, `8` seeds × `28` layers = `224` queries, `9,856` visible logits, joint K/V+W quant):**

| Outlier `M` | Mode | 2b Max Err / KL / SQNR (dB) | 3b Max Err / KL / SQNR (dB) | 4b Max Err / KL / SQNR (dB) |
|---:|---|---:|---:|---:|
| `1` (null) | `raw` | `4.2005` / `0.3483` / `-0.056` | `1.8216` / `0.0534` / `+7.997` | `1.0151` / `0.0118` / `+14.642` |
| `1` (null) | `rms` | `3.2465` / `0.2454` / `+1.390` | `1.3093` / `0.0519` / `+8.221` | `0.7328` / `0.0113` / `+15.021` |
| `10` | `raw` | `42.5243` / `6.4039` / `-2.369` | `20.3878` / `0.8423` / `+3.232` | `7.4821` / `0.1384` / `+10.380` |
| `50` | `raw` | `225.0525` / `36.9550` / `-2.571` | `101.9390` / `6.4598` / `+0.366` | `37.4106` / `1.4731` / `+4.578` |
| `200` | `raw` | `909.5331` / `152.2714` / `-2.637` | `407.7560` / `27.3720` / `+0.098` | `149.6424` / `6.9699` / `+3.560` |
| **`10 / 50 / 200`** | **`rms`** | **`3.2465` / `0.2454` / `+1.390`** | **`1.3093` / `0.0519` / `+8.221`** | **`0.7328` / `0.0113` / `+15.021`** |

  QK-RMSNorm is invariant to 8 decimal places across `M ∈ {1, 10, 50, 200}`, whereas raw attention collapses (`4b` max logit error `149.64` vs `0.733`, KL `6.97` vs `0.0113`, SQNR `+3.56` vs `+15.02 dB`). On the `M = 1` Gaussian null, raw and RMS differ by `<0.38 dB` at 4-bit, confirming the gain comes specifically from heavy-tail outlier suppression.
- **Exp B & C — Hybrid KV Allocation (`L = 128`, `W = 16`, `8` seeds) & Honest `SOP-22b` Boundaries:**

| Policy | Bits / `W` at `16W` (vs `unif33`) | Prefix / Global Top-1 / KL / SQNR (dB) | Local / SWA Top-1 / KL / SQNR (dB) |
|---|---:|---:|---:|
| `FP64` | ref | `1.0000` / `0.0000` / exact (`0.0000` on SWA) | `1.0000` / `0.0000` / exact |
| `uniform33` (`3bK3bV`) | `798` (`0.0%`) | `0.6786` / `0.1144` / `7.264` | `0.7798` / `0.1333` / `7.711` |
| `uniform32` (`3bK2bV`) | `665` (`-16.7%`) | `0.6786` / `0.1144` / `6.795` | `0.7798` / `0.1333` / `7.039` |
| `mixed44_22` (`4b/2b` sym) | **`980` (`+22.8%`)** | `0.9107` / `0.0312` / `13.082` | `0.7500` / `0.4195` / `3.601` |
| **`mixed42_22` (`4bK2bV / 2bK2bV`)** | **`756` (`-5.3%`)** | **`0.9107` / `0.0312` / `11.583`** | `0.7500` / `0.4195` / `3.601` |
| `mixed32_22` (`3bK2bV / 2bK2bV`) | `644` (`-19.3%`) | `0.6786` / `0.1144` / `6.795` | `0.7500` / `0.4195` / `3.601` |
| `inverted22_44` (`2b/4b` neg ctrl) | `616` (`-22.8%`) | `0.7946` / `0.3681` / `5.038` | `0.9226` / `0.0316` / `13.329` |

  *Nuance on `inverted22_44` negative control:* On global prefix retrieval, `inverted22_44` severely degrades calibration (`KL = 0.3681`, `11.8x` worse than `mixed42_22`; max logit error `7.789` vs `1.376`; SQNR `5.038` vs `11.583 dB`) and drops top-1 from `91.07% -> 79.46%` (the 2b midrise corner snapping marginally lifts raw argmax above 3b `67.86%` on the single-competitor cosine proxy despite worse KL and SQNR).

### 3.3 Honest Scope Boundaries (`W10` — Verdict `PARTIAL`)
1. **Short-context zero savings (`L <= W`):** SWA saves `0%` KV memory when `L <= W`.
2. **Symmetric `4b/2b` refutation for `L > 3W`:** True SWA ring-buffer accounting makes symmetric `4bK4bV` YaRN + `2bK2bV` SWA strictly MORE expensive than uniform `3bK3bV` whenever `L > 3W` (`+13/57 = +22.81%` at `16W`); unconditional memory savings require asymmetric `4bK2bV` YaRN + `2bK2bV` SWA.
3. **Local-window precision cost:** Dropping SWA layers to `2bK2bV` incurs `-2.98` pp local SWA top-1 (`77.98% -> 75.00%`) and `-4.11 dB` local SWA SQNR (`7.711 -> 3.601 dB`).
4. **Synthetic single-layer proxy boundary:** Stage-1 evaluates independent last-query probes without trained `Aion-2.3B` checkpoint weights, rotary phases, or multi-layer residual propagation (deferred to Stage-2 GPU evaluation if promoted).
