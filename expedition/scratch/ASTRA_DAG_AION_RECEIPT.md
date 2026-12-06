# Wave-5 Devin `fusion` Exact-Operator Sprint Receipt (`astra-dag-aion`, `#6979`)

- **Date (UTC):** `2026-12-06T04:34Z`
- **Worker:** `astra-dag-aion` (driven via Devin `fusion` = `fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`, unlimited `swe-2-1-xhigh`, and free `swe-2-flash-medium` + independent host verification)
- **Spend & Compliance:** **`$0.00`** GPU/API spend; **CPU-only offline** (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`); **`H4` 100% compliant** (`0` Claude/Anthropic calls); `0` PyTorch; `0` GPU; `0` weight downloads; **100% clean-room `AGPL-3.0` wall** (`0` lines copied from `novaspivack/eos`; read ONLY our local Dec-05 dossiers); peak Python RSS **`23.63 MiB`** (`<< 300 MiB` cap); `PYCACHE=0`, `0` `.lake/` dirs, `0` bare `assert`s, `0` host-path literals, `0` CRLF, `0` symlinks.
- **Study Root:** `$HOME/Projects/expedition/studies/astra-dag-aion/` (`22` verified files = `10` each in `w9_dag_ownership_guard/` and `w10_swa_yarn_qknorm/` + `STAGE1_VERDICT.json` + `STAGE1_REPORT.md`).

---

## 1. Mission Verdicts & Lean `4.36.0` Kernel Summary

| Track | Scope & Study Subdir | Verdict (`Law-4`) | Pure-`Init` Lean `4.36.0` (`0`w) | `leanchecker --fresh` | Python `3x -I` / UT / R5 / Peak RSS |
|---|---|---|---|---|---:|
| **`W9`** (`EXP-MNM-EOS-ALETHEIA-DAG-GUARD-BRAID`, `EV=21/1`) | Clean-Room Multi-Agent DAG/Ownership Guard + CAS Commutativity (`w9_dag_ownership_guard/`) | **`STAGE1_PROMOTED`** (`N0+N1`) | `DAGGuardCert.lean`: **`118/118 []`** (`0` priv, `0` disallowed, `AXIOMS_LOG_EXACT_MATCH=1`) | **`RC=(0, 0)`** (`48.03s` / `68.00s`, `0 B` out/err) | `3/3` bit-exact (`e7919ca05502`), `16/16` UT, `9/9` R5, `22.36 MiB` |
| **`W10`** (`EXP-AION-23B-SILIQUANT-QAT-TARGET`) | Hybrid `7` YaRN / `21` SWA + QK-Norm Quantization Stability (`w10_swa_yarn_qknorm/`) | **`PARTIAL`** (`N0+N1`, `SOP-22b` scoped) | `SWAYaRNQKNormCert.lean`: **`180/180`** (`132 []`, `15 [propext]`, `1 [Quot.sound]`, `32 [propext, Quot.sound]`; `0` priv, `0` disallowed, `AXIOMS_LOG_EXACT_MATCH=1`) | **`RC=(0, 0)`** (`55.42s` / `48.94s`, `0 B` out/err) | `3/3` bit-exact (`8e95a3c68ab2`), `8/8` UT, `7/7` R5, `23.63 MiB` |
| **TOTAL** | `studies/astra-dag-aion/` | `1 PROMOTED + 1 PARTIAL` | **`298 / 298` public** (`250 []`, `48 <= {propext, Quot.sound}`), `0` warnings | **`4 / 4` `RC=0`** | `6/6` bit-exact, `24/24` UT, `16/16` R5, max **`23.63 MiB`** |

---

## 2. Key Verified Findings & Honest `SOP-22b` Boundaries

### `W9` (`EXP-MNM-EOS-ALETHEIA-DAG-GUARD-BRAID`, Verdict: `STAGE1_PROMOTED`)
- **Lean `118/118 []` (`DAGGuardCert.lean`):** Proves static disjoint-patch & structural vector commutation, **true sequential state-dependent framed-worker commutation** (`framed_worker_sequential_commutation`), arbitrary sequential wave permutation invariance (`execWave_permutation`), prefix-glob overlap soundness/completeness (`nonoverlap_exclusive`, `overlap_has_common_extension`), universal sequential overlap order-collision (`overlap_sequential_order_collision`), clean-room `PlanNode` model of the acyclic-only validator defect (matching dossier-reported `plan.ts` P1; certifies the clean-room `PlanNode` model boundary, not upstream AGPL-3.0 `plan.ts` source: `witness_naive_success_guarded_failure_collision`, `dedupNat_mem_iff`, `dedupNat_noDup`), topological rank -> acyclicity & 3-cycle refutation, phase-funnel discrete IVT (`steps_discrete_ivt`) & reachability-preserving transitive reduction (`edge_closure_substitution`), `Pause > Resume` causal join-semilattice (`ctrl_merge_algebra`, `ctrlFold_permutation`, `resumeAt_correctness`), CAS stale-`headHash` rejection & zero lost updates (`concurrent_stale_head_rejected_no_lost_update`), zombie `claim_epoch` fencing (`zombie_epoch_lt_rejected`), trace serializability & disjoint rebase equivalence (`rebased_two_step_chain`), and exact `1x + 8x <= 9x` retry budget + separate-tree `1x -> 8x <= 9x` scaling gate (linear `8x <= 9x`, quadratic `64x > 9x`, and exact `O(n log n)` biconditional **`nlogn_scaling_8x_le_9x_iff`**: `workNLogN a b (k+3) <= 9 * workNLogN a b k ↔ 24*b <= a + b*k`).
- **Independent Python Stdlib Oracle (`verify_w9_dag_guard.py`):** Exhaustively verified `676` disjoint static cases, `64` local worker tables, `384` 4-worker wave orders, `64` collisions, `225` prefix pairs, all `4,096` loopless 4-node graphs (`543` DAGs, `468` redundant edges removed, `1,536` confluent topological executions under incomparable-pair disjointness), `512` graph/phase assignments, `120` control-message orders (`600` prefixes), `2,400` seeded CAS traces (`12` seeds `901..912`, `14,400` accepted, `26,006` rejections, `2,400` rebase pairs, **`0` lost updates** after quiescent drain), `6,656` retry + `7,000` `n log n` scaling cases, and **`9/9` R5 adversarial controls rejected** (including `same_level_only`, proving equal-level disjointness is insufficient when cross-level incomparable workers share keys).
- **Clean-Room `PlanNode` Model Boundary (`W9-P1-1` Closure):** `DAGGuardCert.lean:766-867` certifies our bespoke clean-room Lean `PlanNode` / `naiveValid` / `guardedValid` model matching the dossier-reported `plan.ts` P1 acyclic-only validator defect; upstream `AGPL-3.0` `novaspivack/eos` `plan.ts` source is intentionally excluded under the clean-room wall and no formal TypeScript-to-Lean semantic equivalence theorem is claimed.

### `W10` (`EXP-AION-23B-SILIQUANT-QAT-TARGET`, Verdict: `PARTIAL`, `SOP-22b` Scoped)
- **Lean `180/180` (`SWAYaRNQKNormCert.lean`, `132 [] / 15 [p] / 1 [Q] / 32 [p,Q]`):** Proves universal `lagrange_identity`, `cauchy_schwarz`, `holder_l1_linf`, `l1_l2_cauchy`, `qknorm_logit_ceiling`, algebraic `outlier_scale_cancellation`, `unnormalized_outlier_blowup`, **`midrise_unbounded_error`** (universal over `b >= 1`, `C`, all `j < 2^b`), `quantized_logit_perturbation_bound` (`<= 3*(Bq*ek + eq*Bk + eq*ek)`), `kv_only_logit_perturbation_bound` (`<= Bq*ek`), `coord_bounded_kv_perturbation` (`<= Bq*d*delta^2` strictly independent of outlier scale `M`), exact `Aion-2.3B` parameter decomposition catching the **`+2,048` final RMSNorm** (`409,659,392 + 28 * 67,113,216 = 2,288,829,440` + `2,048 = 2,288,831,488`), exact hybrid `7` YaRN `[2,3,4,9,13,15,16]` / `21` SWA KV footprint (`hybridKV_short_zero_savings`, `hybridKV_asymptotic_quarter` -> `1/4`, `19/64` at `32768`), exact **`L = 3W` crossover** for symmetric `4b/2b` (`mix42sym_lt_unif3`, `mix42sym_eq_unif3`, `unif3_lt_mix42sym`), unconditional dominance of asymmetric **`4bK2bV` YaRN + `2bK2bV` SWA** (`mix42k2v_lt_unif3`) and `3bK2bV/2bK2bV` (`mix32k2v_lt_unif32`, `mix32k2v_lt_unif3`), direct-mask `visibleLayerCount_seven` (`7` of `28`, `0` SWA at distance `>= W`, `4x` concentration), and universal `simplex_attention_output_bound`.
- **Independent Python Stdlib Oracle & 28-Layer Synthetic Proxy (`verify_w10_swa_yarn.py`):**
  - **Exp A (`L=128`, `8` seeds, `224` queries, joint quant):** QK-RMSNorm is invariant to 8 decimal places across `M ∈ {1, 10, 50, 200}` (`4b` max err `0.7328`, KL `0.0113`, SQNR `+15.021 dB`), whereas unnormalized raw collapses (`M=200` `4b` max err `149.6424`, KL `6.9699`, SQNR `+3.560 dB`; `2b` max err `909.5331`, SQNR `-2.637 dB`). On the `M=1` Gaussian null, raw and RMS differ by `<0.38 dB` at 4-bit.
  - **Exp B & C (`L=128`, `W=16`, `8` seeds) & Honest `SOP-22b` Scope:**
    1. `L <= W` saves **`0%`** SWA memory (`ratio = 1/1`).
    2. Naive symmetric `4bK4bV` YaRN + `2bK2bV` SWA is **refuted** on total KV bits for `L > 3W` (`980W` vs `798W` uniform `3bK3bV` at `16W` = **`+13/57` (`+22.81%`) memory premium**).
    3. **SiliQuant asymmetric `4bK2bV` YaRN + `2bK2bV` SWA** uses **`756W`** (`-5.26%` LESS total KV bits than uniform `3bK3bV`, strictly cheaper for ALL `L >= 1, W >= 1`) while raising global prefix-needle top-1 **`67.86% -> 91.07%` (`+23.21` pp)** and output SQNR **`7.264 -> 11.583 dB` (`+4.32 dB`)**.
    4. Cutting SWA layers to `2bK2bV` pays an explicit local-window trade-off (`77.98% -> 75.00%` local SWA top-1, `7.711 -> 3.601 dB` local SWA SQNR, `-4.11 dB`).
    5. `72` exact `Fraction` vector trials + **`7/7` R5 adversarial controls rejected**. Proxy probes are single-layer independent last-query masks (no trained `Aion-2.3B` weights or multi-layer residual stack).

---

## 3. Devin Execution Tally (`H4` 0-Claude, `$0.00` Spend)

| Pass | Model (`ext_worker_run.py --cli devin`) | Target | Outcome & Wall Time |
|---|---|---|---|
| 1 | `fusion` (`gpt-6-2-astra-high + swe-2-1-medium`) | W9 primary build | `rc=124` (`1260.0s`; `verify_w9_dag_guard.py` + `test_w9_dag_guard.py` + `DAGGuardCert.lean` foundation compiled) |
| 2 | `fusion` | W10 primary build | `rc=124` (`1260.0s`; `verify_w10_swa_yarn.py` + `test_w10_swa_yarn.py` + `SWAYaRNQKNormCert.lean` foundation; caught `+2,048` RMSNorm) |
| 3 | `fusion` | W9 pass-2 completion | **`rc=0`** (`513.2s`; `118/118 []`, `leanchecker RC=(0,0)`, `3x -I` bit-exact, `16/16` UT, `W9_DEVIN_RECEIPT.md`) |
| 4 | `fusion` | W10 pass-2 universal proofs | `rc=124` (`1260.0s`; `180` universal theorems written, `mirroredLevel` midrise fix, 2 one-line proof fixes left) |
| 5 | `swe-2-1-xhigh` (unlimited) | W10 pass-3 polish | **`rc=0`** (`454.8s`; fixed 2 lines, `180/180` `VerifyAxioms.lean` + `axioms.log`, `leanchecker RC=(0,0)`, `w10_results.json`, `W10_DEVIN_RECEIPT.md`) |
| 6 | `swe-2-flash-medium` (free, `--read-only`) | Cross-study parity & Law-4 audit | **`rc=0`** (`119.9s`; `P0: 0 | P1: 0`, `VERDICT: PASS`; verified all 31 W9 + 36 W10 cited theorems, `118`/`180` counts & axioms verbatim) |

- **Totals:** `4` Devin `fusion` + `1` `swe-2-1-xhigh` + `1` `swe-2-flash-medium` (`6` total Devin invocations), **`0` Claude calls (`H4 PASS`)**, **`$0.00` GPU/API spend**.

---

## 4. Verification & Artifact SHA-256 Manifest (`22` Files)

- **Audit-Check:** `aletheia audit-check $HOME/Projects/expedition/studies/astra-dag-aion --lean-audit --allow-project-import DAGGuardCert --allow-project-import SWAYaRNQKNormCert --safety-scan --include-host-hygiene --strict-ancestors` -> **`PASS`** (`22` files, `0` findings, `0` notices, `PYCACHE=0`, `0 .lake/`).

| File (`studies/astra-dag-aion/...`) | Bytes | SHA-256 |
|---|---:|---|
| `STAGE1_REPORT.md` | `16,554` | `c79e54fae5f1eae752a60cd7987b93521c3eaebd2bf50936f54e8268bb9dfd67` |
| `STAGE1_VERDICT.json` | `10,577` | `0554d3788e92749551e129916550f3d63a1631a8c9c1a26addef7da2b092d58c` |
| `w9_dag_ownership_guard/DAGGuardCert.lean` | `47,938` | `603349e6b6861272898ce7282281bac8333e18b4ed16eafd56bc60a4df55a0f5` |
| `w9_dag_ownership_guard/VerifyAxioms.lean` | `4,606` | `1a366b86ffc7551a2094dbdfe6add34ce9da555621a6acae218b1a56fbdb6a8f` |
| `w9_dag_ownership_guard/axioms.log` | `6,710` | `9664d7f2ca220e4deef47f989214a4a9b1f371c9c43d1466704ae876174dc22c` |
| `w9_dag_ownership_guard/lake-manifest.json` | `128` | `e4c485f3f7a5bd23123c36bfe80a39277f93df7e889204a7afe088c93427188b` |
| `w9_dag_ownership_guard/lakefile.toml` | `172` | `5d8834d5f87c183944c2d43d8313b579a37f54a687d2ee3c1d93087e3191fc8a` |
| `w9_dag_ownership_guard/lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `w9_dag_ownership_guard/verify_w9_dag_guard.py` | `24,614` | `90c4a271382c8b94d00c789b35d0199cdf0d5fe962446217a4467d31565fe851` |
| `w9_dag_ownership_guard/test_w9_dag_guard.py` | `6,516` | `a77372956d28cd515b8a9d120df5550524ca4606dcc9f6dfa14ea31211a878ed` |
| `w9_dag_ownership_guard/w9_results.json` | `2,126` | `e7919ca0550221d0dd203f0a585814b63a6fa5571bb207a6171ab2d20acdca1c` |
| `w9_dag_ownership_guard/W9_DEVIN_RECEIPT.md` | `3,700` | `163aa775bea83f9072cb17a869b6f9365ee69711a67909f654a0890dfd394966` |
| `w10_swa_yarn_qknorm/SWAYaRNQKNormCert.lean` | `44,447` | `eea95c1675363f094418e78099ad002b15b497d84b7ea98921cb31ea4c1fc0ba` |
| `w10_swa_yarn_qknorm/VerifyAxioms.lean` | `6,512` | `7b88a9677d9f4d2156afcec7abd0106e9db17dc2d10d7b52efd8306ef538063c` |
| `w10_swa_yarn_qknorm/axioms.log` | `10,066` | `a8c564e6d2a9f64b40c05b8b666db7cf70f76cc983b7324d99c12acee9b43bb5` |
| `w10_swa_yarn_qknorm/lake-manifest.json` | `125` | `66487fab7a85e068bf9313d49ca42cfe94630938c6232f37fe08852cc42a2655` |
| `w10_swa_yarn_qknorm/lakefile.toml` | `179` | `7ccd4e6d3fa12003479d2643a809b86ea697cf26defdf3341961ff34edfa8fe1` |
| `w10_swa_yarn_qknorm/lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `w10_swa_yarn_qknorm/verify_w10_swa_yarn.py` | `22,098` | `b2095ecc245951c2bda514f66d53eb9803b7b8c9b1b443313a8efb9dcda1a397` |
| `w10_swa_yarn_qknorm/test_w10_swa_yarn.py` | `5,014` | `395b44bffc62181b124c86e6818c76dd0b4354c0442701f45018ffc95e4cd1bb` |
| `w10_swa_yarn_qknorm/w10_results.json` | `253,367` | `8e95a3c68ab2e7fef3fda7184f4bbfdef88e0fe29f714e426f31674293482038` |
| `w10_swa_yarn_qknorm/W10_DEVIN_RECEIPT.md` | `8,461` | `3fa2eb25f7a024d304c2fe9f0f57a2f2191357776c536648112bf67377778439` |
