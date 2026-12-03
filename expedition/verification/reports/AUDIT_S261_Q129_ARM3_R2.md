# Blinded External Audit Report — Track S261 / EXP-Q129 Arm 3 (Round 2 Confirmation)

- **Target:** `track-s261-transverse-interpretability/arm3_real_llm_tomography/` + `PREREG_Q129.md` + `PRIOR_ART_AND_GAP_AUDIT_Q129.md` + `PRIOR_ART_ADDENDUM_Q129_BOOST.md` + `verification/reports/AUDIT_S261_Q129_ARM3_R1.md`
- **Audit Round:** `R2` (Independent Blinded Confirmation & Regression Audit, `SOP-11` / `H4` non-Claude ML domain, strictly CPU-only / `0` GPU / `0` weights)
- **Timestamp (UTC):** `2026-12-02T16:12:00Z` (external worker finished `2026-12-02T16:10:21Z`)
- **Auditor Harness / Model:** `qwen` / `qwen4-max` (invoked via `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --cwd $HOME/.cache/aletheia-snaps/s261_q129_a3_r2_audit/r2 --timeout 1200 --scope systems`, `rc=0`, `elapsed=928.2s`, `18` read-only tool turns [`19` model turns, `duration_ms=785182`, `is_error=False`], `prompt_sha256=f48b74ad80d235938d8c0d73f5308ee842917b0dc3bc8ae5dc341f883eac8dc6`, `raw_log_sha256=b227cb40bbb1b44505ac6c1b46db3e5cfb98a06d8998079e96cdbc685a0172ea`, `extracted_critique_sha256=e8d6b26b0ed26e9b5df03dec8f299877ea5921ad20746d2be72e6d09cde72b03`, isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt with `0` reviewer model/vendor/tier/CLI names, `0` host paths outside `.`, and `<= 450L` file slices)
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 3`** — ALL `12/12` R1 findings (`P1-1..P1-7`, `P2-1..P2-5`) **CLOSED**; `0` regressions; `3` minor non-gate-affecting residual `P2` disclosure/consistency nits; Arm 3's Stage-1 self-verdict is honestly locked at **`PARTIAL_CAUSAL_FALSIFIED_NO_GO_FOR_PAPER`** with `overall_pass = false`, `kill_gates = {KG_3_1: true, KG_3_2: false, KG_3_3: false, KG_3_4: true}`, `paper_bar_condition2.status = "NO_GO_FOR_PAPER_HONEST_NEGATIVE"`, `models_clearing_bar = []`, and `novelty_tag = "N0"`)

---

## 1. Audited Snapshot SHA-256 Manifest (14 Files, `0` Weights / `.pt` / `.npy` / `.pyc` / ELF / Symlinks)

| File | Lines | SHA-256 |
| :--- | :---: | :--- |
| `PREREG_Q129.md` | 108 | `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55` |
| `PRIOR_ART_AND_GAP_AUDIT_Q129.md` | 120 | `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c` |
| `PRIOR_ART_ADDENDUM_Q129_BOOST.md` | 18 | `92304afda20e7a287d94b6eb65360b9e384b6f7f4b05142b7fdafb30183c2bc5` |
| `verification/reports/AUDIT_S261_Q129_ARM3_R1.md` | 141 | `573f846904679cf6cb582ee64a7bacd783f2695ecf328d42e7f892035f65e9cc` |
| `arm3_real_llm_tomography/arm3_verify.py` | 6,495 | `092bfa89f202f86d6b77311dee3bc3194cd618fb559683d236064d11f6b5cff0` |
| `arm3_real_llm_tomography/STAGE1_REPORT.md` | 148 | `48a713764af6b32dc8dd9bee8a480000c122a608dbced62168f22d3cdf4be8a2` |
| `arm3_real_llm_tomography/STAGE1_VERDICT.json` | 3,816 | `3f30dfb431a8761103d9074519b5897971d944e44ab65de12820d1edae62b679` |
| `arm3_real_llm_tomography/metrics_gemma4.json` | 12,410 | `b0fcce964bab3d76c18274644c3c1873b4e3a3f9840ba5f5e772d8f7d4ddde9a` |
| `arm3_real_llm_tomography/metrics_gemma4_siligemma.json` | 1,418 | `ba5363e97873374ccd154207e419dbb460f519d6a1be2a26224a99e68783cf16` |
| `arm3_real_llm_tomography/metrics_inkling.json` | 2,828 | `c10f11be20f36a3bec0d99bf36f97dfbc065f44e522847d6ab13312ff45f13ad` |
| `arm3_real_llm_tomography/metrics_inkling_silqing.json` | 4,144 | `f8039301f897613ff4097912b386d2d7c0a6455f5144d875a7c01d17bd91c1dd` |
| `arm3_real_llm_tomography/metrics_qwen_base.json` | 12,517 | `0a473e5a7d74637f4d246a40d263dafe2f98612c3c6bb26ca9fcc4e1aef15914` |
| `arm3_real_llm_tomography/metrics_qwen_inst.json` | 12,517 | `50aef85d3d0e1c09253559096060b1db92e5de395a2cef31e6a1c1437db4ebcd` |
| `arm3_real_llm_tomography/metrics_qwen_siliqwen2.json` | 717 | `0fc1a973588dd71583fb745f3f47a1eec09e6f35f72f9a1bd61270ebf392d007` |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **3x Isolated CPU Parity (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error` on `arm3_verify.py --cpu-selftest --check --test` inside read-only snapshot `r2/`):**
  - **PASS (`RCs=0/0/0`)**, **BIT-IDENTICAL** across all three modes (`stdout sha256: ee89d3355cb82d7074a4a1fadda35fb64537f9d9a566f11a310353e414c60540`).
  - `cpu_selftest.status: "PASS"` (`kappa2_triple: [-0.876347, 0.0, 0.411812]`, `conservative_skew: 4e-08`, `conservative_holonomy: 1.48e-06`, `nonconservative_holonomy: 0.227822`, `stokes_parity_err: 2.024e-05`, `tokenizers`: `gemma4 bos_enforced=2`, `qwen_siliqwen2 bos_enforced=151643`, `inkling/qwen_base/qwen_inst bos_enforced=null`, `5` suites + `16` utility prompts verified each).
  - `check.check_integrity_pass: true`, `overall_pass: false`, `scientific_outcome: "PARTIAL_CAUSAL_FALSIFIED_NO_GO_FOR_PAPER"`, `novelty_tag: "N0"`, `kill_gates: {KG_3_1: true, KG_3_2: false, KG_3_3: false, KG_3_4: true}`, `paper_bar_condition2: {models_clearing_bar: [], passed: false, requires_qwen_plus_other: true, second_order_waivers_allowed: false, status: "NO_GO_FOR_PAPER_HONEST_NEGATIVE"}`.
  - `test.all_passed: true` (`20/20` R5 controls PASS: `R5_1_prereg_sha_tamper`, `R5_2a`–`R5_2f` strict JSON, `R5_3_strict_eq_bool_int_negzero`, `R5_4_tied_potential_zero_curl_holonomy`, `R5_5a`/`b`/`c` NVML power/disclaimer/throttle tamper, `R5_6_hygiene_weights_assert_leak_rng_detection`, `R5_7a`–`R5_7g` BOS/`6.5 GiB` VRAM/teardown/`nvidia-smi < 50 MiB`/`AUC > 1`/`KL > 0.15`/SiliQwen BOS tamper).
- **Static & Host-Hygiene Audit (`aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene --strict-ancestors --json`):**
  - **15/15 PASS** (all `14` snapshot source files + `arm3_real_llm_tomography/` directory [`files_scanned: 10`]; `leak_count=0`, `safety_findings_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`, `ancestor_permission_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`).
- **Router Numerical & Targeted Source Cross-Check (`<= 120L` slices):**
  - **Receipt/Verdict Sweeps:** Independently verified `495/495` ablation AUC/top20 values strictly in `[0.007521, 1.0]`; `87/87` steering `utility_kl_at_best_alpha_max <= 0.149581 <= 0.15` (`30` infeasible depth-method cases failed closed to `0.0`); all `7` `J/tok` denominators (`logical_sequence_tokens_per_full_model_eval`) match `energy_wh_run * 3600 / tokens_processed` to 5 decimal places; all `7` runs report `post_teardown_nvidia_smi_mib = 2.0`, `post_teardown_verified_in_parent = True`, `nvml_throttle_fail_cnt = 0` (`2,379`–`5,278` OK polls), and `in_proc_post_teardown_nvidia_smi_mib` `{5.0, 214.0, 222.0, 2.0, 222.0, 222.0, 2.0}`.
  - **Targeted Source Slices Verified (`arm3_verify.py`):** `480-555` (`P2-5` AST RNG `default_rng()`/`torch.*`), `605-795` (`P2-2` NVML throttle bitmask + timestamped trapezoid integration), `1240-1360` (`P2-1` `v_svd[:, :k]` right singular vectors $V_k V_k^\top$ + untied `compute_sublayer_jtj_energy`), `1400-1430` (`P2-4` `full_d_skew_mode`), `1570-1635` (`P2-4` `paired_cohens_d` `None`, `(1+k)/(B+1)`, `finite_perm_z`), `1875-1935` (`R2-1` Gemma-4 `mask_map` line `1896`), `2185-2255` (`P2-1` distinct `attn_jtj_e`/`mlp_jtj_e`), `2520-2685` (`P1-2` `[0,1]` clip + overshoot, `P2-1` corpus LOO `j_lens`), `2785-3020` (`P1-3`/`R2-2`/`R2-3` k-fold CV + exact fold KL + `[0]` removal + `best_alpha` selection + `specificity_under_kl_cap` aggregation), `3040-3165` (`P2-3` `0o700` cache dir, binary SHA, `.slqi` SHA/bytes), `3220-3280` & `metrics_inkling_silqing.json:4035-4144` (`P1-5` `kp==4` orbit capture + `delta_rho_34` non-zero + `copy` damping), `3600-3675` (`P2-2` logical tokens, `R2-1` Inkling `create_sliding_window_causal_mask`), `4100-4335` (`P1-2`/`P1-3` Inkling `[0,1]` clip + 2-fold CV), `4555-4655` (`P2-3` `.slgb` SHA + `0o700` `mkdtemp` + `O_NOFOLLOW`/`O_EXCL` + `try/finally`), `4843-4960` (`P1-7`/`P2-3` `run_model_qwen_siliqwen2`, `.slqw` SHA/bytes, `bos=151643`, `0o700` `mkdtemp`), `5100-5650` (`P1-1`/`P1-4`/`P1-5`/`P1-6`/`P1-7` `KG_3_1..KG_3_4`, Haar random-projection null, 3-way Qwen comparison + `siliqwen_1_0_note`, zero 2nd-order waivers), `5723-5825` (`render_stage1_report`), `6135-6200` (`run_check_mode`), `6255-6374` (`R5_5c..R5_7g`), `6395-6465` (`_run_model_via_isolated_worker` parent post-exit `nvidia-smi` check), and `STAGE1_VERDICT.json:3780-3816`.
  - **Line-Citation Refinements on External Critique:** All `12` R1 closures and `3` new `P2` nits hold verbatim; exact verified line numbers refine three minor external citations: `run_model_qwen_siliqwen2` begins at `arm3_verify.py:4843` and checks `.slqw` bytes/SHA at `:4850-4852` (external cited `:4790+` / `:4810-4813`); timestamped trapezoid integration is at `:761-767` (`:744-751` is inside the incomplete-telemetry error dict); and §5 `"zero test-prompt leakage"` prose is at `STAGE1_REPORT.md:86` (external cited `:64`).

---

## 3. Blinded External Auditor Report (`qwen` / `qwen4-max`, verbatim)

All evidence is gathered and cross-checked. Every R1 finding is closed, all gates reconcile with the preregistration, report↔verdict↔receipt parity holds at cell level, and the only new issues are minor, non-gate-affecting P2 observations. Here is the full R2 report.

---

# Independent Blinded Round-2 (R2) Confirmation & Regression Audit — S261 / EXP-Q129 / Arm 3

**VERDICT: PASS**
**P0: 0 | P1: 0 | P2: 3**

Basis: all 7 R1 `P1` and all 5 R1 `P2` findings are **CLOSED**; no gate-affecting regressions; `KG_3_1..KG_3_4`, `paper_bar_condition2`, and `N0` reconcile exactly with `PREREG_Q129.md` and the receipts. The 3 new findings are minor disclosure/consistency observations (P2) that do not alter any gate outcome or printed number. Strictly read-only, CPU-only; no files created/modified; no weights loaded; no GPU workloads.

---

## 1. R1 Closure Table

| ID | Status | Exact `relative_path:line` Evidence & Verification Notes |
| :-- | :-- | :-- |
| **P1-1** post-exit `<50 MiB` + §2 col | **CLOSED** | Gate `arm3_real_llm_tomography/arm3_verify.py:5254-5256` (`verified_parent is True`, `0<=post_smi<50`) & `:5610-5616`; parent post-exit measurement `:6413-6435` (CUDA-free parent, 8×0.25 s retry, overwrites receipt + `verified_in_parent=True`); `in_proc_post_teardown_nvidia_smi_mib` retained separately. All 7 receipts `post_teardown_nvidia_smi_mib=2.0`, `verified_in_parent=true`, in-proc 222/214/5/2/222/222/2 (`metrics_*.json` runtime). Report §2 `Post Exit MiB`=2.0 all rows (cell-parity PASS). R5_7d tamper→`BAD_TEARDOWN_SMI` `:6329-6337`. |
| **P1-2** `[0,1]` AUC | **CLOSED** | Whitebox clip `arm3_verify.py:2604-2605`; streaming clip `:4112-4113`; endpoints forced 0/1; overshoot logged separately (`overshoot_max`) + `raw_unclamped_comb_auc_mean`; tag `auc_normalization=strict_unit_interval_0_1_with_separate_overshoot_log` `:2670/:4147`. **495/495** stored `del/ins/comb/top20` values ∈[0,1]; `comb=0.5(del+ins)`; verdict==receipt. R5_7e `comb_auc=1.1292`→`BAD_AUC_BOUNDS` `:6338-6346`. |
| **P1-3** disjoint CV + exact `KL<=0.15` | **CLOSED** | `n_folds=4 if n_p>=8 else 2` `:2789`; train-only dirs `tr_diff/tr_eap/tr_ig/tr_hvp=np.mean(...[tr_ids])` `:2801-2805` (all 8 methods incl. `eap_grad/eap_ig_grad/hvp_atp_dir`); inkling train-only `:4186-4189`. Exact applied fold-vector KL `kl_vecs` `:2858` + inkling `sw3` `:4232-4256`. Zero over-cap fallback `valid_a_idxs` `:2928-2946` (30 infeasible depth-methods → flip/spec/α=0, `kl_cap_feasible=False`). Spec at `best_alpha_under_kl_cap` `:2938/:4308`. R5_7f `KL=0.31`→`BAD_STEERING_KL_CAP` `:6347-6355`. All stored `utility_kl_at_best_alpha_max<=0.15`. |
| **P1-4** `KG_3_3` zero waivers | **CLOSED** | `model_clears_bar=(auc_hits>=1 or steer_hits>=1) and model_matches_second_order` `:5586-5589` (no `not is_full_wb` waiver); `matches_ig_hvp` requires `is_full_wb`. `models_clearing_bar=[]`, `second_order_waivers_allowed=false` `STAGE1_VERDICT.json:3795-3801`; `status=NO_GO_FOR_PAPER_HONEST_NEGATIVE` `arm3_verify.py:5638`. Inkling `matches_second_order_baselines=false`, `tasks_clearing_auc_bar=1` (honest partial). Gate math re-derived from stored CIs: PASS. |
| **P1-5** `KG_3_2` orbits/copy/nulls | **CLOSED** | Inkling `.slqi` K=1..4 orbits captured at `kp==4` `:3247`; `rho_34` non-identical across arms (all 5 suites), `rho_23` preserved (verified). Copy damping `ink_orbit_copy_globally_damped` `:5409` (`p_copy_rho34=0.000999`, `copy_d_rho34=-0.056115`), `ink_orbit_loc_pass=False` `:5417`. SiliGemma `copy_contaminated=True` `:5430` (`copy_p_holm=[0.001998,0.001998]`, `copy_dk2=-6.431987`), `siligemma_k_loc_pass=False`. Qwen layer-perm + Haar rand-proj nulls `rand_dirs_l` `:5119`, both Holm-corrected. `kg_3_2_pass=qwen AND ink_orbit AND siligemma` `:5495` → **FAIL** honestly (`PARTIAL_FAIL_COPY_CONTAMINATED_OR_NONSPECIFIC_ORBIT`). |
| **P1-6** `KG_3_1` strict AND | **CLOSED** | `t_pass=best_vs_copy["pass"] and best_vs_shuf["pass"]` `:5304` (`|d|>=0.8`, Holm `p<0.01`); 54-test Holm family (whitebox 9 metrics×6) / 36 (inkling 6×6) — re-derived, max err 2.2e-5 (input rounding). Model `>=2` tasks `:5308`, overall `>=2` models `:5312`. gemma4 3/3, qwen_base 2/3, qwen_inst 2/3, inkling 1/3 → 3 models → `KG_3_1=True`. Matches `PREREG_Q129.md:82`. |
| **P1-7** SiliQwen 2.0 exec + 1.0 disclosure | **CLOSED** | `run_model_qwen_siliqwen2` `:4790+`; `.slqw` bytes+SHA `:4810-4813` (`EXPECTED_SLQW_SHA256:148`); BOS=151643 fail-closed; `--verify`→`SLQW_VERIFY_PASS` (`metrics_qwen_siliqwen2.json:715`); NLL+logits parity & 3-way `_compute_qwen_3way_siliqwen_comparison` `:5172+`. R5_7g BOS tamper→`BAD_SILIQWEN_BOS` `:6356-6364`. SiliQwen 1.0 supersession disclosed (`siliqwen_1_0_note`, report §7). 3-way stats re-derived from per-prompt LDs: PASS. |
| **P2-1** `V_kV_k^⊤` + untied + baselines | **CLOSED** | `v_svd=vt_svd.T` `:1258`, `p_orth_jtj=v_svd[:,:k]@v_svd[:,:k].T` `:1261` (right SVs); CPU selftest asserts `==V_kV_k^⊤` & `!=U_kU_k^⊤`. Untied `attn_jtj_e/mlp_jtj_e=compute_sublayer_jtj_energy(fn_attn/fn_mlp,...)` `:2194-2195`, distinct `comp_sym_raw[L*_attn/mlp]` `:2242-2243`. `j_lens` corpus-LOO `:2532-2538`. `tdt_oblique` hybrid disclosed `:2672/:4150`; Inkling `eap` unembed proxy disclosed `:4149`. |
| **P2-2** unified `J/tok` + throttle | **CLOSED** | `tokens_logical+=sum(len(ids))` per full pass `:3615`; all 7 `token_denom_convention=logical_sequence_tokens_per_full_model_eval`; `loop_pass_tokens>=tokens_processed`. Timestamped trapezoid `:744-751`; real throttle bitmask poll `nvmlDeviceGetCurrentClocksThrottleReasons` `:613/:685-697`. R5_5c `:6269`. `J/tok=Wh*3600/tokens` & `avgW=J/dur` verified all 7 (masks 0x44d/0x404/0x405/0x401). |
| **P2-3** SHA + `0700` IPC + `O_NOFOLLOW` | **CLOSED** | `.slqi/.slgb/.slqw` SHA+bytes `:145-148/:3145-3146/:4557-4559/:4810-4813`; native bin/lib SHA recorded. `_private_cache_build_dir` `:3046`; `tempfile.mkdtemp`+`0o700` `:4590/:4893`; `O_CREAT|O_EXCL|O_NOFOLLOW` `:255/:285`; `read_regular_bytes_nofollow`; `try/finally shutil.rmtree`. Receipt SHAs == verdict anchors (re-hashed): PASS. |
| **P2-4** finite `perm_z`/`d`/`p`/`full_d_skew` | **CLOSED** | `paired_cohens_d`→`None` on zero-var `:1575`; `permutation_p_upper=(1+k)/(B+1)` `:1599`; `finite_perm_z`→`None` degenerate `:1607`; `full_d_skew_mode` `:1418`. 24 perm p-values all multiples of 1/1001 (min 0.000999); `zero_std_undefined`↔`cohens_d is None` consistent; no ±100 sentinel. |
| **P2-5** AST RNG + 6.5 GiB + native teardown | **CLOSED** | `UNSEEDED_TORCH_FUNCS` `:140` + 0-arg `default_rng()` scan; R5_6 detects `default_rng()`+`torch.randn(4)` `:6271-6290`. `PEAK_VRAM_CAP_GIB=6.5` (R5_7b `:6313-6321`). Native teardown honest: `cudaDeviceReset`, `nvml_post_used_bytes`, `cuda_mem_post_destroy_used_bytes` + parent gate (no hardcoded fake metrics). |

---

## 2. Part (b) Technical & Regression Audit Matrix

| Area | Verdict | Exact `relative_path:line` Evidence |
| :-- | :-- | :-- |
| **PREREG / Gates** | **PASS** | `KG_3_1` AND `arm3_verify.py:5304`, model/overall `:5308/:5312` vs `PREREG_Q129.md:82`; `KG_3_2` 3-clause AND `:5495`; `KG_3_3` zero-waiver `:5586-5589`, `>=2` models + Qwen + other `:5606`; `KG_3_4` teardown/NVML/hygiene `:5610-5624`; `N0` lock `STAGE1_VERDICT.json:3782-3784`. Gates `{T,F,F,T}`, `overall_pass=false`, `PARTIAL_CAUSAL_FALSIFIED_NO_GO_FOR_PAPER` — all re-derived from receipts. |
| **AUC & Steering CV/KL** | **PASS** | Clip `:2604-2605/:4112-4113`; 495 AUC ∈[0,1]; disjoint CV `:2789/:2801-2805/:4186-4189`; exact fold KL `:2858`; cap zero-fallback `:2928-2946` (30 infeasible handled); spec at best-α `:2938/:4308`; depth aggregation `kl_max=max`, `kl_mean=mean` verified. |
| **KG_3_2 & SiliQwen 2.0** | **PASS** | Orbit non-identity + copy damping `:5409/:5417`; SiliGemma copy contamination `:5430`; Qwen perm+randproj Holm `:5119/:5150-5160`; 3-way means/r/δ/sign-flip p re-derived (r=0.9245–0.9753); `.slqw` verify/BOS/SHA `:4810-4834`. |
| **Baselines / Stats / Telemetry** | **PASS** | `V_kV_k^⊤` `:1261`; untied J^TJ `:2194-2195`; LOO j_lens `:2532-2538`; Holm families (54/36/5/6/2/3) re-derived (max err 2.2e-5 rounding); perm `(1+k)/(B+1)` granularity; bootstrap CI seeded `:1644`; trapezoid `:1667`; J/tok & avgW arithmetic all 7; throttle masks stored. |
| **IO / Security / R5 / Parity** | **PASS** | `O_EXCL|O_NOFOLLOW` `:255/:285`, `0700` `:3046/:4590/:4893`, `try/finally` cleanup; strict JSON (no dup/NaN/-0.0/CRLF) + **canonical bytes** verified; report↔verdict cell-parity §2/§3/§4/§5/§6.1/6.2/6.3 + prose PASS; **20** R5 controls (AST count) all domain-valid, non-vacuous; `--check` re-derivation + render parity logic `:6160-6203`. |

---

## 3. Remaining / New Findings

**P0: None. P1: None.**

| ID | Sev | Exact `relative_path:line` | Cause / Impact | Minimal Fix |
| :-- | :-- | :-- | :-- | :-- |
| **R2-1** | P2 | `arm3_real_llm_tomography/arm3_verify.py:1896` | `mask_map={"full_attention":causal_full,"sliding_attention":causal_full}` — Gemma-4 sliding layers receive the **full** causal mask (contrast: Inkling correctly uses `create_sliding_window_causal_mask` `:3660`). If `transformers` Gemma-4 `self_attn` does not apply the sliding window internally, sliding-layer attention deviates from the official architecture. **Unverifiable within snapshot** (transformers source absent); non-gate-affecting (Gemma-4 fails the bar regardless). | Assert/document that Gemma-4 attention windows internally, else pass a sliding-window mask for `sliding_attention` layers. |
| **R2-2** | P2 | `arm3_real_llm_tomography/arm3_verify.py:2930` (whitebox), `:4291` (inkling); report §5 `STAGE1_REPORT.md:64` | `best_alpha` is chosen by maximizing **held-out test-fold** flip rate (then gain) under the KL cap. Directions are train-only (zero leakage), but the §5 "zero test-prompt leakage" claim strictly covers direction estimation, not α-selection. Shared identically across all 8 methods → paired comparisons unbiased; non-gate-affecting. | Disclose the α-selection rule (or select α on the train fold) so "zero leakage" is precisely scoped. |
| **R2-3** | P2 | `arm3_real_llm_tomography/arm3_verify.py:2938` vs `:2958`→`:2993` | Identically-named `specificity_under_kl_cap` uses **ratio-of-means** per-depth (`mean(gain)/(mean(KL)+eps)`) but **mean-of-per-prompt-ratios** at aggregate. Printed/verdict aggregate matches its stated per-prompt formula and is self-consistent (`agg==mean(per_prompt)` exactly); per-depth receipt values don't average to the aggregate (e.g. gemma4/ioi/caa 20.5188 vs 20.6745). Specificity is **not gated**; no printed number wrong. | Unify the two aggregations or rename the per-depth field to avoid ambiguity. |

*INFO (not a finding):* SiliQwen 2.0 NLL vs Instruct differs by up to ~0.83 nats (`copy` 9.1282→8.3008, `factual` 3.9459→4.3871) — expected for 4.50 bpw quantization; logit-diff parity is strong (r≥0.9245). §7 executes "parity" evaluation, does not claim NLL equality.

---

## 4. Concise Inspection Summary

**Files / line ranges read (all ≤450-line bounded slices, parallel batches):**
- `PREREG_Q129.md:1-108`; `PRIOR_ART_AND_GAP_AUDIT_Q129.md:1-120`; `PRIOR_ART_ADDENDUM_Q129_BOOST.md:1-18`; `verification/reports/AUDIT_S261_Q129_ARM3_R1.md:1-141`.
- `arm3_real_llm_tomography/STAGE1_REPORT.md:1-148`.
- `arm3_real_llm_tomography/arm3_verify.py`: full coverage `1-6496` in 450-line slices + targeted gap fills (`2677-2701, 2879-2962, 2961-3035, 3145-3152, 3597-3601, 4039-4051, 5831-5851, 6240-6301`).
- `arm3_real_llm_tomography/STAGE1_VERDICT.json:1-450, 451-900, 901-1105, 3505-3816` + targeted grep spans for `kg33` model summaries (`1505-1508, 2037-2040, 2605-2608, 3254-3257`, beats/match flags).
- `metrics_*.json` (7 receipts): targeted runtime/SHA/steering/ablation spans + narrow grep hits (no bulk per-prompt arrays).

**Numerical cross-checks performed (read-only `python3 -I -B`, stdlib only — numpy unavailable in system interpreter; no writes, no GPU):**
- SHA-256: PREREG, `arm3_verify.py`, all 7 receipts == verdict anchors; `.slqi/.slgb/.slqw` SHA+byte constants == receipts.
- Strict JSON (no dup keys/NaN/±0.0/CRLF) + **canonical-byte** equality of verdict; hygiene `scanned_files=10`==actual.
- **495** AUC values ∈[0,1]; `comb=0.5(del+ins)`; verdict==receipt for comb/raw/overshoot/top20/del/ins.
- Steering: KL≤0.15 all methods; best-α selection, `kl_at_best`, `kl_max`, cap flags, depth aggregation; 27 whitebox depths + 3 inkling tasks; **30** infeasible depth-methods fail-closed to 0.
- KG_3_1: 54/36-test Holm re-derived (max err 2.2e-5 = input rounding), best-metric AND, model/overall aggregation → 3 models pass.
- Holm families (cross-task perm/rp, siligemma 6, inkling 3×3, copy 2) re-derived (≤1e-6 rounding); 24 perm p-values on 1/1001 grid; sign-uniformity⇒p-floor consistency.
- KG_3_3 gate math re-derived from stored bootstrap CIs (beats/match/clears) → `models_clearing_bar=[]`.
- Inkling orbit non-identity (pass-4) / pass-2·3 preservation; emergence gains, `d_rho34`, LoopCD Δ re-derived; SiliGemma K-shifts re-derived; Qwen 3-way means/acc/Pearson r/shift-r/δ re-derived.
- J/tok = Wh·3600/tokens and avgW = J/duration verified all 7; `loop_pass_tokens>=tokens_processed`.
- Report↔verdict **cell-level parity** §2/§3/§4/§5/§6.1/§6.2/§6.3 + prose numbers; R5 control count = **20** (AST).

**Conclusion:** The R1 remediation is fully and honestly implemented; the package reproduces its preregistered honest-negative outcome (`KG_3_2`/`KG_3_3` FAIL, `NO_GO_FOR_PAPER`, `N0`) with no fabrication, no gate bypass, and no regression. **VERDICT: PASS — P0: 0 | P1: 0 | P2: 3.**
