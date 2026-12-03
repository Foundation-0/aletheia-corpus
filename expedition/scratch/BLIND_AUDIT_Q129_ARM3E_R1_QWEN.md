Audit complete — all 7,151 code lines, the prereg/report/verdict, and targeted receipt spans verified. Compiling the structured report.

---

# Independent Adversarial Verification Audit — Round 1
**Target:** `Track S261 / EXP-Q129 / arm3e_simplex_polymer` snapshot (`./`, 14 files)
**Mode:** read-only (`glob`/`grep_search`/`read_file`, ≤450-line slices); no execution, no writes.

## 1. Verdict & Severity Counts

**Audit Verdict: `NEEDS-FIX`** — **P0: 0 | P1: 3 | P2: 9**

**The scientific headline STANDS.** `STAGE1_VERDICT.json` `status="PARTIAL_HONEST_MIXED_OR_OBSTRUCTION"`, `overall_pass=false`, `novelty_classification="N0"` is correctly re-derived: `KG_3E_4=True` (engineering) and `clause_1_nv=True` (3/3 families non-vacuous), while `KG_3E_1/2/3=False` on verified empirical obstructions (`1b` d3_loc=1/3; `2a` real qwen tSVD +0.8575>0.15; `3a` Henrici ratio 0.568<3.0). No finding flips a kill gate or the overall classification. The defects below are prereg-fidelity / statistical-comparability flaws that misreport sub-claims and create latent waiver paths, not headline falsification.

## 2. Enumerated Findings

### [P0] Critical — NONE
No integrity break, Test→fit leakage, invalidated gate, or verdict falsification found. Bridge fitting is strictly Train-mean/cov, Val-only `(λ_X,λ_Y)`/`α` selection, Test-only evaluation (`arm3e_verify.py:2841-2960`); helper bases are Train-only (`:4167`, `:5423`); disjointness fail-closed (`:2120-2143`); strict JSON, `O_NOFOLLOW`, staging, NVML, anchors, hygiene all sound.

### [P1] Significant

**P1-1 — E4b live helper-ablation gate uses non-commensurate metrics across architectures; inkling `8018.2745` is an unnormalized r-probe-MSE extrapolation artifact.**
- **Evidence:** Dense models measure the k8-vs-rand8 effect as a **P(\n) probability drop**: `drop_hk8 = clean_p − ablate_helper_k8_p` (`arm3e_verify.py:4316-4318`), giving `mean_diff=−0.063574` (qwen, `metrics_qwen_base.json:747-751`) and `0.008426` (gemma). Inkling instead measures **r-probe squared-count-error increase**: `per_tok_err[cname]=sq_e=(pred_r−te_r_y)²` (`:5463-5464`), `hk8_drops=mean(helper_sq_e−clean_sq_e)` (`:5479-5482`). Receipt: clean `r_probe_r2=0.499271`, `ablate_helper_k8 r_probe_r2=−16.257543`, `ablate_rand8=0.400018` (`metrics_inkling.json:296-315`). With `var(te_r_y)≈481`, `(17.2575−0.5007)−(0.5999−0.5007) ≈ 16.6576×481 ≈ 8018.27` ✓ arithmetic, but units are count², not probability.
- **Internal contradiction:** inkling's own `final_layer_v_r` *increases* under helper ablation (clean 0.216374 → helper_k8 0.28445, `metrics_inkling.json:296-315`), i.e. by the variance-fraction metric used for `rank1_vr_retention` the helper ablation does **not** degrade r-encoding — opposite to the r-probe-MSE verdict. The R²=−16.26 is a Train-fitted ridge probe extrapolating off-manifold after subspace removal, not a clean degradation measure.
- **Layer inconsistency:** dense ablates at `l_cross` (`:4275`, basis `:4167`); inkling ablates at the **final pass** `fin_step=INKLING_LAYER_MAP[-1]=47` (`:5160`, basis `:5423`), not its `l_cross=41`.
- **Impact:** `live_helper_pass_cnt` aggregates heterogeneous tests under one Holm correction (`:6353-6362`); inkling `passed=true` is metric-dependent/spurious. Gate `3b` still False (`cnt=1<2` **and** `g4_pobl_ok=False`), so headline unchanged — but the reported positive inkling helper result is invalid.
- **Fix:** use one commensurate, normalized metric for all three families (e.g. drop in `final_layer_v_r` or passage-level normalized r-probe R² loss), ablate at each family's `l_cross`, and re-fit/validate the probe to avoid off-manifold extrapolation; re-report `live_helper_pass_cnt`.

**P1-2 — `KG_3E_2` clause 2b: SiliGemma distortion fallback missing when native active harmonics = 0; vacuous `0/p=1` placeholder reported.**
- **Evidence:** `gemma_has_active_hex=False` (n=0) → `sg_per_vs_prose_ok = False` hardcoded (`arm3e_verify.py:6347`), while the sibling `had163_reduces_warp` **does** implement the c→r fallback (`wh_s["cr_peak_rel_drop"] < wg_s["cr_peak_rel_drop"]`, `:6348`). `_compare_quant_vs_bf16_e2b` returns `{"mean_diff":0.0,"ci_lo":0.0,"ci_hi":0.0,"p_value":1.0}` when `<3` active layers (`:3815-3822`), and `mean_active_power_warp=0.0`/`overlap=0.0` placeholders (`metrics_siligemma2.json`, verdict `e2_summary.siligemma2_warp`).
- **Prereg conflict:** §4 `KG_3E_2` mandates "falling back strictly to `c->r` survival if no hex harmonic passes native SNR — zero vacuous claims!" and "distorts active periodic planes **(or r-subspace)** … MORE than Prose PC1–3". The r-subspace/c→r distortion comparison is never evaluated; the clause is auto-failed and a vacuous `0.0/p=1.0` is published.
- **Impact:** conservative (2b stays False; headline unchanged) but misrepresents the clause and violates the "zero vacuous claims" requirement; inconsistent with the had163 fallback in the same clause. The "3.08×" advantage is real but is the c→r peak-drop ratio `0.189417/0.061503=3.08` (`metrics_gemma4_had163.json:1562` vs `siligemma2`), not a harmonic-warp reduction.
- **Fix:** when n=0, compute the preregistered r-subspace distortion delta (e.g. `(1−cr_r_quant)` vs prose PC1–3 distortion) with a paired test, or explicitly mark the clause `NOT_EVALUABLE_FALLBACK` rather than `mean_diff=0/p=1`; suppress vacuous `warp=0/overlap=0` from the report.

**P1-3 — `KG_3E_1` clause 1a contains an un-preregistered `OR self_2x2_ok` escape hatch for the cross-family conflict-drop requirement.**
- **Evidence:** `clause_1a = … and (conflict_drop_pass_cnt >= 2 or self_2x2_ok) …` (`arm3e_verify.py:6258`); `self_2x2_ok` is the recipient's **own-model** 2×2 drop (`:6249-6252`), not cross-family transfer.
- **Prereg conflict:** §4 `KG_3E_1` 1a requires the ≥50% conflict cut "on live GPU **cross-family** sheet transfer"; the self-model 2×2 is never authorized as a substitute.
- **Impact:** latent waiver — in a re-run where cross-family drop fails on ≥3 pairs but self-drop passes, 1a could pass without the preregistered evidence. **Not exercised here** (`conflict_drop_pass_cnt=2` satisfies the first branch; `self_2x2_ok=False` since qwen self drop is negative), and `KG_3E_1` is False via `1b` regardless.
- **Fix:** remove `or self_2x2_ok` (keep self-2×2 as a reported diagnostic only), or amend the prereg to explicitly authorize it.

### [P2] Minor / Hardening / Documentation

**P2-1 — Hex bin-count guard weaker than prereg claim; counts unrecorded.** `require(hex_cnts.min() >= 50)` (`arm3e_verify.py:4018`) vs prereg §3.2 "≥170 tokens per bin". No bin-count field in any receipt (grep `170/bin_count/hex_cnt` → none). Fix: enforce ≥170 and record `min_bin_count`.

**P2-2 — E2a SAE `L0` grids drift from prereg §3.3; dead-zone conditions ungated.** Synthetic `k_topk=3/24` (`:3268-3269`) vs prereg `{6,10,16,48}`; real `k_topk=4/24` (`:3402-3403`) vs "~10 vs ~48". `e2a_synth_ok` (`:6311-6317`) checks `bdec_collapse<0.5` but **not** `dead_mean_max_p<0.05` nor `L0≤10` (both empirically satisfied: 0.0 / 3). Fix: align grids or document; gate the dead-zone definition.

**P2-3 — Headline `c->r` non-vacuity and `l_cross` computed on pooled Val+Test.** `if sp in ("val","test"): cr_acc.add_layer_tokens(...)` (`:3967`, `:5345`); `l_cross` from this pool selects the dense helper/ablation layer and transfer band. Prereg §3.1 reserves Val for hyperparameter selection and Test as "untouched during fitting/selection". Bridges/helper bases remain correctly separated, so no fit leakage, but the evaluation metric mixes selection data. Fix: compute headline `c->r`/`l_cross` on Test only (or document the pooling).

**P2-4 — Clause 1a live-transfer counts and partial-mask logic underspecified.** `transfer_shift_pass_cnt>=2`, `conflict_drop_pass_cnt>=2`, `partial_mask_bypass_cnt>=2` (`:6257-6259`) and `part_ok = (rd_last>rd_all) OR (rd_older>rd_all)` (`:6225`) — prereg gives no fraction and "rd_last/rd_older retain strictly more" reads as AND. Floor effect: when `rd_all=0` (inkling_to_qwen_base, qwen_base_to_gemma4) strict `>` is impossible → auto-fail. Fix: preregister the counts/AND-OR and handle the zero-conflict floor.

**P2-5 — FP conflict-drop is cross-prompt and floor-amplified; report rounding hides baselines.** `fp_drop=(m_lt_none_c60 − m_fp_none_c60)/max(m_lt_none_c60,1e-8)` (`:5801`) compares LT+none on `text_c60` against FP+none on `donor_w80_text` (different upstream context), and the `1e-8` floor produces extreme negatives (e.g. `−5120413.84`, `metrics_transfer_into_gemma4.json:1064`). Report shows `0.0000 -> 0.0000 (43.3%)` (4-dp rounding of `1e-5/6e-6`). Arithmetically consistent and FP correctly fails the clause; display is misleading. Fix: evaluate FP on the matched c60 prompt, report scientific notation / raw baselines.

**P2-6 — `3x -I` parity not implemented or evidenced in-artifact.** Only referenced in the docstring (`:21`); `main()` (`:7092-7151`) runs `--check`/`--test` once. No `-I -O -B` / `-I -B -W error` orchestration or receipt field. `KG_3E_4`'s "3× -I bit-identical parity" relies on external harness; deterministic `canonical_json_bytes` output supports it but it is unrecorded. Fix: capture the 3× parity result in a receipt/verdict field.

**P2-7 — Inkling Jacobian `helper_gain` uses random probes, not the fitted helper basis.** `helper_dirs=ink_probes_q[:4], rand_dirs=ink_probes_q[4:8]` (`:5298`) — both random; dense uses fitted `uhelp_cross[:4]` (`:4172` area). Diagnostic-only (not gated), but mislabeled. Fix: use `uhelp_fin` for inkling helper_gain.

**P2-8 — Stale comments / unenforced pool claims.** Donor-export comment "on Train+Val" (`:4328`) but code iterates Test `transfer_prompts`; `hex_varwidth` comment lists widths 56/20 absent from `c_targets` (`:2050` area). Pool "single-token, unique-4-char-stem" (prereg §3.1) is only enforced via cross-split overlap (`:2120-2143`), not per-word single-token or within-pool stem uniqueness. Fix: correct comments; add explicit pool assertions.

**P2-9 — `b_dec_collapse_ratio` naming ambiguous in report.** Ratio 0.0 = *full* collapse onto `b_dec` (`:3225` area), rendered as "`b_dec_collapse=0.0000`" (report §3) without explanation; readable as "no collapse". Fix: rename to `bdec_residual_distance_ratio` or annotate.

## 3. Verification Matrix

| Axis / Subsystem | file:lines | Status | Evidence |
|---|---|---|---|
| Prereg thresholds → constants | `arm3e_verify.py:264-291` | PASS | KG1/2/3 constants match §4 (0.75/0.50/0.55/2; 3.0/0.10/0.90/100/0.15/3.0/2.0/0.15/0.90/0.95/0.10/0.10; 3.0/−0.45/0.85/0.50) |
| `KG_3E_1` 1_nv (≥2/3) | `:6150-6184` | PASS | 3/3 clear perm99/cp99 + early→late rise; verdict `clause_1_nv=true` |
| `KG_3E_1` 1a bridges | `:6186-6206` | PASS | beats_nulls 6/6, gq 2/2≥0.75, ink 2/4≥0.75; mean closure 0.767646 (Σ4.605876/6 ✓), unit 0.764471 ✓ |
| `KG_3E_1` 1a live transfer | `:6208-6259` | **FAIL(P1-3,P2-4/5)** | shift 4/4 p=0.002 ✓, drop 2/4, partial 2/4; `or self_2x2_ok` un-preregistered; FP cross-prompt |
| `KG_3E_1` 1b localization | `:6261-6300` | PASS | corr OR peak, ≥2/3; d3_loc=1/3 (qwen comm peak dist 1) → `1b=false` ✓; `slope=np.gradient` (Δ_L interpretation) |
| `KG_3E_2` 2a synth | `:6311-6317`, `metrics_fit:4940-4948` | PASS(P2-2) | 3.8022≥3, F1 0.941176≥0.9, err 0≤0.1, 402.72≥100, bdec 0<0.5; max_p/L0 ungated |
| `KG_3E_2` 2a real | `:6318-6322`, `metrics_fit:4923/4933` | PASS | qwen +0.857502>0.15 → real=False ✓; gemma −0.291796 |
| `KG_3E_2` 2b SiliQwen | `:6329-6339`, `metrics_siliqwen2:1254-1282` | PASS | n=12, warp 0.093131≤0.15, overlap 0.931166≥0.90, cr_r 0.996773 |
| `KG_3E_2` 2b SiliGemma/Had163 | `:6341-6350` | **FAIL(P1-2)** | n=0 → `sg_per_vs_prose_ok=False` hardcoded, vacuous 0/p=1; had163 c→r fallback ✓ (3.08× drop ratio) |
| `KG_3E_3` 3a Henrici cliff | `:6356-6382`, `metrics_gemma4:906-1178` | PASS | early 0.22095/late 0.38902 (lexicographic-key corrected ✓), ratio 0.568<3, p 0.9945, rho −0.0143 → False ✓ |
| `KG_3E_3` 3b M* exact | `:3083-3163`, `metrics_fit:4954-4960` | PASS | D_skew 0, R²_zero_direct 0.999784≥0.85, no-helper 0.180298 collapse ✓ |
| `KG_3E_3` 3b live helpers | `:4316-4318` vs `:5463-5482` | **FAIL(P1-1)** | inkling r-MSE 8018.27 (R²−16.26) vs dense P(\n) −0.0636/0.0084; layer 47 vs l_cross; cnt 1<2 |
| `KG_3E_3` 3b P_obl | `:6384-6390` | PASS | early 3.1965<late 3.3852, diff<0 → `g4_pobl_ok=False` ✓ |
| `KG_3E_4` engineering | `:6393-6414`, `metrics_gemma4:2294-2311` | PASS | guarded, VRAM 4.4729≤6.5, RSS 2.32<2.5, alloc 0, post-exit 2.0<50, NVML poll_ok 2214/fail 0, hz 19.776 |
| Overall classification | `:6416-6423` | PASS | kg4 ∧ 1_nv → PARTIAL, overall_pass=false, N0 ✓ |
| Parseval rFFT | `:2965-3000`, receipts `parseval_sum` | PASS | weights 2/1, bg {1..31}\{8,16,24}, sum=64.0 (siliqwen2/siligemma2/had163 all 64) ✓ |
| Active harmonic gate | `:2989` | PASS | `snr≥3.0 ∧ pw≥2.0` ✓ |
| `c->r` accumulator parity | `:2593-2705` vs `:2456-2590` | PASS | identical nulls/projection; selftest `_strict_json_eq` parity (`:6740` area) |
| GL(d) closure formula | `:5610-5615` | PASS | `(nmse_sr−nmse_white)/(nmse_sr−mean_lin)`, denom>1e-8 guard; inst pairs 0.0 ✓ |
| Split disjointness | `:2073-2143` | PASS(P2-3/8) | 160/60/80, word+stem+passage fail-closed; Val+Test pooled for c->r |
| Train/Val/Test bridge separation | `:2841-2960` | PASS | Train μ/Σ, Val grid select, Test eval; nulls matched |
| Strict JSON | `:494-560` | PASS | overflow/underflow, NaN/Inf reject, dup keys, CRLF, `type is`, −0.0 sign ✓ |
| `O_NOFOLLOW` I/O + staging | `:353-470`, `:594-650` | PASS | ancestor walk, pre/post fstat, O_EXCL 0600, 0700 mkdtemp, rmtree pre-assembly |
| Binary header CRC32 / pread | `:1330-1480` | PASS | slqw 128B/slgb 64B CRC, bounds checks, zero-mmap |
| WhiteboxAdapter masks/KV/window/softcap | `:1750-1880` | PASS(WARN) | causal+slide(512), read-anchor bias, KVSharingDict clone, tanh softcap 30; gemma4 embed_scale relies on HF module (unverifiable here) |
| NVML 0x1FF decode / fail-closed | `:868-887`, `:1090-1166` | PASS | unknown-bit flag (real mask 0x405), poll/mem/thr fail==0 enforced |
| R5 adversarial controls | `:6890-7088` | PASS | exactly 27 domain-valid probes, real error codes, no self-throws/early-masks/tautologies |
| `--check` parity engine | `:6820-6862` | PASS | `_strict_json_eq(rederived,disk)`, payload_sha, report parity, kg4 required |
| 3× -I parity | `:21`, `:7092-7151` | **WARN(P2-6)** | docstring only; external orchestration, unrecorded |
| Report numeric parity | `STAGE1_REPORT.md` vs verdict | PASS(P2-5/9) | all headlines match; rounding/negative-% display artifacts |
| Anchors / hygiene | `:776-793`, verdict `hygiene` | PASS | 11 anchors + prereg SHA, 14 files, 0 forbidden/symlink/CRLF/leak/AST |

**Bottom line:** the honest `PARTIAL_HONEST_MIXED_OR_OBSTRUCTION` / `N0` / `overall_pass=false` verdict is correctly derived and robust to every defect found. Remediation should target P1-1 (commensurate helper-ablation metric + layer), P1-2 (2b n=0 fallback), and P1-3 (remove the `self_2x2_ok` waiver path) before the bundle is treated as fully prereg-faithful.
