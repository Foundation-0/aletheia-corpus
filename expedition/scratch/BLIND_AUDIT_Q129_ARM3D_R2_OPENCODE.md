I'll begin the Round-2 verification audit. Let me start by reading the checklist, preregistration, and report files in parallel.

I have the top-level documents. Now let me read the verification script in parallel slices, starting with the first sections.

Continuing with the next slices of the verification script.

Continuing with the next slices covering bridge fitting and nulls.

Now reading the final sections: selftests, R5 controls, and main.

The script is fully reviewed. Now let me examine the 8 stage receipts, starting with the three extract receipts.

Extract receipts for qwen and inkling check out. Now the gemma4 extract receipt and the Inkling graft receipts.

Structure looks right so far. Let me verify structural completeness of the large receipts with targeted searches rather than full reads.

All 4 graft receipts verified structurally. Now let me verify the fit_bridges receipt and cross-check the verdict JSON against the raw receipts.

Fit receipt is complete. Now the critical cross-check: recompute the verdict's key numbers directly from raw receipts and verify the payload SHA.

Verdict reproduces exactly from raw receipts. Now spot-check the report tables against the verdict payload, and recompute a couple of the depth-series statistics independently.

All cross-checks pass. Let me independently recompute key statistics (Spearman rho, mean FP KL) in pure Python from raw receipts to validate the verdict's statistical pipeline.

Now final integrity checks: file inventory, CRLF absence, SHA anchors, canonical verdict bytes, and remaining report spot-checks.

One timing-metadata detail deserves scrutiny — the PREREG declares a lock timestamp. Let me check file mtimes against it and finish remaining spot-checks.

Report/verdict/receipts all agree. Let me independently recompute two seeded statistical tests (HAC + block-bootstrap for the `layer_perm_white_null` failure, and the paired prompt bootstrap for KL lift) to validate the pipeline's seeded determinism.

Seeded statistics reproduce bit-exactly. Final targeted pattern checks on the script (stale token counts, bare asserts, unseeded RNG) and the remaining Inkling graft fields.

All checks are complete. Here is the Round-2 verification audit report.

---

# Round-2 Blinded Verification Audit — `arm3d_whitened_platos_key/` (Track S261 / EXP-Q129 / Arm 3-D)

## Verdict: **PASS** — `P0: 0 | P1: 0 | P2: 2`

All 10 R1 findings are closed, all 8 stage receipts are internally consistent, and `STAGE1_VERDICT.json` / `STAGE1_REPORT.md` honestly reproduce from the raw receipts. The 2 fresh P2 findings are provenance/hardening gaps, not defects in the recorded (negative) scientific results.

---

## 1. R1 Checklist Closure Table

| Item | Status | Evidence (`arm3d_verify.py` unless noted) |
|---|---|---|
| **P1-1** Global disjointness incl. `general_prose` | **CLOSED** | `build_arm3d_corpus` enforces `train=420/val=80/test=96` prompts + `64` swaps (`:2162-2163`) and calls the disjointness gate at `:2159`. `verify_corpus_strict_disjointness` (`:2188-2255`) fails closed on normalized text (`:2220`), raw entities (`:2222`), targets/foils (`:2224`), entity↔target cross-leak (`:2226`), IOI places/objects (`:2228-2230`), prose **content words** (`:2241`, `CORPUS_PROSE_CONTENT_LEAK`) and **stems** (`:2243`), tracked-in-prose (`:2248-2250`) and cross-split tracked (`:2254-2255`). Receipts: `split_tok_counts {train:5145, val:965, test:1115}` in all 8 receipts (e.g. `metrics_extract_qwen_base.json:172-176`); `strict_*_disjoint_verified: true` (`metrics_extract_qwen_base.json:57-64`). R5_09a/b/c (`:6245-6283`) are non-vacuous, each synthesizing a genuine leak and failing with distinct codes `CORPUS_TARGET_LEAK` / `CORPUS_PROSE_TRACKED_LEAK` / `CORPUS_PROSE_CONTENT_LEAK`. |
| **P1-2** Inkling `G_U` row coverage | **CLOSED** | `select_inkling_unembed_row_plan` (`:3485-3526`), `compute_unembed_gram_from_row_unpacker` (`:3529-3592`, zero-dup + row-count requires at `:3578-3580`), `verify_inkling_unembed_row_coverage` (`:3460-3482`). Receipt `metrics_extract_inkling.json:155-162`: `active_corpus_tokens=876`, `strided_rows=16384`, `extra_corpus_rows=849`, `rows_total=17233`, `all_active_corpus_covered=true` — 876 ∪ 16,384 = 17,233 unique (849 extras ⇒ 27 active tokens already inside strided intervals; zero double-count). R5_21a/b/c (`:6395-6431`) fire with `INKLING_UNEMBED_CORPUS_OMITTED` ×2 and exact-parity `R5_UNEMBED_PARITY_FAIL` (max_diff < 1e-12). |
| **P2-1** Depth parity, col-vs-row convention, Arm 3C anchor | **CLOSED** | `PREREG_Q129_ARM3D.md:55` specifies `{0,2,…,22,25,27,…,47}` (parity shift at i=12); `PREREG:68` (§3.1) documents column `y=Wx` ↔ row-major `X W^T`; `PREREG:29` lists post-R1-fix Arm 3C SHA `fcdb10a2a6eefdfac5e190556313fe98d6449fb058be91d14bf20a1757d55119`, identical to `ARM3C_VERDICT_SHA256` (`:109`). Receipt layer map `metrics_extract_inkling.json:73-98` matches the parity-shift schedule exactly. |
| **P2-2** Pre/post `fstat` + dir `fsync` | **CLOSED** | `read_regular_bytes_nofollow` (`:345-378`): pre/post `S_ISREG` (`:358`,`:367`), `st_ino/st_dev/st_size==len(data)/st_mtime_ns` equality (`:368-375`). `atomic_write_bytes_nofollow` (`:381-413`): `os.replace` (`:410`) then `os.fsync(dir_fd)` (`:411`). |
| **P2-3** NVML throttle decode + mem accounting | **CLOSED** | `decode_nvml_throttle_mask` (`:842-851`): documented bits `0x001-0x100`, known mask `0x1FF` (`:839`), unknown bits flagged (`:846-850`). `NvmlEnergyMonitor` tracks `mem_ok/mem_fail` (`:874-875`, `:981-985`); `validate_nvml_receipt` requires `mem_fail==0` (`:1109-1111`) and re-verifies the bit decode (`:1118-1121`). All 7 GPU receipts show `mask=0x404`, `reasons=["sw_power_cap"]`, `unknown_bits_hex="0x400"`, `has_unknown_bits=true`, `mem_fail=0` (e.g. `metrics_extract_qwen_base.json:137-150`). R5_16a/b/c at `:6320-6331`. |
| **P2-4** `GRAFT_METHODS_INKLING` completeness | **CLOSED** | `GRAFT_METHODS_INKLING = GRAFT_METHODS_FULL` (`:200`, 6 methods `:192-199`). Both Inkling graft receipts carry all 6/6 methods × 24 depths (`metrics_graft_into_inkling_from_qwen.json:9-16`; gemma4 receipt verified programmatically — 0 missing). R5_22 rejects incomplete methods (`:6433-6436`, `INCOMPLETE_GRAFT_METHODS`). |
| **P2-5** `cca_reg_*` naming | **CLOSED** | Computed `:3121-3123`, emitted as `cca_reg_mean/cca_reg_top16_mean/cca_reg_eff_rank` (`:3266-3268`); same names in `PREREG:86`, in every one of the 6×24 `spectral_alignment` rows of `metrics_fit_bridges_cpu.json`, and in the verdict `spectral_summary` (`:5137-5138`). |
| **P2-6** Dynamic `KG_3D_4` + `unlisted_files` gate | **CLOSED** | `assemble_verdict_from_receipts` derives `kg4_pass` dynamically from `stage_telemetry` (`:5411-5454`: `all_7_guarded/all_8_rss_ok/all_7_alloc_zero/all_7_post_exit_ok/all_7_nvml_ok` + hygiene, unlisted count at `:5448`) — no hardcoded booleans. Hygiene `passed` includes `len(unlisted_files)==0` (`:722`). R5_19b (`:6372-6378`). Verdict: `hygiene.passed=true`, `scanned_files=12`, `unlisted=[]` — matches the actual 12-file directory. |
| **P2-7** Explicit Clause 1a breakdown | **CLOSED** | `render_stage1_report` emits the per-null breakdown (`:5606-5625`); `STAGE1_REPORT.md:64` names `layer_perm_white_null` on 4/6 pairs with `Holm p = 0.0346..0.0728` — recomputed from the verdict's per-pair `vs_nulls` (failing pairs `gemma4_to_qwen, inkling_to_qwen, qwen_to_gemma4, qwen_to_inkling`; Holm p `0.0346..0.0728`) — exact match. |
| **P2-8** Token count comment | **CLOSED** | Section-5 banner `:1786`: "…(596 Prompts, 7,225 Aligned Tokens)"; grep finds no stale `7,251`/`7251` anywhere; receipts sum `5145+965+1115=7225`. |

---

## 2. Fresh R2 Adversarial Findings

**`P2-A` — Preregistration lock timestamp is not corroborable from the snapshot (timing provenance gap).**
`PREREG_Q129_ARM3D.md:4` declares `Preregistration Lock Timestamp (UTC): 2026-12-02T19:16:00Z` and `PREREG:102` asserts thresholds were "locked prior to live GPU execution". The preserved file mtimes tell a coherent single-run story on a UTC-6 machine: PREREG `18:36:01-0600` (= `00:36:01Z`), verifier script `18:43:54-0600`, the three extraction receipts `18:45:28`–`18:47:39-0600`, fit receipt `19:16:57-0600`, grafts `19:18:53`–`19:39:41-0600`, verdict+report `19:39:48-0600` (elapsed times chain perfectly: e.g. `98.386s` inkling extract ends exactly at its receipt mtime; fit `1757.741s` ends at `19:16:57`). No receipt or verdict embeds a wall-clock timestamp (only `elapsed_s`), so the snapshot alone cannot prove lock-before-run: read literally (UTC), **every artifact including the PREREG file itself postdates the declared lock by ≥5h20m** (consistent only if the identical content — SHA `30641d12…` — was locked earlier in an external ledger and redeployed to the arm dir at 18:36 local); read as a mislabeled local stamp, the 3 GPU extraction stages and the CPU fit stage **executed before the 19:16 lock**. Mitigations: content is hash-pinned everywhere (`:100`, all 8 receipts, verdict anchors), and the outcomes are honest negatives (2 FAIL gates), which is not the signature of post-hoc threshold tuning. *Recommendation: embed UTC wall-clock timestamps into every stage receipt and record the lock in a hash-chained ledger.*

**`P2-B` — Verifier depth-count validation is asymmetric (defense-in-depth gap).**
`assemble_verdict_from_receipts` requires `len(rows) == 24` for bridge rows (`:5068`) but performs **no equivalent length check** for graft `per_depth_graft` (consumed at `:5184-5189`) or `pair_alignments` rows (consumed at `:5220`, `:5300-5311`); a forged receipt with a truncated depth series would be averaged silently (the stored-verdict byte comparison in `run_check:6459-6462` would catch a partial tamper, but a fully re-forged receipt+verdict set would pass). Relatedly, model snapshots are resolved by directory listing with `cands[-1]` (`:1186-1190`) and no model-weight SHA is recorded in receipts. The delivered artifacts are unaffected — all graft/alignment series verified at exactly 24 depths — this is purely hardening.

*Checked and benign (non-findings):* `whitened_procrustes_unit` selects its own Val-tuned `(λx,λy)` (`:2992-2996`) — PREREG §3.1 item 4 does not lock λ for the unit ablation, and the separate selection is the *more favorable* one for the ablation, reported verbatim; Inkling `tokens_processed = tokens_layer_steps // 48` (`:4841`) is energy-J/tok telemetry only, covered by the `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer; the sole `np.random.randn` grep hit (`:6353`) is inside the deliberate R5_19a negative-control fixture string.

---

## 3. Independent Recomputation Results (all exact)

- **Verbit-exact statistical reproduction:** replicating `depth_series_hac_and_block_boot` for `qwen_to_gemma4` vs `layer_perm_white_null` (seed `62000+1·97+3·13`) gives `hac_p=0.058560`, `block_ci=[0.066183, 0.881939]`, `block_perm_p=0.006497` — identical to the verdict; replicating `paired_prompt_bootstrap` for `gemma4_to_qwen` sR-vs-W_white KL (seed `64000`) gives `mean=2.317787, ci_lo=2.073320, p=0.0005` → Holm `0.003` ×6 — identical. Holm-Bonferroni (`:2339-2350`) re-derived by hand: matches.
- **Spearman ρ recomputed from raw receipts** (pure rank math, no scipy): `mknn_raw` vs `sR negKL` on `gemma4_to_qwen` = `-0.521418` ✓; vs `sR top1` = `-0.342932` ✓; `cka_readout_pullback` vs `W_white negKL` = `0.657391` ✓ — all match the verdict to 6 decimals.
- **Aggregates:** mean test R²/closures per pair (e.g. `gemma4_to_qwen`: W_white `0.926676`, closure `0.9939`), mean FP KL (`8.975091`/`6.657304`, KL red `25.8247%`), Inkling swap means (`0.045573`/`0.039062`), spectrum summary (`qwen mean κ64 = 950828.8`, top-1 share `92.02%`) — all match verdict/report to the last printed digit.
- **Math audit of the estimators** (`:2802-2823` whitened scalar trace formula, `:3061` sR scalar, `:2944-2947` von Neumann ceiling incl. correct `r_min` truncation for unequal dims, `:3115-3123` aligned spectral cosine & `cca_reg_*`, ridge/PCA/sub nulls, Haar nulls, `G_U` centering over `V_sub`, Train-only pullback `:4237-4243`, Train-only Fisher `:1731-1782`, circular block-bootstrap/block-permutation/Newey-West/Holm): all algebraically correct, fit strictly on Train, tuned strictly on Val, evaluated strictly on Test — zero selection or target leakage found.
- **Security/robustness:** strict JSON (dup-key/NaN/Inf/-0.0/underflow/oversize rejection `:424-471`, R5_01-07), `_strict_json_eq` bool/int & signed-zero discrimination, `O_DIRECTORY|O_NOFOLLOW` ancestor walk + `O_EXCL|O_NOFOLLOW` 0700 staging, AST scanner (bare assert/unseeded RNG/dup defs), no `eval/exec/os.system/pickle/shell=True`; CRLF/ELF/symlink scan of all 12 files clean; `arm3d_verify.py` sha256 `c05a17984d85ff470310…` matches the verdict/report anchor; PREREG sha `30641d12…` matches all receipts; `STAGE1_VERDICT.json` is byte-canonical with self-consistent `payload_sha256 = 4f814b682e5ae8d8c051bdba7b2b27bde508ee81c480e8c18523d2d181cdd4ff`; all 7 GPU stages show `guard_invoked=true`, `post_teardown_allocated_bytes=0`, post-exit `2.0 MiB < 50`, `telemetry_complete=true`.

---

## 4. Overall Scientific & Integrity Assessment

`STAGE1_VERDICT.json` and `STAGE1_REPORT.md` **honestly reflect the raw receipts and the preregistered kill-gate rules**, with zero waivers or spin:

- **`KG_3D_1 = FAIL`** — honestly reported: `1a=False` (strict separation from `layer_perm_white_null` fails on 4/6 pairs; Holm p `0.0346..0.0728 ≥ 0.01`; two pairs also have block-CI straddling 0) and `1b=False` (GQ closure 2/2 passes, but Inkling closure `2/4 < required 3/4` — `inkling_to_gemma4` at `79.88%` just misses the 80% bar — despite mean closure `90.2% ≥ 80%`). The theorem's *positive* mean closures are reported verbatim alongside the gate failure.
- **`KG_3D_2 = PASS`** — `2a=True` (6/6 pairs beat `random_orth_null`, KL reduction ≥ 15% on 2/2 GQ and 4/4 Inkling directions, all Holm p = 0.003), `2b=True` (standard `mknn_raw` fails as a positive predictor on 6/6 pairs, 2/2 in GQ).
- **`KG_3D_3 = FAIL`** — honestly reported: 0 passing `(target, metric)` combinations; best candidate `cka_readout_pullback` reaches GQ significance on only 1/2 directions and mean ρ `+0.381 < +0.45`.
- **`KG_3D_4 = PASS`** — all engineering/telemetry/anchor/hygiene invariants hold (12 files, staging cleaned, all RSS < 2.5 GiB, VRAM ≤ 4.52 GiB < 6.5).
- **Classification per PREREG §5** (`:5456-5465`): since baseline-validity clause `1a` FAILS, `overall_pass=false` with `scientific_outcome="FAIL_INTEGRITY_OR_NULL_COLLAPSE"` — exactly the preregistered rule (not the softer `PARTIAL_HONEST_MIXED_OR_NULL` that `2a` alone would have permitted). Novelty stays `N0`, `smollm2_skipped=true`.

The two fresh P2 findings affect *provenance verifiability* (lock timestamp) and *verifier hardening* (depth-row validation), not the correctness or honesty of the recorded results. No Train/Val/Test contamination, no target leakage, no statistical, typing, TOCTOU, AST, or preregistration-threshold defects were found.
