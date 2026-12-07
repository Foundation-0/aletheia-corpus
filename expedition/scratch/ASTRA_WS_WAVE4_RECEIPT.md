# Wave-4 Devin `fusion` Exact-Operator Sprint Receipt (`astra-ws-wave4`, `#6973`)

- **Date (UTC):** `2026-12-06T05:38Z` (initial Wave-4 `2026-12-06T05:11Z` + `P1-1`/`P1-2` closure `#7011`)
- **Worker:** `astra-ws-wave4` (driven via Devin `fusion` = `fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium` x7 + `swe-2-1-xhigh` x2 + free `swe-2-flash-medium` RO anti-vacuity checks x2 + independent host verification) + `w7-w8-p1-closer` (`#7011`)
- **Spend & Compliance:** **`$0.00`** GPU/API spend; **CPU-only offline** (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`); **`H4` 100% compliant** (`0` Claude/Anthropic calls); `0` PyTorch; `0` NumPy; `0` weight downloads; **Apple ZERO-COPY clean-room wall** (`0` lines copied from `apple/dStreamer`); host `3x -I` peak Python RSS **`24.87 MiB`** (`W7` `24.87 MiB`, `W8` `20.89 MiB`; prior `W8_PY_RECEIPT.md` `30.31 MiB`; all `<< 350 MiB` cap); `PYCACHE=0`, `0` `.lake/` dirs, `0` bare `assert`s, `0` unseeded RNG warnings, `0` host-path literals, `0` CRLF, `0` symlinks.
- **Study Root:** `$HOME/Projects/expedition/studies/astra-ws-wave4/` (`22` verified files = `10` in `w7_mla_spec_obstruction/` + `10` in `w8_pr_collapse_wwhite/` + `STAGE1_VERDICT.json` + `STAGE1_REPORT.md`).

---

## 1. Mission Verdicts & Pure-`Init` Lean `4.36.0` Summary

| Track | Scope & Study Subdir | Verdict (`Law-4`) | Pure-`Init` Lean `4.36.0` (`0`w, `0` priv, `0` disallowed) | `leanchecker --fresh` | Python `3x -I` / R5 / Peak RSS |
|---|---|---|---|---|---:|
| **W7** (`EXP-DSTREAMER-CLEANROOM-MLA-ADAPTER`, `EV=20/1`) | Clean-Room Zero-Draft-KV MLA vs Recurrent SSM Speculative Obstruction (`w7_mla_spec_obstruction/`) | **`PARTIAL`** (`N0`; algebra promoted, `EKA-1` roofline & `tau` scoped) | `MLASpecObstructionCert.lean`: **`190/190`** (`175 []`, `5 [p]`, `10 [p,Q]`; `missing=0, extra=0`) | **`RC=(0, 0)`** (`81.5s`, `103.5s`) | `3/3` bit-exact (`74d3e4bacefa`), `22/22 x 3` UT, `6/6` R5, `24.87 MiB` |
| **W8** (`EXP-HISTOCONCEPTBENCH-PR-CONVERGENCE`) | Centroid `PR`-Collapse, `Margin@10 < 0`, `W_white` Recovery & Law-5 `S102` Krein Wall (`w8_pr_collapse_wwhite/`) | **`STAGE1_PROMOTED`** (`N0`; `SOP-22b` shrinkage-scoped for `N_cal < d`) | `PRCollapseWhiteningCert.lean`: **`264/264`** (`122 []`, `11 [p]`, `131 [p,Q]`; `missing=0, extra=0`) | **`RC=(0, 0)`** (`111.0s`, `85.6s`) | `3/3` bit-exact (`bfdc03f32a4e`), `14/14 x 3` UT, `6/6` R5, `20.89 MiB` |
| **TOTAL** | `studies/astra-ws-wave4/` | `1 PROMOTED + 1 PARTIAL` | **`454/454`** (`297 []`, `16 [p]`, `141 [p,Q]`, `0`w, `0` priv) | **`4/4 RC=0`** | `6/6` bit-exact, `108/108` UT, `12/12` R5, `24.87 MiB` |

---

## 2. Key Verified Numbers & Honest Boundaries (`Laws 2–5`, `SOP-22b`)

### W7 (`EXP-DSTREAMER-CLEANROOM-MLA-ADAPTER`, `PARTIAL`)
- **Lean `190/190` (`175 []`, `5 [p]`, `10 [p,Q]`, `swe-2-flash` RO PASS):** Custom `RatQ` ordered-field kernel (`124` theorems), universal Leviathan/Chen unbiasedness (`spec_unbiased` across `beta < 1`, `beta = 1`, `q x = 0`, `x = 0`), clamped `tok-0` inverse-CDF (`invCDFClamped_tok0_iff`, `invCDFClamped_no_spurious_tok0`, `invCDFClamped_bracket`) + unclamped spurious-`tok-0` witness (`unclamped_cdf_spurious_tok0_witness`), universal EOS trim validity (`eos_trim_preserves_valid`, `eos_trim_no_post_eos_tokens`) + naive length-mismatch witness (`naive_eos_length_mismatch_witness`), MLA `O(r)` prefix slice rollback (`mla_prefix_rollback_exact`, `mla_zero_recompute_prefix_latents`, `mla_rollback_attention_readout_exact` via `congrArg` transport, `split_attention_lse_merge_exact`, `mla_kv_compression_ratio` `6.4x`/`8x`), structural-equality zero-cache rollback impossibility (`ssm_rollback_impossible_of_collision`) witnessed by forget-zero (`A=0`), axis GDN (`diag(0,1)`), and tilted unit-key GDN (`k=(3/5,4/5)`, `I - k k^T`), plus `gamma`-step ring-buffer exact recovery (`ssm_ring_buffer_exact_rollback`) and hybrid conjunction (`hybrid_eka1_layer_stack_exact`).
- **Exact Python Oracle (`verify_w7_mla_spec.py`) & Honest Law-4 Roofline:** `6/6` fixed + `25/25` random exact `Fraction` cases with `0` drift; clamped inverse-CDF `0` spurious `tok-0` (`255` probes + `20,000` MC trials within `5` exact SE) vs `3` unclamped spurious hits; EOS trimmed `0/16` mismatches vs `7` naive mismatches (`3/3` strict mid-window EOS); MLA (`t=6, gamma=8`) `0` `Fraction` drift across all `k=0..8` for latents, attention readouts, and split-attention merges (`0` prefix recomputations); singular GDN (`dim=2,4`) & forget-zero exact collisions; FP64 decay inversion (`alpha=0.05, gamma=12, alpha^{-12}=4.096e15`) hits **`22.48%`** (`2.2479e-1`) relative rollback drift while the finite `(gamma + 1)`-slot circular checkpoint ring (`slot = step % (gamma + 1)` with `4`-step prefix wrap-around, resumed forward replay, and independent closed-form algebraic/impulse-response references) achieves `0` drift across all `k=0..gamma` and rejects evicted prefix steps (`168/125` GDN, `825878111096992287/819200000000000000` decay) and undersized `gamma`-slot rings (`128/125` GDN, `225886776593751323639/204800000000000000000` decay); `6/6` R5 controls PASS (`22/22 x 3` UT).
- **Honest `EKA-1` Boundary (`23` Mamba-2 + `6` MLA layers):** MLA draft KV is `0 B`, but exact `(gamma + 1)`-step SSM checkpoint ring (`(gamma + 1) * 23 * 524,288 B * B`, constant in `L`) only beats standalone `5,120 B/tok` draft KV at **`L > 2,355.2 * (gamma + 1)`** (`L > 11,776` at `gamma=4`, `L > 21,197` at `gamma=8`), and skipping Mamba-2 depths trips the `tau >= 2.2` kill gate if acceptance drops to `alpha <= 0.6` at `gamma=4` (net speedup `1.747x < 2.2`, raw `tau = 1.650 < 2.2` at `alpha=0.4`).

### W8 (`EXP-HISTOCONCEPTBENCH-PR-CONVERGENCE`, `STAGE1_PROMOTED`, `SOP-22b` Shrinkage-Scoped)
- **Lean `264/264` (`122 []`, `11 [p]`, `131 [p,Q]`, `swe-2-flash` RO PASS):** Universal `pr_ge_one`, `lagrange_identity`, `pr_le_dim`, `pr_eq_dim_iff_isotropic`, `pr_scale_invariant`, `pr_k_spike_exact`, and `pr_k_spike_upper_bound` (`<= k + 2*(d-k)/alpha + (d-k)^2/(k*alpha^2)`) plus certified sharpness counterexample `pr_kspike_counterexample_sharp` (`d=3, k=2, alpha=5`: `121/51 > 111/50`) and witnesses `witness_transverse_interp_pr` (`d=64, k=3, alpha=6000 -> 3.0204`) & `witness_histoconcept_pr_lt_6`; Lean-certified integer-norm 8D witness `(x8, cpos8, cneg8)` negative-margin obstruction & exact `W_white` recovery (**`+581,769/609,725 -> -327/3,536 -> +581,769/609,725`**, i.e., `709/725 - 20/841` to `13/16 - 200/221` at `PR = 165649/160007 -> 8`, `negative_margin_from_spike`, `wwhite_restores_pr_and_margin`); universal `cos_lt_of_cross_mul`, `wwhite_spectrum_eq_one`, `wwhite_pr_eq_dim`, `perm_preserves_pr`, `orth2_preserves_dot_and_normSq` (`dot2`, with `normSq` as `u=v` corollary); and universal Law-5 `S102` Krein obstruction (`krein2_isotropic_null_vector`, `kreinPQ_isotropic_null_vector`, `krein2_det_obstruction` `det = -(det W)^2 != 1`, `krein2_no_spd_whitening`, `kreinPQ_no_spd_whitening` for arbitrary `W` at `q > 0`, `krein2_congruence_preserves_null`).
- **Exact Python Oracle (`verify_w8_pr_wwhite.py`) & `SOP-22b` Shrinkage Boundary:** Exact `Fraction` witnesses confirm `transverse-interp` `326199721/108000061 ≈ 3.0204`, `HistoConceptBench` `(64,3,50) -> 44521/7561 ≈ 5.8882 < 6`, `(64,5,150) -> 654481/112559 ≈ 5.8146 < 6`, and honest threshold boundary `(64,5,40) -> 67081/8059 ≈ 8.3237 > 6`. Distinct from Lean's `(x8, cpos8, cneg8)` witness, the Python exact-Q oracle verifies 8D squared-cosine margin flips `54/85 -> -9699/1053026 -> 54/85` (`0` drift) and the integer-norm literal cosine witness `(1,4,24,4,4,0,0,0)` flipping **`+3/25 -> -1/2 -> +3/25`** (`0` drift). On the synthetic `d=64, K=32` (`8` seeds, `160` eval patches/seed) stress test: spiked cone `PR 2.7615..3.2549`, `Margin@10 -0.1940..-0.1564`, `AUROC 0.3579..0.3942`, co-activation `53.9..75.9%`; matched isotropic `PR 56.74..58.38`, `Margin@10 +0.1205..+0.1323`, `AUROC 0.9856..0.9928`; ZCA `W_white` (`N_cal=512`) `PR 52.57..53.77`, `Margin@10 +0.1121..+0.1243`, `AUROC 0.9813..0.9896`, co-activation `0.0%`. Under rank-deficient calibration (`N_cal = 24..128`), tiny-ridge (`1e-9`) blows up gain to `31,623` (`Margin@10 -0.1914..-0.1319`, `AUROC 0.4723..0.5446`), while trace shrinkage (`0.15`, gain `< 0.60`) restores `Margin@10 +0.0836..+0.1013` and `AUROC 0.9503..0.9813` (`SOP-22b`). All `6/6` R5 controls PASS (incl. random orthogonal rotation, scalar scaling, shuffled labels, indefinite Krein fail-closed `ValueError`, and tie-rank bank reversal `1 -> 3` vs average `2 -> 2`).

---

## 3. Devin Execution Tally (`H4` 0-Claude)

| Pass | Model (`ext_worker_run.py --cli devin`) | Target | Outcome & Wall Time |
|---|---|---|---|
| 1 | `fusion` (`gpt-6-2-astra-high + swe-2-1-medium`) | W7 Lean R1 | `rc=124` (`1860.0s`; `58` thms zero-axiom `Mags`/`RatQ` ring foundation) |
| 2 | `fusion` | W8 Lean R1 | `rc=124` (`1860.0s`; `63` thms `RatQ` + all concrete Pythagorean/PR/Krein witnesses) |
| 3 | `swe-2-1-xhigh` | W7 Python R1 | `rc=124` (`1260.0s`; full `verify_w7_mla_spec.py` + `test_w7_mla_spec.py` + `w7_results.json`) |
| 4 | `swe-2-1-xhigh` | W8 Python R1 | `rc=124` (`1260.1s`; 0 files written before timeout; relaunched on `fusion`) |
| 5 | `fusion` | W8 Python R2 | **`rc=0`** (`605.1s`; full W8 oracle + `14` UTs + honest `(64,5,40)` catch + `W8_PY_RECEIPT.md`) |
| 6 | `fusion` | W7 Lean R2 | `rc=124` (`1860.0s`; `124` thms complete ordered-field `RatQ` kernel) |
| 7 | `fusion` | W8 Lean R2 | `rc=124` (`1860.0s`; `112` thms complete `RRaw`/`RRep` kernel + witnesses) |
| 8 | `fusion` | W7 Lean R3 | `rc=124` (`1860.0s`; `186` thms domain layer; host added `4` final thms + `split` cleanup + `VerifyAxioms` -> `190/190`, `0`w, `LC RC=(0,0)`) |
| 9 | `fusion` | W8 Lean R3 | **`rc=0`** (`1698.7s`; `264/264`, `0`w, `VerifyAxioms`, `LC RC=(0,0)`, `W8_LEAN_RECEIPT.md`) |
| 10 | `swe-2-flash-medium` (`--read-only`) | W8 anti-vacuity audit | **`rc=0`** (`29.0s`; **`PASS`**, `0` forbidden, Law-4 caveats logged) |
| 11 | `swe-2-flash-medium` (`--read-only`) | W7 anti-vacuity audit | **`rc=0`** (`45.1s`; **`PASS`**, `0` forbidden, Law-4 caveats logged) |

- **Totals:** `7` Devin `fusion` + `2` `swe-2-1-xhigh` + `2` `swe-2-flash-medium` RO = **`11` invocations**, **`0` Claude/Anthropic calls (`H4 PASS`)**, **`$0.00` GPU/API spend**.

---

## 4. Verification & Artifact SHA-256 Manifest (`22` Files)

- **Audit-Check:** `aletheia audit-check $HOME/Projects/expedition/studies/astra-ws-wave4 --lean-audit --allow-project-import MLASpecObstructionCert --allow-project-import PRCollapseWhiteningCert --scripts $HOME/Projects/expedition/studies/astra-ws-wave4/w7_mla_spec_obstruction/verify_w7_mla_spec.py $HOME/Projects/expedition/studies/astra-ws-wave4/w8_pr_collapse_wwhite/verify_w8_pr_wwhite.py --strict-unseeded --safety-scan --include-host-hygiene --strict-ancestors` -> **`PASS`** (`22` files, `r4_scripts_passed=2/2`, `lean_files_checked=4`, `0` findings).

| File (`studies/astra-ws-wave4/...`) | Bytes | SHA-256 |
|---|---:|---|
| `STAGE1_REPORT.md` | `14,329` | `e66dbb097e64074a29cffcb2d501e16ec1ff2b5d4a5045c2ee00561ddc170031` |
| `STAGE1_VERDICT.json` | `7,276` | `e62b7a55ff6728904fe23c293f85bc157104c5d5ade63d6b2b5511fc51bbe747` |
| `w7_mla_spec_obstruction/MLASpecObstructionCert.lean` | `101,222` | `f5e57939bf04a653569b92ce96333bf03df142b201fdfca43fbc1a451066b646` |
| `w7_mla_spec_obstruction/VerifyAxioms.lean` | `7,308` | `b3837036ba032af91f546172c6a07afa8f7d17c319e05d40abbc5bfe9d0b0a5d` |
| `w7_mla_spec_obstruction/W7_LEAN_RECEIPT.md` | `2,492` | `c626e2ab7df3566b4686cd745cf2cdcd1c29db9661f3155625e70ce4b8fc1267` |
| `w7_mla_spec_obstruction/W7_PY_RECEIPT.md` | `3,243` | `53dacd79902e1a8540f73e139b51a5473f5edaac7dbccb9f6bf1a4b0dd09259f` |
| `w7_mla_spec_obstruction/lake-manifest.json` | `154` | `4e0b055f358ff54985191e6ab1c79879a592c8a912d2bc067503fb657b31927e` |
| `w7_mla_spec_obstruction/lakefile.toml` | `172` | `e34d40a362045bfaccb9bf5fb00a8697af1fa8713a546e98222c415c415a01e4` |
| `w7_mla_spec_obstruction/lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `w7_mla_spec_obstruction/test_w7_mla_spec.py` | `16,158` | `03d882778401d7b1e6868e822a82e3d8a4910ed5a447674d3e4b4b8c8ddd9b4d` |
| `w7_mla_spec_obstruction/verify_w7_mla_spec.py` | `69,050` | `4a7325b8856b0ac82e7e715e42d0876f3f4fa4acc04770998dea74eefd4de5e7` |
| `w7_mla_spec_obstruction/w7_results.json` | `95,941` | `74d3e4bacefaf6fd68ee2f4e8ea60ef4e405f8588f31c023ae0bcec846008776` |
| `w8_pr_collapse_wwhite/PRCollapseWhiteningCert.lean` | `107,792` | `07775d1339544c6c12d6da3b9ccd543635d4c827e01bbc638b3fd9ddf4b5094c` |
| `w8_pr_collapse_wwhite/VerifyAxioms.lean` | `7,773` | `8797b68494a9a024949b5b98057be302efc40d923afd1e2a7cd6d10e7b9fcad7` |
| `w8_pr_collapse_wwhite/W8_LEAN_RECEIPT.md` | `1,138` | `83eb293508296a1e86e0af8eeb79cf7c99258d041c5ee1e803ee8777785e5219` |
| `w8_pr_collapse_wwhite/W8_PY_RECEIPT.md` | `3,420` | `bd2abf77adeed9e8e6c772f116e4390bf8477448a4d13d0c2a590abf4800a944` |
| `w8_pr_collapse_wwhite/lake-manifest.json` | `155` | `0edf506b13df8993d90c6876cdc9d06b9e136cf567408b6b7bf78a6ebe0c28cf` |
| `w8_pr_collapse_wwhite/lakefile.toml` | `175` | `3e36890659c6b46e1f2323637685e2c3f67d6892c8956be98291da5abe1c0f8d` |
| `w8_pr_collapse_wwhite/lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `w8_pr_collapse_wwhite/test_w8_pr_wwhite.py` | `4,845` | `c0873c6aca3ced5278f7be51fb2919c3adf4fd1eb2644f44beb917fe2d313b65` |
| `w8_pr_collapse_wwhite/verify_w8_pr_wwhite.py` | `19,200` | `c6ecac408f595d14d50de0000e6284237cf9a5745d7ee0c595e7714d88165e3e` |
| `w8_pr_collapse_wwhite/w8_results.json` | `56,727` | `bfdc03f32a4e9ba80df63a0a1a82b4da7836536d604a4e0fa9e17ef638de452d` |
