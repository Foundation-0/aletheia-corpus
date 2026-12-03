# R3 Independent Blinded Confirmation Audit — `EXP-P387-BW16-HAD16`

## 1. Verdict

**PASS** — `P0: 0 | P1: 0 | P2: 0`

All 4 R2 findings are **CLOSED**. Full read-only coverage of all 9 files (REPORT.md 162 ln, VerifyAxioms.lean 65 ln, lakefile.toml, lake-manifest.json, lean-toolchain, BW16Hadamard.lean 1,749 ln, verify_bw16_had16.py 1,940 ln, results.json 2,701 ln, vendor receipt 1,611 ln). Zero new defects, zero regressions.

*Scope limitation (read-only, no execution):* SHA-256 recomputation, `lake build`, live `#print axioms`, and 3-mode stdout parity were **not re-executed**. They are verified structurally + by cross-file token consistency; the script's own fail-closed runtime gates (`_verify_report_parity`, `_require`) enforce them on every documented run.

## 2. R2 Closure Matrix

| ID | Status | Evidence (`file:line`) |
|---|---|---|
| **R2-P1-1** unbacked 22.31 dB clip ablation | **CLOSED** | `verify_bw16_had16.py:1370` (`clip_mult: float = 7.5` param), `:1391` (finite/positive guard), `:1465` (`bound = clip_mult * vol_root`), `:1549–1573` (`_eval_quantizer_cell(..., clip_mult)` shared evaluator), `:1661–1669` (ablation via same evaluator, `clip_mult=7.0`, no special-casing), `:1673–1679` (fail-closed: SQNR > baseline AND clip-frac ≥ baseline), `:1681–1697` (all 6 fields computed by subtraction), `:1702` (persisted), `:1838–1856` (parity tokens). `results.json:186–211` entry present. `REPORT.md:118` cites `22.31 dB` / `22.308593 dB` / `0.016895` / `0.250781` / `+0.87 dB` — all match. Arithmetic re-verified: 22.308593−22.268523=**0.04007** ✓; 22.268523−21.401838=**0.866685** ✓; 22.308593−21.401838=**0.906755** ✓. *Soundness bonus:* at `clip_mult=7.0`, bound in data units = 7.0·vol_root·step = 7.0·(amax/7) = **amax exactly**, i.e. projection onto the true data range ⇒ SQNR can only improve; the `>` invariant is mathematically justified, not fabricated. |
| **R2-P1-2** non-deterministic stdout telemetry | **CLOSED** | `verify_bw16_had16.py:1888` (`canonical_payload` excludes `runtime_diag` **before** hashing), `:1889` (`allow_nan=False`, `sort_keys`), `:1906/1907/1915/1923` (4 deterministic stdout prints — no `wall_s`/`rss_mib`), `:1931–1933` (`runtime_diag` → `file=sys.stderr` only), `:1898–1899` (parity runs in default full mode, read-only, no prints/side effects). Grep confirms **zero `assert` statements** (all invariants via `_require`→`RuntimeError`, `-O`-safe) and no warning-triggering constructs (`-W error`-safe). `REPORT.md:159` includes `--scripts`. `results.json:2694–2697` `runtime_diag` persisted but excluded from `canonical_sha256`. |
| **R2-P2-1** 4.5155 double-rounding | **CLOSED** | `REPORT.md:26` (`+4.5154 dB → +1.8814 dB`, `−2.6340 dB`), `:80` (BW16 row `+4.5154`), `:81` (DualTower row `+4.5154`) — exactly 3 occurrences; grep finds **zero `4.5155` in REPORT.md**. `verify_bw16_had16.py:1790` guards `"4.5155" not in report_text`; `:1791–1797` recomputes gain from exact `gamma16_exact` int (avoids double-rounding) and requires `count("4.5154") >= 3`. The only `4.5155` strings in the script are the anti-regression comment `:1789` + guard literal `:1790` (intentional, not stale output). 4.5154−1.8814=**2.6340** ✓; `results.json` `nominal_coding_gain_db: 4.51545` (6dp) consistent. |
| **R2-P2-2** BLAS/OpenMP comment overstatement | **CLOSED** | `verify_bw16_had16.py:22–24` comment now says "Default **unset/empty** … while **honoring explicit non-empty external settings**"; code `:32–33` `if not os.environ.get(_blas_env): os.environ[_blas_env] = "1"` (5 vars, before `import numpy` at `:47`) — comment matches conditional semantics exactly. `REPORT.md:4` "in-script **default** single-thread BLAS pin … with zero external env overrides" accurate. Fail-closed `rss_mib <= 100.0` at `:1873`; `results.json:2696` peak 59.66 MiB ✓. |

## 3. Lean Theorem Matrix (58/58 — 1-to-1 with `VerifyAxioms.lean`, same order)

`lake-manifest.json` `"packages": []` ✓ · `lean-toolchain` `leanprover/lean4:v4.36.0` ✓ · grep for `sorry|admit|axiom|opaque|native_decide|implemented_by|unsafe|ofReduceBool|trustCompiler|Classical` → **only** the header comment asserting their absence (`BW16Hadamard.lean:4`). All proofs are `decide`/`omega`/`rfl`/explicit constructive terms (kernel-checked, no `native_decide`).

| # | Theorem | Line | Status |
|---|---|---|---|
| 1 | H16_eq_kron_H4 | 387 | SOUND — exhaustive 16×16 `decide`, non-vacuous |
| 2 | H4_symm | 391 | SOUND — `decide` |
| 3 | H16_symm | 395 | SOUND — `decide` |
| 4 | H4_orthog | 399 | SOUND — H₄H₄ᵀ=4I, `decide` |
| 5 | H16_orthog | 403 | SOUND — H₁₆H₁₆ᵀ=16I, `decide` |
| 6 | H16_orthog_left | 407 | SOUND — transpose side |
| 7 | H4_involution_dyadic | 411 | SOUND — ∀x, compose_orthog |
| 8 | H16_involution_dyadic | 417 | SOUND — ∀x |
| 9 | H4_inner_scale4 | 423 | SOUND — adjoint + orthog |
| 10 | H4_parseval_norm_sq | 439 | SOUND — corollary of 9 |
| 11 | H16_inner_scale16 | 444 | SOUND — uses 6 |
| 12 | H16_parseval_norm_sq | 459 | SOUND — corollary of 11 |
| 13 | perturbed_H4_not_orthog | 467 | SOUND — R5 neg control, explicit ≠ witness |
| 14 | Had163_orthog | 486 | SOUND — literal masks, `decide` |
| 15 | Had163_orthog_left | 491 | SOUND |
| 16 | Had163_parseval_norm_sq | 496 | SOUND — ∀x via 15 |
| 17 | hadToBitInt_one | 520 | SOUND — `rfl`, [] |
| 18 | hadToBitInt_neg_one | 521 | SOUND — `rfl` |
| 19 | bitToHadInt_zero | 522 | SOUND — `rfl` |
| 20 | bitToHadInt_one | 523 | SOUND — `rfl` |
| 21 | bit_had_roundtrip | 525 | SOUND — guarded h∈{±1} |
| 22 | had_bit_roundtrip | 531 | SOUND — guarded b∈{0,1} |
| 23 | H16_signedRows_biject_RM14 | 576 | SOUND — 32×16 `decide` |
| 24 | RM14_biject_signedH16Rows | 581 | SOUND — inverse direction |
| 25 | geoRefineMasks_eq_RM14 | 586 | SOUND — literal mask table ≡ RM(1,4) |
| 26 | RM14_injective | 591 | SOUND — 32 distinct, `decide` |
| 27 | RM14_zero | 599 | SOUND |
| 28 | RM14_xor_closed | 603 | SOUND — GF(2) linearity |
| 29 | RM14_weight_cases | 625 | SOUND — 0/8/16 |
| 30 | RM14_weight_enumerator | 642 | SOUND — 1/30/1 + all-other-0 |
| 31 | RM14_min_distance | 650 | SOUND — lower bound + wt-8 witness |
| 32 | RM14_self_orthogonal | 660 | SOUND — even overlap ∀u,v |
| 33 | Had163_row9_not_in_RM14 | 671 | SOUND — separation witness |
| 34 | LambdaA_RM14_zero | 720 | SOUND — explicit witness |
| 35 | LambdaA_RM14_neg | 724 | SOUND — constructive z′ |
| 36 | LambdaA_RM14_add | 734 | SOUND — uses xor_closed + add_xor |
| 37 | BW16_zero | 747 | SOUND |
| 38 | BW16_neg | 751 | SOUND — uses wt≡0 mod4 |
| 39 | BW16_add | 764 | SOUND — uses self_orthogonal (parity preserved) |
| 40 | BW16_int_mul | 800 | SOUND — Nat induction + negSucc |
| 41 | InBW16_iff_mod2_and_sum_mod4 | 814 | SOUND — both directions, intrinsic char |
| 42 | LambdaA_RM24_zero | 855 | SOUND |
| 43 | LambdaA_RM24_neg | 888 | SOUND — mod2 congr |
| 44 | LambdaA_RM24_add | 905 | SOUND |
| 45 | LambdaA_RM14_subset_RM24 | 925 | SOUND — RM(1,4)⊂RM(2,4) |
| 46 | LambdaA_RM14_normSq_mod4 | 1055 | SOUND — ∀v |
| 47 | LambdaA_RM14_nonzero_coset_normSq_ge_8 | 1075 | SOUND — ∀z, u≠0 |
| 48 | LambdaA_RM14_min_norm_sq | 1096 | SOUND — bound 4 + twoE0 witness (sharp) |
| 49 | LambdaA_RM14_minimal_eq_axes | 1226 | SOUND — iff, shell=32 axes only (crown) |
| 50 | BW16_strict_index2_sublattice | 1281 | SOUND — inclusion + twoE0∉BW16 + coset split |
| 51 | BW16_min_norm_sq | 1311 | SOUND — bound 8 + BOTH witnesses (2D₁₆ & wt-8) |
| 52 | LambdaA_RM24_min_norm_sq | 1507 | SOUND — bound 4 + 2e0 & wt4 witnesses |
| 53 | H16_automorphism_BW16 | 1596 | SOUND — ∀v∈BW16, div4 + closed-form expansion |
| 54 | H16_automorphism_BW16_involutive | 1665 | SOUND — Q₁₆²=id ⇒ bijectivity |
| 55 | H16_breaks_LambdaA_RM14 | 1684 | SOUND — (H₁₆·2e0)₀=2≢0 mod4 |
| 56 | hermite_gamma16_exact_values | 1719 | SOUND — exact Nat, [] |
| 57 | hermite_gamma16_strict_chain | 1728 | SOUND — strict ordering |
| 58 | BW16_vs_LambdaRM14_exact_ratios | 1739 | SOUND — 16384/128²/135/4320/10000 |

## 4. New Findings

**Zero regressions / zero new defects (P0:0, P1:0, P2:0).** Specifically scrutinized and cleared:

- **`_eval_quantizer_cell` / `_quantize_dequantize_block`**: `clip_mult` validated (`:1391`); `zero_clip` dict is per-call (no aliasing); clipped fracs emitted only in clipped mode (matches results.json schema); no tautological or circular assertions.
- **Exact-Q routines** (`_lll_reduce_q:551`, `_exact_int_interval_for_sq:606`, `_exact_fincke_pohst_min_shell:626`, `_exact_cvp_prove_optimal:687`): interval bounds provably tight (floor-isqrt identity + explicit tightness `_require`s); SVP symmetry-breaking (highest-index nonzero > 0) correct; monotone `min_norm` pruning cannot miss minimal vectors; CVP `>= best_sq` prune correctly searches *strictly* closer points; LLL self-verifies integrality, |det U|=1, UB=B_lll, GS orthogonality/reconstruction. R5 stretched-Z¹⁶ control τ=30 (`results.json:7`) ✓.
- **`run_cvp_verification_tests`**: 64 fixed points, 16 Voronoi perturbations (0.45·d_min < d_min/2 for all 5 lattices), 256 membership, 180 FP optimality proofs, R5 A/B/C controls (16/16, 5/5, 35/64) — all match `results.json:213–280`.
- **`_read_regular_file_nofollow` / `_sha256_regular_file`**: segment-wise `O_NOFOLLOW|O_DIRECTORY`, leaf `O_NOFOLLOW|O_NONBLOCK`, `S_ISREG` + pre/post `st_ino/st_dev` identity check (TOCTOU-resistant), `..`/`/` rejection. JSON strictness: `object_pairs_hook=_reject_dup_keys`, `parse_constant=_reject_nonfinite_const`, `allow_nan=False`, CRLF rejection — all present.
- **`main()`**: `-O`-safe (no asserts), `-W error`-safe (no warning constructs; `ravel()[idx]+=` operates on a guaranteed C-contiguous view), `-I`-safe (BLAS pins set via `os.environ` before numpy import; `-E` only ignores PYTHON* vars). `--selftest`+`--check-report` mutually excluded (`:1866`).

*Non-defect observations:* (a) `_quantize_dequantize_block` docstring (`:1384`) describes the default ±7.5 bound in prose while code is parameterized — accurate for the default, not misleading. (b) `results.json` full-file SHA in REPORT §5 is a snapshot hash (persisted `runtime_diag.wall_s` is run-dependent); the documented reproduction commands run **without** `--write-json`, so the file is never rewritten and the stable `canonical_sha256` is the parity anchor — no reproducibility gap.

## 5. Deterministic Cross-Checks Performed

| Check | Result |
|---|---|
| `canonical_sha256` full + 16-char prefix: REPORT §3/§5 ↔ `results.json:2` ↔ py `:1889` | ✓ `81bd2fe180175892…cf3bf43b` |
| 7 lattice rows (vol, d_min², τ, FP nodes, γ¹⁶, δ, 4dp gain): REPORT §3 ↔ `results.json:46–140` | ✓ all (nodes 153/564/1470/1697/7721/15839/14115; gains +0.0000/+1.8814/+2.6340/+3.0103/+4.1392/+4.5154/+4.5154) |
| 5 Voronoi G±SE, shaping gains, z=4.76: REPORT §1/§3 ↔ `results.json:2662–2692` | ✓ (0.06829/0.07159/0.06915/0.06967/0.08325; +0.8649/+0.6596/+0.8103/+0.7778/+0.0043) |
| §4.1 matched-covolume 4 rot × 6 method Gaussian cells + R5-null ranges + 6dp automorphism cells (23.337559/23.346839/23.302708/23.284433) | ✓ all |
| §4.2 clipped 4×6 heavy-tail cells (SQNR 2dp, out 3dp, ww 4dp), clip fracs 0.000195/0.003125 (4/1280), 0.000439/0.007031 (9/1280) | ✓ all |
| §4.2 ablation note ↔ `results.json:186–211` (6 fields) ↔ py `:1681–1697` | ✓ all |
| §4.3 deltas (+1.44/+1.50/+0.87/+2.28/+0.25/+0.14/+0.02 dB; 0.102873/0.055688=1.8473) | ✓ all |
| Selenite receipt ↔ provenance: 5.4726−5.4103=0.0623 (623/10000), 18.4166−18.2072=0.2094 GB=209.4 MB, gap 1/5000=0.0002 (0.32%) | ✓ (`vendor/…json:6–13`, `results.json:142–172`, py `:79`) |
| `runtime_diag.peak_rss_mib` 59.66 ↔ REPORT:4,85; `--scripts` ↔ REPORT:159; BLAS conditional ↔ py:22–33 | ✓ |
| VerifyAxioms 58 `#print axioms` ↔ 58 public `theorem` decls (1-to-1, same order); `packages: []`; toolchain v4.36.0 | ✓ |
| REPORT §5 full SHA-256 tokens (lean/py/results/receipt) | Present & cross-consistent (receipt hash identical in py:79 / results:171 / REPORT); **byte-level recomputation not possible read-only** — enforced at runtime by `_verify_report_parity:1775–1787` |

**Conclusion:** R3 confirms a clean, fail-closed, deterministic study. All R2 defects closed with honest, shared-evaluator-backed evidence; 58/58 Lean theorems sound and non-vacuous; full REPORT↔results.json↔script numerical parity holds. **PASS (0/0/0).**
