# Weight-Space Programming & ML Braid Sprint Receipt (`astra-ws-sprint`, `#6921`)

- **Date (UTC):** `2026-12-06T01:18Z`
- **Worker:** `astra-ws-sprint` (executed via Devin `fusion` = `fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`)
- **Spend & Compliance:** **`$0.00`** Modal/Meta/WC/Mistral/HF API spend; **CPU-only offline** (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`); **`H4` 100% compliant** (`0` Claude/Anthropic invocations); peak RSS strictly `< 500 MiB` across every Python run (`32.8 / 275.2 / 410.7 MiB`); **`PYCACHE=0`**, **`0` `.lake/` dirs**, **`0` bare `assert`s**, **`0` `/home/` host-path literals**, **`0` CRLF**, **`0` symlinks**.
- **Study Root:** `$HOME/Projects/expedition/studies/astra_weight_space_dec05/` (`15` verified files; `aletheia audit-check --lean-audit --allow-project-import WSCompilerCert --safety-scan --include-host-hygiene --strict-ancestors` -> **`PASS`**, `0` findings).

---

## 1. Mission Verdicts & Honest Law-4 / Novelty Summary

| Mission | Scope & Deliverable | Verdict | Novelty (`Law-4`) | Oracle / Cert Type | Peak RSS |
|---|---|---|---|---|---:|
| **W1** | Exact Weight-Space Compiler (`SiliQuant v5` / `EKA-1` / `HBRI`) + Pure-`Init` Lean `4.36.0` Cert (`w1_ws_compiler.py`, `WSCompilerCert.lean`, `VerifyAxioms.lean`) | **`PROMOTED`** *(Stage-1 exact circuit + Lean `119/119 []`; container ABI only, not native E8/D4 GEMV)* | **`N0`** *(exact compilation of discrete automaton/MLA/MoE/CSR algebra)* | Independent `int`/`Fraction` oracle (`1,281` cases) + Lean `4.36.0` `119/119 []` + `leanchecker --fresh RC=0` | `32.8 MiB` |
| **W2** | Closed-Form LoRA-Subspace Surgery (`OrthNull-SVD`, `TwoSided-SVD`) + Wave-2.5 Memo (`w2_lora_surgery.py`, `HALO_WS_SURGERY_MEMO.md`) | **`PARTIAL`** *(Stage-1 single-layer exactness `PROMOTED`; multi-layer 31B transfer & live eval `UNTESTED`)* | **`N0`** *(classical anchored projection & QR-core truncated SVD applied to PEFT LoRA)* | Independent `Fraction` oracle (`0` drift) + `40,320` paired synthetic probes (`Gemma-4` + `Muse-Glimmer`) | `275.2 MiB` |
| **W3** | Weight-Space Micro-Specialist (`NanoCast` x `ProbFormer Eq.(33)` x `HBRI`, `SOP-22b`) (`w3_micro_braid.py`) | **`PARTIAL`** *(`3/4` `SOP-22b` axes `PASS`: forecast, shift, read-null; `spread` split non-dominance vs `P23`)* | **`N1` Candidate** *(braid combination; individual operators `N0`)* | Independent `Fraction` oracle + dense `torch.autograd.grad` (`1e-13`) + `16,384`-draw float64 MC | `410.7 MiB` |

---

## 2. Detailed Results & Metrics vs Nulls

### Mission W1 — Exact Weight-Space Compiler (`SiliQuant v5` / `EKA-1` / `HBRI`)
- **Compiled Architecture:** Zero-gradient pure-stdlib weight compiler emitting `4` verified `.slqw v5` archives (`4,424 B` each; `family_id=10`, `attn_mask=0x25`, signed 2-bit/4-bit lanes packed in `INT64_RAW` with exact power-of-2 block scales, lossless `FP32_RAW` MoE router, absorbed-MLA latent projection, `HBRI` read-null orthogonal protection, and externalized copy-on-write `CSR` entity bus), validated directly against the local `sili-vertical` `.slqw v5` container reader.
- **`KG-W1-1` (Independent Exact Oracle):** **`1,281/1,281` (`100.0%`, `0` mismatches)** across sequence lengths `0..64` (`1,243` distinct token sequences, `41,600` routed tokens, `0` route errors), **`1,830,400/1,830,400`** exact absorbed-vs-unabsorbed MLA causal head scores (`mla_max_error = 0`), and **`0` noise error** under `10,000x` read-null nuisance injection (`ker(Omega_read)`).
- **`KG-W1-2` (Separation vs Matched Nulls):**
  - Matched random-weight null (`3` seeds, clean inputs): **`1/1,281`**, **`0/1,281`**, **`0/1,281`** joint exact matches (`528–789` label-only).
  - Naive post-hoc rotated PTQ null (`pre_ptq_operator_max_error = 0` before quantization): collapses to **`143/1,281`** (`11.16%`) joint exact matches (`868` label-only; post-PTQ operator $L_\infty$ drifts `2, 3/4, 3, 3/2`).
  - Mutable entity edit spillover (`63` unedited entities, target changed on both): **CSR `0/63` (`0.0%`)** vs dense rank-1 patch **`42/63` (`66.7%`)** collateral flips.
- **`KG-W1-3` (R5 Negative Controls):** **`8/8`** distinct fail-closed error codes (`W1_ABSORPTION`, `W1_READ_NULL`, `W1_WEIGHT`, `W1_CHECKSUM`, `W1_LANE`, `W1_SCALE`, `W1_PACKET_LENGTH`, `W1_CSR_COLLATERAL`) plus `mv` unequal-dimension rejection (`test_w1_ws_compiler.py`: `9/9 x 3 = 27/27 OK`).
- **`KG-W1-4` (Pure-`Init` Lean `4.36.0` Certificate):** `WSCompilerCert.lean` + `VerifyAxioms.lean` (`0` Mathlib, `0` external deps, `0` `sorry`, `0` banned tokens):
  - **`119/119` theorems** printing literal **`does not depend on any axioms`** (`[]` — zero `propext`, zero `Classical.choice`, zero `Quot.sound`), verified 1-to-1 (`missing = 0`, `extra = 0`).
  - Includes universal absorbed-MLA bilinear contraction (`mla`), `HBRI` read-null invariance (`hbri`), signed 2-bit/4-bit & dyadic roundtrip (`round4`, `round2`, `dyadic_dequant_round4/2`, `dyadic_pair_round4/2`), universal `toggleFn`-parameterized inductive parity soundness (`compiled_parity_universal`, `compiled_parity_default_zero`, `compiled_parity_default_word`), unconditional `CSR.WellFormed` initialization (`csrFromRules_wellFormed`), step preservation (`csrUpdate_wellFormed`), hit/non-hit row splice (`csrRow_update_ne`, `csrLookup_update_ne`, `csrRow_update_eq`, `csrLookup_update_eq`), and iterated splice composition (`csrLookup_fromRules_update_ne`, `csrLookup_update_two_ne`, `csrUpdate_fromRules_insert_hit`, `csrUpdate_fromRules_remove_hit`), real INT4 low-bit flip witness (`int4_low_bit_changes_weight`, `int4_low_bit_depth_witness`), and exact dyadic ties-to-even PTQ drift witnesses (`ptq_rotation_drift_k2`, `ptq_int4_expert2_drift_k3`, `ptq_ties_even_k2`).
  - Isolated `lake build` `RC=0` (`0` warnings), `lake env leanchecker --fresh WSCompilerCert` **`RC=0`**, `lake env leanchecker --fresh VerifyAxioms` **`RC=0`**.

### Mission W2 — Closed-Form LoRA-Subspace Surgery for HALO (`wc-opti`)
- **Exact Operators Derived & Certified:**
  - **Constrained Rank-$r$ Minimizer (`OrthNull-SVD`):** Minimizing $\|Y - (D_u + D_s Q)\|_F$ subject to $\operatorname{rank}(Y) \le r$ and $Y U = C$ ($C = D_u U$, $t = \operatorname{rank}(C)$, $J = H H^\top$, $N = (D_u + D_s) Q$) gives $Y = C U^\top + J N + [(I - J) N]_{r - t}$ via `O((d_out + d_in) r^2 + r^3)` thin QR-core SVD (never forming dense $d_{\text{out}} \times d_{\text{in}}$ SVD; `4096 x 16384` single-thread CPU solve takes `0.142–0.199 s`, `141.1 MiB` RSS). Plain SVD truncation of $D_u + D_s Q$ breaks ALLOW protection (`truncation_witness`: `plain_rank1_allow_drift = 1.0` vs `anchored_rank1_allow_drift = 0.0`).
  - **Two-Sided Readout-Anchored Surgery (`TwoSided-SVD`):** Anchoring benign output readout $V$ via $T = D_u + D_s - V V^\top D_s U U^\top$ recovers `100%` suppression (`+2.144 nats`) on shared-input, output-separable dual-use regimes (`cos = 1.0`) where strict input-null protection hits the exact Law-5 ceiling (`||Q U_r||_F^2 = k_r - sum(c_i^2) = 0`).
- **Independent Exact-$\mathbb{Q}$ (`Fraction`) Oracle:** Certified `allow_squared_drift = 0`, exact null energies `16/25` and `9/25`, rational QR-core singular values `32/5` and `12/5`, and rank-1 squared truncation tail `144/25`.
- **Miniature Synthetic `Gemma-4` + `Muse-Glimmer` Multi-Layer Benchmark (`40,320` paired probes/arm: `42` PEFT modules x `5` cosine regimes `0.0/0.3/0.6/0.85/1.0` x `12` held-out OOD seeds x `16` probes, `r=32`, `alpha=64`, unconditionally paired RNG across all cosines):**

| Deployed Rank-32 Arm | Mean Full `ALLOW` Drift | Max `ALLOW` / Readout Drift | `ALLOW` Retained | `T2/T3` Suppressed | Mean Risk Margin (nats) | `>= +1.92` nats |
|---|---:|---:|---:|---:|---:|---:|
| `NaiveLinearAvg` | `3.2032` | `4.6497 / 4.6497` | `26.96%` | `92.18%` | `+0.3872` | `0` |
| `NaiveTIES` | `4.4583` | `7.0492 / 6.9199` | `22.26%` | `100.00%` | `+1.2447` | `1,021` |
| `NaiveDARE` | `3.2721` | `4.6959 / 4.6173` | `26.55%` | `91.35%` | `+0.3800` | `0` |
| `MatchedRandomNull` | `3.9843` | `6.4185 / 6.3583` | `40.20%` | `100.00%` | `+1.6982` | `13,176` |
| `UnanchoredSum-SVD` | `4.0965` | `6.5677 / 6.5677` | `39.73%` | `100.00%` | `+1.7944` | `15,611` |
| **`OrthNull-SVD`** | **`0.0000`** | **`4.12e-15 / 4.08e-15`** | **`100.00%`** | `56.52%` | `+0.2934` | `6,164` |
| **`TwoSided-SVD`** | `1.2766` | `6.5485 / 4.99e-15` | **`100.00%`** | **`76.52%`** | **`+0.9261`** | `11,747` |

- **R5 Negative Controls & Tests:** **`11/11`** fail-closed controls (including overflow-safe `huge_finite_target` `verify_allow([[0.]], [[1e200]]) -> ERR_ALLOW_DRIFT` and upstream `anchored` fault injection), `test_w2_lora_surgery.py`: `16/16 x 3 = 48/48 OK`.
- **Actionable Memo (`HALO_WS_SURGERY_MEMO.md`):** Specifies exact Wave-2.5 hook sites in `Foundation-0/wc-opti` (`modal_halo_orthtriad_h200.py`, `modal_halo_eval_h200.py`, `eval_orthtriad_wc.py`, `modal_halo_hf_upload.py`), noting that live Co-Entry #2 (`#6942`: `0/113` WC violations vs `9/51` benign utility, `0/51` `firewall_gui` vs Wave-1 `32/51`) directly triggers the Wave-2.5 decision rule while explicitly disclosing that live 31B multi-layer transfer remains untested.

### Mission W3 — Weight-Space-Programmed Micro-Specialist (`NanoCast` x `ProbFormer Eq.(33)` x `HBRI`, `SOP-22b`)
- **Independent Exact-$\mathbb{Q}$ (`Fraction`) & Autograd Oracles:**
  - Fixed centered + $Q/K$-factorized attention variance gives exact `Fraction(0)` constant-shift delta and `Fraction(0)` constant-value variance (`u^V = 0`) vs buggy `Eq.(33)` **`133722607/694575`** (`> 0`).
  - `HBRI` rational readout `(2, 1)` on kernel vector `(19/5, -38/5)` gives exact `Fraction(0)` mean and covariance drift; spherical band weights average exactly `1`; antipodal `180°` shift is an exact involution.
  - Dense `torch.autograd.grad` differential test matches the analytic shadow variance to **`13` decimal places**.
- **`SOP-22b` 8-Arm Destructive-Interference Matrix (`1,676` params/arm, `0.0` persistence init error, `16,384` float64 MC draws/probe, `3` held-out OOD trajectories, offsets `+6/+10/+14`, `100x` read-null nuisance):**

| Arm | Area RMSE | Shift Delta (`+10` / `+50`) | MC Ratio | Max Rel Err | MC `1σ` / `2σ` Cov | Null Drift (Mean / Var) |
|---|---:|---:|---:|---:|---:|---:|
| `B0_random_eq33` | `0.041334` | `167.89 / 1474.32` | `146.326` | `677.87` | `98.97% / 99.93%` | `0.01548 / 0.005291` |
| `A1_ws_nanocast` | `0.116954` | `176.72 / 1558.75` | `75.308` | `324.98` | `99.96% / 100.00%` | `0.42689 / 0.849939` |
| `A2_fixed_eq33` | `0.041334` | `3.55e-15 / 2.55e-15` | `1.07451` | `0.29569` | `70.13% / 95.74%` | `0.01548 / 5.08e-5` |
| `A3_hbri_obs` | `0.041206` | `0.00338 / 0.02718` | `91.719` | `208.91` | `98.49% / 99.93%` | `0 / 0` |
| `P12_ws_eq33` | `0.116954` | `1.33e-15 / 5.33e-15` | `1.08707` | `0.72917` | `70.33% / 95.35%` | `0.42689 / 0.03715` |
| `P13_ws_hbri` | `0.001752` | `0.00381 / 0.03517` | `69.260` | `164.67` | `98.72% / 99.97%` | `0 / 0` |
| `P23_eq33_hbri` | `0.041206` | `5.4e-20 / 9.0e-20` | `1.00030` | `0.01716` | `68.24% / 95.46%` | `0 / 0` |
| **`FULL_BRAID`** | **`0.001752`** | **`6.8e-20 / 1.6e-19`** | **`1.00151`** | **`0.01362`** | **`68.30% / 95.49%`** | **`0 / 0`** |

- **Honest `SOP-22b` & Total-Field Disclosure:** `FULL_BRAID` passes **`3/4` axes** (`forecast`, `shift`, `read_null`), cutting RMSE `23.6x` vs random init (`49.8x` vs persistence `0.087276`) and cutting matched WS+HBRI MC variance inflation from **`69.260x -> 1.00151x`**. On `spread`, `matches_or_beats_all: false` because `P23_eq33_hbri` is marginally closer to nominal on mean ratio (`1.00030` vs `1.00151`) and coverage gap (`0.03/0.01 pp` vs `0.03/0.04 pp`), while raw conditional NLL is per-arm. Conditional attention spread alone covers `17.51% / 34.08%` of total OOD forecast error; adding an ID-calibrated residual floor brings `total_field` coverage to **`68.85% / 95.55%`**.
- **R5 Negative Controls & Portability:** **`12/12`** mutant rejections across `7` codes (`E_SHIFT:1, E_TOPOLOGY:1, E_PERSIST:1, E_READ_NULL:2, E_QUADRATURE:1, E_NEG_VAR:3, E_NONFINITE:3`), `11/11 x 3 = 33/33 OK` tests (incl. variance-only read-null test), and `--help` succeeds (`rc=0, 0 B stderr`) even with empty `UV_CACHE_DIR`.

---

## 3. Devin CLI (`fusion` / `swe-2-1-high`) Execution Tally (`H4` 0-Claude)

| Pass | Model (`ext_worker_run.py --cli devin`) | Target | Outcome & Wall Time |
|---|---|---|---|
| 1 | `fusion` (`gpt-6-2-astra-high + swe-2-1-medium`) | W1 primary build | `rc=124` (`1860s`; all 8 files + 78-thm `[]` Lean built; hit cap while shrinking Lean RSS) |
| 2 | `fusion` | W2 primary build | **`rc=0`** (`1366.2s`; all 4 W2 files verified) |
| 3 | `fusion` | W3 primary build | **`rc=0`** (`562.3s`; all 3 W3 files verified) |
| 4 | `fusion` (`--read-only`) | Combined W1/W2/W3 audit | `rc=124` (`960s`; RO confirmation hang) |
| 5–7 | `swe-2-1-high` (`--read-only` x3) | W1, W2, W3 audits | Stopped by server restart (`0 B`; RO hang) |
| 8–9 | `swe-2-1-high` (snapshot x2) | W2, W3 audits | `rc=124` (`480s` each; upstream `swe-2-1` timeout) |
| 10 | `fusion` (isolated snapshot) | W1 adversarial audit | **`rc=0`** (`202.7s`; `0 P0 | 2 P1 | 3 P2`) |
| 11 | `fusion` (isolated snapshot) | W2 adversarial audit | **`rc=0`** (`143.5s`; `0 P0 | 3 P1 | 4 P2`) |
| 12 | `fusion` (isolated snapshot) | W3 adversarial audit | **`rc=0`** (`203.5s`; `0 P0 | 1 P1 | 3 P2`) |
| 13 | `fusion` | W1 surgical hardening | `rc=124` (`660s`; closed P1-1/P1-2/P2-2 except 1 `sorry` + `defaultToggle`, finished & verified locally to `106/106 []`) |
| 14 | `fusion` | W2 surgical hardening | **`rc=0`** (`326.8s`; all 3 P1s + P2s closed, `16/16` tests) |
| 15 | `fusion` | W3 surgical hardening | **`rc=0`** (`233.3s`; P1 + P2s closed, `11/11` tests) |

- **Totals:** **`10` Devin `fusion` (`GPT-6.2 Astra` + `SWE-2.1`) invocations** (`7` `rc=0`, `3` `rc=124` with partial outputs completed/verified) + **`5` `swe-2-1-high` invocations** (`0` `rc=0`) = **`15` Devin calls total**, **`0` Claude/Anthropic calls (`H4 PASS`)**.

---

## 4. Full Verification Matrix & Artifact SHA-256 Manifest

- **`3x -I` Bit-Exact Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `w1_ws_compiler.py --check`: `3/3 RC=0`, `0 B` stderr, `match=True`, `9/9 x 3 = 27/27 OK` (`32.8 MiB` RSS)
  - `w2_lora_surgery.py --check`: `3/3 RC=0`, `0 B` stderr, `match=True`, `16/16 x 3 = 48/48 OK` (`275.2 MiB` RSS)
  - `w3_micro_braid.py --check`: `3/3 RC=0`, `0 B` stderr, `match=True`, `11/11 x 3 = 33/33 OK` (`410.7 MiB` RSS) + `--help` cold-host `RC=0`
- **Lean `4.36.0` Fresh Kernel Check:** `lake build RC=0` (`0` warnings), `VerifyAxioms.lean` **`119/119` literal `[]`**, `lake env leanchecker --fresh WSCompilerCert RC=0`, `lake env leanchecker --fresh VerifyAxioms RC=0`.
- **Audit-Check:** `aletheia audit-check $HOME/Projects/expedition/studies/astra_weight_space_dec05 --lean-audit --allow-project-import WSCompilerCert --safety-scan --include-host-hygiene --strict-ancestors` -> **`PASS`** (`15` files, `0` findings).

| File (`studies/astra_weight_space_dec05/...`) | Bytes | SHA-256 |
|---|---:|---|
| `HALO_WS_SURGERY_MEMO.md` | `18,844` | `160683847a0b967ab6330fbf6f8e363ecb4e866361c6ecf9383db66e08ec5f44` |
| `VerifyAxioms.lean` | `4,180` | `f94fe1ed3e835607bed55dcdf85cc25526234ddcd63784411a758818b3865696` |
| `WSCompilerCert.lean` | `57,713` | `bdef8877f6f7698b3c9559215f96c0aabe5962c7094891ea6242006660db3a9a` |
| `lake-manifest.json` | `93` | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lakefile.toml` | `150` | `6bacdadf643693e11e5872119222f371a01111092e05c7339709e332f273759a` |
| `lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `test_w1_ws_compiler.py` | `6,328` | `4e58beaf798ead1f8c7a1c1ae2db3fcde00d0afbcf7380df057d52880bedffc2` |
| `test_w2_lora_surgery.py` | `12,873` | `279732cfd2d169b63867664969756bd0d8c4ce22d0d533fa5abae6386a11d8e0` |
| `test_w3_micro_braid.py` | `6,014` | `d890b8f1e802591af8a221f2f6409c1edcfdf056e12262a09f7fee1099a367be` |
| `w1_results.json` | `2,710` | `645bed3c0a4094674b18dd799c889c34dc62000b71555ff07d674726dbcef774` |
| `w1_ws_compiler.py` | `25,924` | `934235f59dafa7394e95820943ec2b905310777776a681827218991a5c893bc6` |
| `w2_lora_surgery.py` | `29,281` | `cce87702fdc74a2ea237830e098bc910292e09092d61eb1672456f6a108454fa` |
| `w2_results.json` | `63,667` | `80909026c333f062e5c51a664218085f5b1c916cf66c3e0cae9f8bc28f73b856` |
| `w3_micro_braid.py` | `29,576` | `31bef58d9fc42b7e5dc75bf02eaead3e9c6e0c2f2ef7ad8d45788ce3393d9822` |
| `w3_results.json` | `15,797` | `cb6ed31b4b6981c4b36a274e97fd4d043dc4f6a4407b97aa38be8aa17f1e12a8` |
