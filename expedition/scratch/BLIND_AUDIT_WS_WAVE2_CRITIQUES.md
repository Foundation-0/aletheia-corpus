# Blinded External Panel Verbatim Critiques — `astra-ws-wave2` (`431/431 []` Pure-`Init` Lean `4.36.0`: `W4/W5/W6`)

- **Audit Round:** `AUDIT-ASTRA-WS-WAVE2-DEC05` (`2026-12-06T04:06Z`, `$0.00` GPU/API spend, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.gemini/antigravity-cli/brain/ca1f569b-fb86-451d-a555-59a9b2c5389a/scratch/PROMPT_BLIND_WS_WAVE2.md` (`55` lines, `7,645 B`, `sha256:5bec5c6219c025bf573dc5c3680de47514c1579be76261efc71ff35cb5e0c436`, zero model/vendor/tier/CLI/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/ws_wave2_audit/` (`29` read-only `0444` files / `0555` dirs matching `$HOME/Projects/expedition/studies/astra-ws-wave2/` with `diff -rq` = 0; `aletheia audit-check` `PASS` on snapshot, deleted post-verdict -> `SNAP_GONE=1`, `PYCACHE=0`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `route=PASS`, `h4=PASS`, `rc=0`, `180.9s`, `11` assistant turns / `20` reasoning entries, `63` completed `file_system.read_file` calls / `1` denied `file_system.bash` policy check, `838,685 B` / `4,319` lines JSON log `sha256:a856fb603367b6c3b89a3695d51e2ed889e2ce61407d7eda15ef3f8d8b37464e`, extracted `8,836 B` / `67` lines critique `sha256:b9439686ca2fb621b259c81a56cd69d77a84fb44c1d3d596bb521a242580dd4b`, `homing=ORBITING p_fail=0.22 score=+0.56` -> **`PASS`** `P0: 0 | P1: 0 | P2: 2`)
  2. **Panel B (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `route=PASS`, `h4=PASS`, `rc=1` on `--max-turns 48` cap after reading all `29/29` files and emitting complete report, `372.5s`, `11,932 B` / `92` lines log `sha256:e46a92b297b726dffd2213f1ff75e91a677db5b671622bd61b89077453e37d0a`, `homing=ORBITING p_fail=0.18 score=+0.65` -> **`REVISE`** `P0: 0 | P1: 1 | P2: 5`)

---

## Panel A — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All 29 files fully read. Composing the final audit.

# Independent Read-Only Adversarial Audit — Tracks W4, W5, W6

## 1. Files and exact line ranges read (all 29 files, complete)

**Methodology disclosure:** Strictly static, read-only inspection. No shell, build, `lake`, `leanchecker`, Python, or theorem-prover execution was run by me; no file was written, edited, created, or deleted; no path outside `.` was read. All claims about runtime results are reconciliations of the artifacts' own recorded text, not re-executions.

| # | File | Lines read |
|---|---|---|
| 1 | `STAGE1_REPORT.md` | 1–92 |
| 2 | `STAGE1_VERDICT.json` | 1–301 |
| 3 | `w4_cwc_siliquant/CWCSiliQuantCert.lean` | 1–2,075 (chunks 1–400, 400–849, 850–1,299, 1,300–1,699, 1,700–2,075) |
| 4 | `w4_cwc_siliquant/VerifyAxioms.lean` | 1–165 |
| 5 | `w4_cwc_siliquant/W4_DEVIN_RECEIPT.md` | 1–81 |
| 6 | `w4_cwc_siliquant/lake-manifest.json` | 1–6 |
| 7 | `w4_cwc_siliquant/lakefile.toml` | 1–8 |
| 8 | `w4_cwc_siliquant/lean-toolchain` | 1 |
| 9 | `w4_cwc_siliquant/test_w4_cwc_siliquant.py` | 1–123 |
| 10 | `w4_cwc_siliquant/w4_cwc_siliquant.py` | 1–356 |
| 11 | `w4_cwc_siliquant/w4_results.json` | 1–436 |
| 12 | `w5_f4_holosphere/F4OctonionCert.lean` | 1–2,506 (chunks 1–450, 450–899, 900–1,349, 1,350–1,799, 1,800–2,129, 2,130–2,153, 2,154–2,177, 2,178–2,328, 2,348–2,506; pinpoint reads 1,000–1,017, 1,850–1,865, 1,990–1,999, 2,114–2,123, 2,298–2,307) |
| 13 | `w5_f4_holosphere/VerifyAxioms.lean` | 1–170 |
| 14 | `w5_f4_holosphere/W5_DEVIN_RECEIPT.md` | 1–39 |
| 15 | `w5_f4_holosphere/lake-manifest.json` | 1–6 |
| 16 | `w5_f4_holosphere/lakefile.toml` | 1–6 |
| 17 | `w5_f4_holosphere/lean-toolchain` | 1 |
| 18 | `w5_f4_holosphere/test_w5_f4_holosphere.py` | 1–121 |
| 19 | `w5_f4_holosphere/w5_f4_holosphere.py` | 1–627 |
| 20 | `w5_f4_holosphere/w5_results.json` | 1–867 |
| 21 | `w6_ssm_lambda0/SSMLambda0Cert.lean` | 1–842 (chunks 1–500, 500–842) |
| 22 | `w6_ssm_lambda0/VerifyAxioms.lean` | 1–103 |
| 23 | `w6_ssm_lambda0/W6_DEVIN_RECEIPT.md` | 1–62 |
| 24 | `w6_ssm_lambda0/lake-manifest.json` | 1–6 |
| 25 | `w6_ssm_lambda0/lakefile.toml` | 1–6 |
| 26 | `w6_ssm_lambda0/lean-toolchain` | 1 |
| 27 | `w6_ssm_lambda0/test_w6_ssm_lambda0.py` | 1–123 |
| 28 | `w6_ssm_lambda0/w6_results.json` | 1–408 |
| 29 | `w6_ssm_lambda0/w6_ssm_lambda0.py` | 1–454 |

## 2. Findings

**P0: None.**

**P1: None.**

**P2 (2 findings, non-blocking hygiene):**

- **P2-1** — `w5_f4_holosphere/F4OctonionCert.lean:1016` (plus `:1859–1860` and further occurrences immediately before `J6_r4_2`, `sumShort6_identity`, `quadratic4_coefficients`, `quartic4_coefficients`, `planeThrough4_coefficients` ~`:2296–2297`): the file contains multiple `set_option maxRecDepth … in` / `set_option maxHeartbeats … in` commands, so the "zero banned constructs" invariant is not literally true if `set_option` is counted as banned. These are elaboration resource limits only — they add no axioms and do not bypass the kernel (`cert_sound`/`rcert_sound` remain reflective kernel checks, and the `VerifyAxioms.lean` `[]` audit is unaffected). Fix: either drop the options or scope the hygiene claim to exclude resource-limit options.
- **P2-2** — `w4_cwc_siliquant/CWCSiliQuantCert.lean:8`: `set_option maxRecDepth 20000`. Same rationale as P2-1: benign elaboration knob, no soundness impact, but present in the certificate file.

No `import`, `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `noncomputable`, `implemented_by`, `macro`, `syntax`, or `elab` appears in any of the three certificate files (only `VerifyAxioms.lean` files import their cert module, which is the intended audit pattern). `decide` is used in places (e.g. W4 `signs6OneFlip_below8`, W5 `oct_nonassoc_witness`, W6 `unreset_not_perm_invariant`/`summary_bridge_restores_chain`); `decide` is kernel-evaluated and is not in the banned list.

## 3. Verified Invariants & Cross-Artifact Reconciliation

**W4.** `VerifyAxioms.lean` has exactly 162 `#print axioms` lines (3–165), matching the claimed 162. Lean theorem statements are non-vacuous: `binaryIdentity`/`weightSix` carry the needed length/weight hypotheses; `liftCrossEight` derives `d_E^2 ≥ 8` from `d_H ≥ 8` via `weightSix`+`liftCrossGeHamming`; `evenParityPacking32` bounds any separated even-parity sign list by `|evenSign6Enum| = 32`; Johnson chain (`mul4/5/6_le_*` → `johnson23_of_degree5`, `johnson88_of_degree22`, `johnson92_of_degree23`, `colDegree5_saturated23` with `253-23*10=23`, `22-4*5=2`, `cliqueCover_extension88` = `23+65=88`, `johnson88_conditional_extension`) and the universal `Int^6` decoder (`optEvenSign6_even`/`optEvenSign6_optimal`) and `flat24_hadamard_ceiling` (`4·dot² ≤ (24c²)·6`) are all stated over general inputs. Python/JSON/receipt/report agree exactly: M=76, all degrees 19, 2,850 pairs, even lift 2,432 @ d²=8, full lift 4,864 @ d²=4, 0/50 decoder mismatches, 6/6 R5 codes, 1,024 blocks/regime, all 24 benchmark table values match to printed precision (e.g. 2.6360 vs 2.6359805…, −0.2398 dB vs −0.239756…, cos² 0.4214 vs 0.4213964…, 0.6375 vs 0.6375393…, ceiling 1/4 = 1.2494 dB vs 1.2493874…), bit budgets 12/13/24 + 64. PARTIAL verdict and SOP-22b incompatibility boundary honestly stated. Test counts: 10 W4 tests.

**W5.** `VerifyAxioms.lean` has exactly 168 `#print axioms` lines (3–170). Reflective kernel is sound by construction: `evalPoly_*` soundness lemmas feed `cert_sound`/`rcert_sound`, and every headline identity (`quat_assoc`, `oct_left_alt`, `oct_right_alt`, `oct_norm_mul`, `oct_jacobi_defect` = −12 e7, `oct_right_nucleus_scalar`, `oct_left_endo_scalar`, `j3_diag_offdiag_jordan_zero`, `j4_jordanator_24/42` = ∓2 e6 scaled, `j4_not_jordan`, the coefficient-elimination theorems, antipodal odd-vanishing, `s3_j3o0_det3_invariant_odd_separates`, `s3_j3o0_even_deg2_deg4_isotropic`, `f4_general_quartic_isotropic`) is stated over universally quantified variables with the invariance hypotheses actually consumed. Python/JSON/receipt/report agree: commutant ranks 12/63 → dims 4/1, 30/30 J3 pairs, Jacobi −12, J4 ±1/2 e6, group orders 1152/384/6/12, all four Molien series `[0,1,0,1,0,2,0,3]` / `[0,1,0,2,0,3,0,5]` / `[0,1,1,1,1,2,1,2]` / `[0,1,0,1,0,2,0,2]`, Hessian rank 0/3 zero modes with eigenvalues −2×3 / +2×3 and rank 3 at (1,2,3,5), accuracy spectra `[1/3×5,1]`, `[1/2×3,1×3]`, `[1/2,1/2,1,1,1,1]`, `[1/2×5,1]`, exact `feature_std = 0.0` in every chance cell, and `null_changed` sums to 50+54+43+39+44+41+49+42 = **362** over 8×72 = 576 trials, matching the 362/576 claim. 6/6 R5 codes; honest boundaries (diagonal×arbitrary vs full 27D; synthetic orbit regression) stated. 9 W5 tests.

**W6.** `VerifyAxioms.lean` has exactly 101 `#print axioms` lines (3–103). All headline theorems present and non-vacuous: `runCorpus_zero_last`, `zero_cross_talk_perturbation`, `runCorpusVec_zero_last`, `vec_zero_cross_talk` (no spectral-radius hypothesis anywhere), `two/three_hop_correction`, `explosive_leakage_two_pow` (2^m ≠ 0 at λ=1 vs 0 at λ=0), `concrete_leakage_witness` (4096 vs 0 at m=12), `cleanSum_perm` over inductive `ListPerm`, `canonical_top_k_prefix_invariance` vs `unreset_not_perm_invariant`, `reset_kills_cross_doc_chain`, `bridgeNote_correct`, `summary_bridge_restores_chain`. Python/JSON/receipt/report agree: oracle residuals all "0", 24 BM25 permutations with IDs [2,4], 12 explosive distractors, chain erasure 0 vs bundle delta 1; benchmark cells 480 trials each — single-doc table (282/114/478/480/480; 291/114/452/480/480; 120/67/437/480/480; 104/68/135/480/480; 38/32/370/480/480; 60/29/60/480/480) and two-hop (K16: 41/41/49/480, norm 54.12; K64: 34/34/29/480, norm 18,059.55; bridge 480/480 norm 1.51) all match; drifts 0.0 vs 0.873/13.362/2.959/5,873.97/6,616.99 match; 480/480 null reads under inter-doc reset; 6/6 R5 codes. 9 W6 tests.

**Axiom/Hygiene/Parity.** Theorem counts 162 + 168 + 101 = 431, matching each `VerifyAxioms.lean` one-to-one (no missing/extra/duplicate names observed; no `lemma`/`example`/`private` or Prop-valued `def` proof smuggling in the audited lists). All three `lean-toolchain` = `leanprover/lean4:v4.36.0`; all three `lake-manifest.json` have `"packages": []`; `lakefile.toml`s declare only the two local libs. All 6 Python files use seeded `random.Random(...)`, no bare `assert`, no host-path literals (output paths derive from `__file__`), and R5 negative controls total 6+6+6 = 18, all fail-closed with expected codes. All headline numbers reconcile across `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, the three receipts, and the three results JSONs (including the three recorded SHA-256 hashes).

```
VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=2
```
~~~~

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
I hit the tool-iteration cap mid-audit. Here is the report on what I actually read and verified, with findings I can defend from the text I inspected.

---

## 1. Files and exact line ranges read

Static-only inspection. **No `lake build`, no `leanchecker`, no Python/`unittest` execution was performed by me**; the only process invocations were read-only directory listings (`find`, `wc`). Axiom sets, SHA-256 equality, RSS, and "RC=0" claims are therefore **unverified** by me and are treated below as self-reported.

| File | Lines read |
|---|---|
| `STAGE1_REPORT.md` | 1–92 (all) |
| `STAGE1_VERDICT.json` | 1–301 (all) |
| `w4_cwc_siliquant/CWCSiliQuantCert.lean` | 1–420, 421–840, 841–1260, 1261–1680, 1681–2075 (all 2075) |
| `w4_cwc_siliquant/VerifyAxioms.lean` | 1–165 (all) |
| `w4_cwc_siliquant/w4_cwc_siliquant.py` | 1–356 (all) |
| `w4_cwc_siliquant/test_w4_cwc_siliquant.py` | 1–123 (all) |
| `w4_cwc_siliquant/w4_results.json` | 1–436 (all) |
| `w4_cwc_siliquant/W4_DEVIN_RECEIPT.md` | 1–81 (all) |
| `w4_cwc_siliquant/{lakefile.toml, lake-manifest.json, lean-toolchain}` | 1–8, 1–6, 1 |
| `w5_f4_holosphere/F4OctonionCert.lean` | 1–260, 261–520, 521–780, 781–1040, 1041–1300, 1301–1560, 1561–1840, 1841–1960, 1961–2080, 2081–2140, 2141–2180, 2181–2250, 2249–2278, 2279–2303, 2303–2382, 2386–2506 (all 2506; several ~8 KB+ single-line certificate terms at 1823, 1866, 1876, 2083–2247 were **reader-truncated mid-line** — their statements are fully read and the whole file was keyword-scanned for banned tokens) |
| `w5_f4_holosphere/VerifyAxioms.lean` | 1–170 (all) |
| `w5_f4_holosphere/w5_f4_holosphere.py` | 1–330, 331–627 (all) |
| `w5_f4_holosphere/test_w5_f4_holosphere.py` | 1–121 (all) |
| `w5_f4_holosphere/w5_results.json` | 1–300, 301–600, 601–867 (all) |
| `w5_f4_holosphere/W5_DEVIN_RECEIPT.md` | 1–39 (all) |
| `w5_f4_holosphere/{lakefile.toml, lake-manifest.json, lean-toolchain}` | 1–6, 1–6, 1 |
| `w6_ssm_lambda0/SSMLambda0Cert.lean` | 1–420, 421–842 (all 842) |
| `w6_ssm_lambda0/VerifyAxioms.lean` | 1–103 (all) |
| `w6_ssm_lambda0/w6_ssm_lambda0.py` | 1–240, 240–454 (all) |
| `w6_ssm_lambda0/test_w6_ssm_lambda0.py` | 1–123 (all) |
| `w6_ssm_lambda0/w6_results.json` | 1–240, 240–408 (all) |
| `w6_ssm_lambda0/W6_DEVIN_RECEIPT.md` | 1–62 (all) |
| `w6_ssm_lambda0/{lakefile.toml, lake-manifest.json, lean-toolchain}` | 1–6, 1–6, 1 |

All 29 files touched; the three `.lean` certificates and all six Python sources were read end-to-end.

---

## 2. Findings

### P0 — none found

I found no vacuous headline theorem, no contradictory hypothesis set, no oracle smuggling (no theorem assumes its own conclusion; `cert_sound`/`rcert_sound` take a *normal-form equality* proved by kernel `rfl`, which is sound reflection, not an axiom), and no false arithmetic in the statements I could check by hand:
`J6(2,2,0,0) = −128`, `J6(4,3,0,0) = −3600`, `det3(2,−1) = 2`, `16 ≠ 4` for `p4`, `2¹² = 4096`, `253−230 = 23`, `22−20 = 2`, `jordanator` scaling ×4 → `−2e₆` ↔ `−½e₆`, `Jacobi(e₂,e₁,e₄) = −12e₇` (re-derived independently from the Fano table), and `12J6 = 4Σ_short(r·x)⁶ − 9p₂³` (re-derived). Decoder optimality and the `4`/`8` lift distances are correct mathematics.

### P1 — 1 finding

**P1-1. `A(24,8,6) ≤ 88` is only conditional; the "full dichotomy" wording hides an unproven branch.**
`w4_cwc_siliquant/CWCSiliQuantCert.lean:1982–2005` (`johnson88_conditional_extension`) assumes
`hbranch : colDegree rows j ≤ 22 ∨ (colDegree rows j = 23 ∧ (filterB (fun r => !(r j)) rows).length ≤ 65)`.
The branch hypothesis `ext ≤ 65` is exactly the hard combinatorial content; nothing in the file derives it, and `cliqueCover_extension88` (`:1027–1034`) likewise takes `cliques.length ≤ 65` as a hypothesis with no producer. The only unconditional bound is `A(24,8,6) ≤ 92` (`johnson92_of_degree23`, `:1757–1765`) and `M ≤ 88` under `max_deg ≤ 22` (`johnson88_of_degree22`, `:1767–1775`). The residual case (max degree 23 with `ext ≥ 66`) is not covered.
Yet `STAGE1_REPORT.md:26` states the file proves "…`cliqueCover_extension88`: `23 + ext <= 88`, and **full dichotomy** (`johnson88_conditional_extension`)", and the track title (`STAGE1_REPORT.md:14`, `STAGE1_VERDICT.json:34`) is "Constant-Weight A(24,8,6) <= 88". A disjunction whose second disjunct carries an extra unproven hypothesis is not a dichotomy. `STAGE1_VERDICT.json:92–95` lists only benchmark boundaries for W4, so this dependency is disclosed nowhere outside the Lean signature.
*Fix:* reword to "conditional extension bound (hypothesis `ext ≤ 65`, not derived)" and add it to W4 `honest_boundaries`; or supply the missing counting argument for `ext ≤ 65`.

### P2 — 5 findings

**P2-1. Banned construct `set_option` present 13× in the W5 certificate.**
`w5_f4_holosphere/F4OctonionCert.lean:1017, 1818–1819, 1860–1861, 1868–1869, 1902–1903, 2044–2045, 2296–2297` (`set_option maxRecDepth 4096/8192`, `set_option maxHeartbeats 4000000/8000000 in`). The audit criterion is zero occurrences. These are elaboration resource limits only and cannot make an unsound proof pass (kernel `rfl` still demands definitional equality), so severity is polish, not soundness. Zero `import`, `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `noncomputable`, `implemented_by`, `macro`, `syntax`, `elab` were found in any of the three certificates (W4's `set_option maxRecDepth 20000` at `CWCSiliQuantCert.lean:9` is outside the W4 ban list but is file-global, not scoped).

**P2-2. Enforced-success benchmarks: reported accuracies are `require`d, so the JSON cannot express a failure.**
`w5_f4_holosphere/w5_f4_holosphere.py:584–586` requires
`(v == 0) == (d < cutoff)` and `h == (len(test)//classes if d < cutoff else len(test))`;
`w6_ssm_lambda0/w6_ssm_lambda0.py:413–426` requires `clean["correct"] == n`, `clean == perm`, `null_reads == n`, `bridge == n`.
Consequently `w5_results.json:210–218` `["1/3",…,"1"]` and the 480/480 cells in `w6_results.json` are structurally forced (single-note λ=0 replay of the answer-bearing note is exact by construction, `w6_ssm_lambda0.py:322–323`), not independent measurements. The runs would fail loudly on violation, so this is a transparency/reporting weakness, not a correctness defect. *Fix:* report them as "predicted-and-asserted", or add a negative perturbation that must degrade the cell.

**P2-3. Silent numeric fallback makes the pinned results hash interpreter-version dependent.**
`w4_cwc_siliquant/w4_cwc_siliquant.py:204` `fast_dot = getattr(math, "sumprod", dot)`. `math.sumprod` accumulates with extended precision, so on a pre-3.12 interpreter the file silently switches summation and the metrics (hence `results_sha256` `7af0dbc3…`, `STAGE1_VERDICT.json:55`) change in the low bits. *Fix:* pin one summation routine or assert `hasattr(math, "sumprod")`.

**P2-4. Cross-artifact RSS mismatch for W4.**
`w4_cwc_siliquant/W4_DEVIN_RECEIPT.md:58` reports "22,420 KiB (21.9 MiB)"; `STAGE1_REPORT.md:14` and `STAGE1_VERDICT.json:16,60` report `22.1 MiB`. 22,420 KiB = 21.89 MiB, so the stage-level number matches neither the KiB figure nor its own rounding. (W5 20.0 MiB and W6 17.2 MiB are consistent with their receipts.)

**P2-5. Stage report table is a silent subset for W6.**
`STAGE1_REPORT.md:84–87` lists 4 of the 6 `K × a` cells present in `W6_DEVIN_RECEIPT.md:36–43` and `w6_results.json` (the `K=4, a=1.015` → 291/114/452 and `K=16, a=0.985` → 120/67/437 cells are omitted without a "selected rows" note). Minor, but it breaks the "reconcile all numbers" requirement in the reader's direction.

---

## 3. Verified invariants & cross-artifact reconciliation

**W4 (declarations 162/162).** `^theorem` count = 162; `VerifyAxioms.lean` = 162 `#print axioms`, and the name sequence matches the declaration order **one-to-one** (spot-verified across the whole middle block 84–165 and the head 4–83). No `lemma`/`example`/`private`; Prop-valued items are definitions (`:455, 538, 952, 955, 958, 1060`), not proofs. Construction: 64 transversals + 12 `K₆∖M` supports = 76; incidence total 456 ⇒ uniform degree 19 consistent with `w4_results.json:300–332`; `2,432 = 32·76`, `4,864 = 64·76`; `2,850 = C(76,2)`; min distances 8/4 consistent. Benchmark: 8×128 = 1,024 blocks/regime; every table cell in `STAGE1_REPORT.md:33–39` and `W4_DEVIN_RECEIPT.md:30–35` matches `w4_results.json` to 4 dp; `−0.239756 dB` and `cos² = 0.42140` vs `0.63754` reconcile; `rates` 76/77/76/76/76/88 bits with 12/13/12/12/12/24 shape bits reconcile. Oracle: 50 decoder cases, `max_flat_cos2 = 1/4`, `aligned = 1`, 6/6 controls — all present and mutually consistent.

**W5 (declarations 168/168).** `^theorem` = 168; `VerifyAxioms.lean` = 168 prints in declaration order (head and tail sequences identical; tail order 2376→2500 matches prints 159→170). Reflective core is sound: `evalMon_mul`, `evalPoly_insert/add/mul/neg`, `evalRExpr_norm` are all evaluation-preserving, and `cert_sound`/`rcert_sound` consume a proved normal-form equality. Group orders 1152/384/6/12, Molien rows `[0,1,0,1,0,2,0,3]`, `[0,1,0,2,0,3,0,5]`, `[0,1,1,1,1,2,1,2]`, `[0,1,0,1,0,2,0,2]` are the correct Hilbert series for degrees (2,6,8,12)/(2,4,6,8)/(2,3)/(2,6); the test's `∏weights = |G|` check is exact. W(F4)-invariance of `J6` is established by the B4 part plus the half-turn generator (`J6_r4_2`, scale 64), and `J6_separates_orbits` pins non-isotropy. Spherical jets: `−2` (short), `+2` (long), rank 3 at `(1,2,3,5)` — I re-derived the short-root `−2` from `H = diag(0,−2,−2,−2)` and the code's tangent basis, so the `0`-vs-`−2` trap is avoided. `362/576` breaks and `42/72` raw-quartic hits reconcile exactly (50+54+43+39+44+41+49+42 = 362; hits 2+8+5+5+7+3+5+7 = 42). Honest boundaries (diagonal×arbitrary only; synthetic section-orbit regression; not a 27-variable Albert proof) are present at `STAGE1_VERDICT.json:234–237` and `W5_DEVIN_RECEIPT.md:19`.

**W6 (declarations 101/101).** `^theorem` = 101; `VerifyAxioms.lean` = 101 prints, exact one-to-one in order. The affine-monoid laws are proved without any spectral-radius assumption, and `zero_last`/`vec_zero_cross_talk` are genuinely universal in the prefix. `explosive_leakage_two_pow` and `concrete_leakage_witness` are exact (`2¹² = 4096`, `λ=0 → 0`). `summary_bridge_restores_chain`'s concrete numbers check out (first-doc states 3 and 2, second map `2h+1` ⇒ 7 vs 5; bridge reproduces 7/5; reset-between gives a null read). Python: `Fraction` oracle residuals all `0`, 24 BM25 permutations with IDs `[2,4]`, 12 explosive distractors, `chain_distinguishability 0` vs `bundle_readout_delta 1`; I re-derived the `S²[2][0] = 1` vs `0` contrast by hand. All six 480-trial cells and both two-hop cells in the receipts reconcile with `w6_results.json` (including 6616.99/5873.97, 54.12, 18 059.55, 1.51). Null reads 480/480 with 34/480 tie-rule chance are correctly labelled.

**Axiom/hygiene/cross-artifact.** `lean-toolchain` = `leanprover/lean4:v4.36.0` in all three; all three `lake-manifest.json` have `"packages": []`; all three `lakefile.toml` declare both modules as targets. Totals 162+168+101 = **431** and 431 prints = 431 theorems. No bare `assert` (all `assert*` are `unittest` methods), seeded RNGs only (`Random(6429)`, `131071+seed`, `100003*seed+971`, `Random(4003)`, `Random(seed)`, `1000000*seed+…`), no `/home/` or `/Users/` literals, outputs written next to `__file__`. Negative controls: 6+6+6 = 18, each asserting the *expected* code. Zero third-party provenance markers found in the six Python files.

---

VERDICT: REVISE
COUNTS: P0=0 | P1=1 | P2=5

session_id: local-02606be2207f700236ce798ebcadc2a728cff88d1372a90eb8d05b47241c7f71
~~~~
