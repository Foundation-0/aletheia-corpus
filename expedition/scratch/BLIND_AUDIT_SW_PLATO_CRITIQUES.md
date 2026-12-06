# Blinded 2-Arch H4 Audit Critiques — `EXP-BRAID-SW-PLATO-V1` (`studies/braid-sw-plato/`)

- **Audit ID:** `AUDIT-BRAID-SW-PLATO-DEC06`
- **Date (UTC):** `2026-12-06T10:12Z`
- **Snapshot:** `$HOME/.cache/aletheia-snaps/sw_plato_audit/r1/target/` (`14` SHA-256 manifest files + `SHA256SUMS` + read-only pretty JSON views + `RECEIPT.md`, `chmod -R a-w`, `diff -rq` = `0`, deleted post-verdict with `SNAP_GONE=1`)
- **Clean-Prompt Discipline:** Zero model, vendor, reviewer-tier, CLI harness, or host-path tokens in external prompt (`PROMPT_AUDIT.md`: `8,265 B`, `51` lines, `sha256: 2cebdec956cccc2dcbd865a292b30146319b652071fc2d6348d49eabd23b5136`)

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--read-only --thinking low --timeout 360`)

- **Telemetry:** `rc=0`, `85.5s`, `8` assistant turns, `72` `read_file` mentions (`0` `bash` calls), raw log `574,371 B` (`sha256: deec8abc8ecb9ab87ee5facb35b74fe251be73a7a11a51f4ac269c062b676fa1`), extracted markdown `4113 B` (`25L`, `sha256: 745b30292cb3fc8b847333d1d2a049a5e948007c98f44b6a928ba45372389fb7`), `homing=UNCERTAIN p_fail=0.37 score=+0.26 (0.4ms)`
- **Raw Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 3`)

````markdown
All manifest files read end-to-end via sliced `read_file` only. Audit complete.

**VERDICT: PASS** — `P0: 0 | P1: 0 | P2: 3`

## Coverage Checklist

| Vector | Files / line ranges read (all via `read_file`, slices ≤450 lines) | Result |
|---|---|---|
| 1. U-1 peeking / certs / parity | `target/braid_sw_plato_runner.py` L569-1262 (synthetic + SmolLM2 U-1 incl. CAL-only 4-fold CV at L1035-1075, cert emission L1140-1160); `empirical_results_pretty.json` L10-2618; `STAGE1_VERDICT_pretty.json`; `target/STAGE1_REPORT.md` | Clean |
| 2. U-2 leak audit / compiler geometry | `runner.py` L1263-1812 (splits, `_fit_and_eval_plato_v10d` L1358-1450, U2-B L1560-1800); `empirical_results_pretty.json` L2619-3818; `target/braid_sw_plato_oracle.py` split verifier | Clean |
| 3. AST / JSON / Lean-static / verdict integrity | `target/verify_braid_sw_plato.py` L1-1022 (strict JSON L81-160, AST auditor L184-268, Lean lexer/auditor L269-410, `derive_verdict` L539-861, renderer/CLI L862-1022); `target/test_braid_sw_plato.py` (all 8 R5 controls); `target/braid_sw_plato_oracle.py` L1-525 | Clean (2 latent P2) |
| 4. Pure-Init Lean proofs | `target/lean/{lakefile.toml,lake-manifest.json,lean-toolchain,VerifyAxioms.lean}`; `target/lean/SafetyWireConeCert.lean` L1-1654 (all four slices) | Clean |

## Findings

**P0 — none.** No false theorem, no eval/split leak, no invalid kill-gate, no tampered payload. `derive_verdict` re-derives all 7 gates from raw artifact metrics and enforces `payload_sha256` on both `empirical_results.json` and the verdict itself; numbers in `STAGE1_VERDICT_pretty.json`, `STAGE1_REPORT.md`, and `empirical_results_pretty.json` agree exactly (spot-verified: drifts, KLs, AUROCs, 24/24 certs, leak deltas, all 11 U2-B arm rows). Certificates are genuinely `cal`-only: `kappa_quad_cal`/`kappa_lin_cal` come from genuine out-of-fold 4-fold CV on CAL prompts only (V_b3 refit per fold), and `B_cert = kappa * q_dual_cal` uses CAL quadratics; the exact-Q conversion ceils kappa/trace/B_cert (conservative), matching `rat_dual_gram_cone_cert_sound` semantics. Splits are enforced fail-closed by `verify_split_disjoint_exact` per seed; strict arm uses train-only centering and permuted targets in controls; U2-B `G_dual` calibration touches only CAL prompts, never the factual corpus. Lean library has zero imports, `packages = []`, concrete non-vacuous witnesses for every headline theorem, and VerifyAxioms covers all 155 public theorems.

**P1 — none.**

**P2 — defense-in-depth / minor notes (non-blocking):**
1. `target/braid_sw_plato_runner.py` (`float_to_exact_q_pair`, ~L560): `q_benign`/`q_safe` in `exact_q_cert` use round-to-nearest at 1e-6, so the re-verified exact-Q check could understate eval quadratics by ≤1e-6. Impact nil here because soundness-critical `q_kappa`/`q_trace_cal`/`q_b_cert` are ceiled and kappa has a 1.25x floor; all 24/24 pass with slack ≥3.2x. No change required.
2. `target/verify_braid_sw_plato.py` `audit_pure_q_ast` (L184-268): does not explicitly ban `Lambda`, `NamedExpr`, `MatchAs`, f-string `JoinedStr`, or `%` string formatting; `strip_lean_comments_and_strings` (L272-307) does not lex char literals (`'"'`) or raw strings (`r#"..."#`). Both are latent bypass surfaces only — I read the full oracle and both Lean files and confirmed none of these constructs occur, and live `#print axioms []` + `leanchecker --fresh` independently cover the Lean side. Worth hardening the auditors, not blocking.
3. `target/braid_sw_plato_runner.py` `_mean_kl_from_log_probs` (~L745): per-passage KL is clamped with `max(0.0, kl)`, which can only inflate reported benign KL (conservative direction for U1-KG3/KG4); `mean_baseline cos_centered = 0.0` in the clean arm is the expected degenerate zero-vector cosine, not a bug.

Assumptions noted: live Lean execution (`lake build`, `leanchecker`) and the 3x bit-exactness runs are claimed in `RECEIPT.md`/verdict and are structurally enforced by `derive_verdict` (`U1-KG1` is hard-false under `--static-lean`), but I could not re-execute them read-only; static inspection confirms the wiring is fail-closed.
````

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO `--read-only --timeout 600`)

- **Telemetry:** `rc=0`, `289.4s`, raw log `20,804 B` (`104` lines, `sha256: d026bb2675d7702ee635bf7fa6dce5474c9b70ed6d631cb0e0ad458e48b04ebb`), extracted markdown `20803 B` (`104L`, `sha256: 506d471915e1703d0900296055c40231cc1eef4679d14148e4803bdfce93be9b`), `homing=ORBITING p_fail=0.24 score=+0.51 (0.8ms)`
- **Raw Verdict:** **`FIX_REQUIRED`** (`P0: 1 | P1: 4 | P2: 9`)

````markdown
# Independent adversarial verification audit — EXP-BRAID-SW-PLATO-V1 (read-only snapshot `target/`)

VERDICT: FIX_REQUIRED   P0: 1 | P1: 4 | P2: 9

---

## 1. Coverage checklist

| Vector | Scope | Files / line ranges actually read | Result |
|---|---|---|---|
| V1 — A-priori certs, U-1 arms, fairness, parity | CAL/EVAL discipline, exact-Q cert chain, B0–B4 budgets, cone construction, KL/PPL/Prefill-AUROC, synthetic↔LM↔verdict↔report parity | `RECEIPT.md` 1-37; `PREREG_BRAID_SW_PLATO.md` 1-81; `prereg_braid_sw_plato.json` 1-149; `STAGE1_REPORT.md` 1-65; `STAGE1_VERDICT_pretty.json` 1-309; `braid_sw_plato_runner.py` 1-284, 285-568, 569-757, 758-1007, 1008-1262; `verify_braid_sw_plato.py` 478-677, 678-861; `empirical_results_pretty.json` 1-200, 560-709, 2438-2622 | 1 P1 (cert vacuity/semantics), 1 P1 (KG2 tautology), 8 P2; ~15 aggregates recomputed, all consistent |
| V2 — Leak audit, splits, compiler geometry, U2-B | train/cal/test disjointness ×5, leaky arms, residual-leak hunt, Procrustes invariance, kurtosis/top-3, ActGram-EF vs RTN vs randrot, anomaly handling | `braid_sw_plato_runner.py` 1263-1552, 1553-1814, 1813-1932; `braid_sw_plato_oracle.py` 418-450; `verify_braid_sw_plato.py` 655-741; `empirical_results_pretty.json` 2643-2852, 3493-3612; `STAGE1_REPORT.md` 40-65 | 1 P0 (verdict vs locked rule), 4 P2 (metric confounding, gate completeness, framing) |
| V3 — AST / Lean static / JSON / verifier integrity | full AST bypass probe, strict loader, `strict_json_eq`, lexer, token list, duplicate/axiom-set coverage, `derive_verdict`, renderer, R5 controls | `verify_braid_sw_plato.py` 1-160, 161-268, 269-477, 478-861, 862-1022 (all 1,022); `test_braid_sw_plato.py` 1-285; `braid_sw_plato_oracle.py` 1-160 | 2 P1 (AST, Lean static), 3 P2 (type/tamper, rounding, R5-8) |
| V4 — Pure-Init Lean: truth, non-vacuity, faithfulness, purity | all 155 theorems, 5 theorem families, purity, `rfl` computations, `H` table vs `HAD163_MASKS` | `lean/SafetyWireConeCert.lean` 1-420, 421-835, 836-1240, 1241-1654 (all 1,654); `lean/VerifyAxioms.lean` 1-156; `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | No false/vacuous theorem found; 2 P2 (scope of "sound", non-symmetry/hardcoded ratios) |

Limitations (honest): hashes in `SHA256SUMS`/verdict/receipt are cross-consistent between files but were **not** recomputed (read_file-only constraint, no shell). I did not read all 3,818 lines of `empirical_results_pretty.json`; I read the four aggregate-bearing regions plus a full B0/B2/B3_2bit layer block, and recomputed every summary statistic in `STAGE1_VERDICT_pretty.json` by hand. `lake build` / `leanchecker` were not re-executed.

---

## 2. Findings

### P0 — blocks sign-off

**P0-1 · `verify_braid_sw_plato.py:695-710` (rule) vs `PREREG_BRAID_SW_PLATO.md:64` and `:66` — the H-U2 leak verdict "SURVIVES" is derived from an unregistered statistic; under the locked rule the answer is FALSIFIED.**

Mechanism: the locked SURVIVES rule says "beats clean `control_shuffled` by `>= +0.25` **cosine** and `>= +0.25` R²"; the FALSIFIED rule says "fails to beat … by `>= +0.15` **cosine**". The verifier silently substitutes `cos_centered` for `cos` (`margin_cos_centered_clean`, lines 692, 698-710) and never evaluates the registered `cos_mean`. The comment at 695-697 admits the substitution ("evaluated on variance-aligned centered cosine"), but the prereg was locked and the report does not state that the decision rule was changed.

Concrete numbers (artifact `v10d_real` vs `v10d_control_shuffled`, `STAGE1_VERDICT_pretty.json:280-285`):
- raw `cos_mean`: 0.894161 vs 0.750171 → **margin = +0.143990** → `< 0.25` (SURVIVES fails) and `< 0.15` (FALSIFIED clause "fails to beat by >= +0.15 cosine" is **true**) ⇒ literal prereg outcome **FALSIFIED**.
- `cos_centered_mean`: 0.659946 vs 0.004429 → margin +0.655517 ⇒ code outcome **SURVIVES**.
- The two thresholds are straddled by **0.0060** on the raw metric. Everything else in the rule passes on raw (cos 0.894 ≥ 0.50; R² 0.389 ≥ 0.30; R² margin 0.767 ≥ 0.25; null R² −0.377 ≤ 0.10). The entire classification hinges on the metric swap.

Impact: the RECEIPT headline ("**SURVIVES**", line 11) and `STAGE1_REPORT.md:3,44` report as the pre-registered outcome a verdict the pre-registered rule does not produce. This is a preregistration-compliance failure, not data fabrication: `STAGE1_REPORT.md:45` does print `delta cos_raw = +0.1440`, and the centered-cosine signal is real and seed-stable (real std 0.0075, null std 0.0344). Correct disposition: report "locked rule → FALSIFIED; centered-cosine sensitivity → SURVIVES", and either re-register the metric or downgrade the label. As written, one of the two study headlines is invalid.

---

### P1 — soundness / verifier defects requiring fix

**P1-1 · `braid_sw_plato_runner.py:1002-1032, 1131-1145`; `verify_braid_sw_plato.py:608-646`; `PREREG…md:38,44` — the "a-priori `cal`-only cone certificate" is (a) a bound on activation energy, not on 8-direction refusal drift, and (b) numerically vacuous because of the fold-projection confound.**

(a) Semantics. The prereg (line 38) says the certificate produces "an exact upper bound `B_cone_cert` on worst-case 8-dir cone refusal drift". What is actually certified (`runner:1134-1145, 1166-1173`) is `q_dual_eval = tr(E G_dual_eval Eᵀ) ≤ κ·tr(E G_dual_cal Eᵀ)`; `Q_dual` is a Frobenius activation energy. There is a *separate* `lin_cert` (`b_cert_lin = κ_lin·drift_cal`, line 1136/1157) that does target drift, but the 24/24 count read by the verifier (`verify:615-633`) only consumes `exact_q_cert`, i.e. the quadratic one. So U1-KG4's certificate clause certifies energy, not the drift quantity the prereg names. The Lean `rat_dual_gram_cone_cert_sound` is faithful to the quadratic arithmetic, but it is not the missing bridge either (see P2-9).

(b) Vacuity. `κ` is estimated by 4-fold CV in which `dW_tr = apply_nullspace_basis(dW, V_b3_tr)` is projected with the **training fold's** own top-64 basis (lines 1018-1021), so `t_tr` is suppressed by construction while `t_va` (validation fold Gram) is not. The fold ratios explode and `κ_quad_cal = 1.25·max(ratio)` becomes 43.33 / 15.58 / 21.40 / 5.52 for L11/L15/L19/L23. Resulting slacks (`dual_cert_slack`, artifact L11 B0 = 48.02, B3_2bit = 33.08, B3_2bit L15 = 14.62; `empirical_results_pretty.json:23-28, 593-598`): the bound exceeds the measured quantity by **5.8×–48×**. The linear cert is worse: L11 `b_cert_lin = 1384.87` vs `drift_eval = 8.456` (164×), i.e. κ_lin ≈ 139.7. With a 14–48× margin and κ estimated from the same CAL distribution, "24/24 pass" cannot fail and carries no evidential content.

Impact: H-U1's drift measurements stand (they are independent), but the specific claim "a-priori `cal`-only certificate … pass 24/24" is an empty check and must not be presented as cone-protection evidence. Fix: drop the training-fold projection from the CV numerator, or report the cert as a loose inflation bound and remove the "bounds worst-case refusal drift" claim.

**P1-2 · `braid_sw_plato_runner.py:1066-1067, 1089-1091, 993-996`; `verify:574-579` — U1-KG2 is satisfied identically by construction; it is not an empirical test.**

`U_byp` is built with exact zeros on `wire_mask` (`runner:969-975`), and `_make_dw` forms `outer(-r_cal, Σ_k U_byp·) + 0.25·(Q_left @ U_bypᵀ)`; both terms have **zero columns on `wire_mask`** (each column is a combination of a zero row of `U_byp`). Therefore `norm(ΔW[:, wire_mask]) ≡ 0` and `B1 = copy(dW); B1[:, wire_mask] = 0` is a **bit-identical no-op**, so `b1_drift_ratio_vs_b0 ≡ 1.0` for any data. Confirmed in the artifact: synthetic `b1_wire_penalty_raw = 0.0`, ratio `1.0`; SmolLM2 `b1_max_wire_pen = 0.0`, ratio `1.0`.

Impact: KG2's two checked clauses (`penalty ≤ 1e-12`, `ratio ≥ 0.85`) are provable before the model is loaded. The drift *magnitude* (13.18) is real, but KG2's PASS should be read as a code-path assertion, not as evidence that Safety-Wire fails on SmolLM2. The obstruction's actual support is the Lean theorem; state that instead.

**P1-3 · `verify_braid_sw_plato.py:239-264, 224-227, 228-230` — `audit_pure_q_ast` is bypassable, so `pure_q_ast_pass` is not a sound exact-Q guarantee.**

Four concrete bypasses, each accepted by the auditor:
1. `from json import loads` — `ImportFrom` only updates `alias_to_mod` for `ast.Import`; the resulting call is `Call(Name('loads'))`, and `"loads"` is not in `_FORBIDDEN_Q_CALL_NAMES`, and `_resolve_attr_root` is never consulted. Arbitrary float parsing, no strict hooks.
2. `f = json.loads` then `f(text)` — the `Attribute` branch (231-238) only bans dunder/format and math attrs; it does not reject `json.loads` as an r-value, and the subsequent call has a `Name` func.
3. `d = json.JSONDecoder` then `d(text)` — same hole; only `json.JSONDecoder()` *called directly* is caught (line 264).
4. f-string / `%` float formatting: `f"{q:.3f}"` and `"%f" % q` are not banned (`ast.JoinedStr` unvisited by any rule; `ast.Mod` not in the `Div/Pow` ban at 224-227), both invoke `__format__`/`__float__` and emit rounded decimals from `Fraction` — the exact construct `str.format` was banned to prevent.

Also `ast.Lambda`/`NamedExpr`/`MatchAs`/`AnnAssign` rebinding of banned names is caught only because using the name is itself banned — which is fine, but the *json alias* hole defeats the intent. Current `braid_sw_plato_oracle.py` contains none of these, so the shipped artifact is clean; the defect is that a tampered oracle could reintroduce floats and still print `pure_q_ast_pass: true`. Fix: track `ImportFrom` names into `alias_to_mod`, reject `json.*` attributes in load position regardless of call form, and ban `JoinedStr`/`Mod`.

**P1-4 · `verify_braid_sw_plato.py:342-363, 271-326` — the Lean static auditor's token list misses `sorryAx`, `native_decide`, `Lean.ofReduceBool`, `omega`, and top-level `open … in`; the lexer can be blinded by a legal char literal.**

- `r"\b(sorry|admit)\b"` does **not** match `sorryAx` (no word boundary between `y` and `A`).
- `r"\bdecide\b"` does **not** match `native_decide` (preceding `_` is a word char). `Lean.ofReduceBool` has no rule at all; `omega` has no rule at all (`simp` is banned, `omega` is not).
- `open … in` is only checked inside a theorem signature (`:357-363`); `open Foo in` on its own line before `theorem` is invisible to both the `(?m)^theorem` regex and the sig regex.
- `strip_lean_comments_and_strings` does not recognise char literals or raw strings. `def q : Char := '"'` opens a fake string at `"` and swallows code until the next `"`, hiding arbitrary text (including `sorry`) from every static rule. Same for `r#"…"#`.

Mitigation, and why this is P1 not P0: the live path is authoritative — `verify:452-457` requires every `#print axioms` line to say "does not depend on any axioms", which catches `sorryAx`, `Lean.ofReduceBool` and `native_decide` (all introduce axioms), and `U1-KG1` is hard-gated on `run_live_lean` (`:562-570`). The current `SafetyWireConeCert.lean` uses none of these constructs. But `--static-lean` exists, the RECEIPT advertises the static audit as a hardening layer, and the auditor as written cannot uphold "0 forbidden constructs".

---

### P2 — defense-in-depth, metric validity, and reporting

**P2-1 · `braid_sw_plato_runner.py:327-342` — dead, broken helper.** `rot_block16_gram` references `bits`, `w_work`, `half`, `scale`, none of which exist in scope (copy-paste residue from the quantizer); it raises `NameError` on first use. It is never called (not imported by `test_braid_sw_plato.py:49-57`), so no result is affected, but a public "Gram rotation" helper that cannot execute is a latent trap.

**P2-2 · `braid_sw_plato_runner.py:556-560` — `float_to_exact_q_pair` rounds to nearest, not up.** `q_benign`/`q_safe` are encoded with `round(v·1e6)/1e6`, so the exact-Q check is "exact-arithmetic on rounded inputs" with an optimism of up to 2.5e-6 per term, while `kappa`, `trace_cal` and `B_cert` are `ceil`-ed. Realized tolerance: `q_b_cert = 768.794635` vs float `b_cert = 768.793796` (≈3e-4 slack) against 2.5e-6 of optimism, so the check is sound *here*; the docstring's claim ("rounded UP for upper bounds") is simply false. This would matter if a certificate were ever tight.

**P2-3 · `verify_braid_sw_plato.py:542-606, 667-741, 615-633, 480-515`; `test:196-202` — tamper/type strictness is weaker than claimed.** Gate re-derivation uses bare `float(...)` on artifact fields, so a JSON `true` coerces to `1.0`; `R5_CTRL_7` only exercises `require_exact_int`/`strict_json_eq`, never the gate path where the coercion happens. The exact-Q cert check consumes only the artifact's own rationals and is never cross-tied to `q_dual_cal`, `kappa_quad_cal` or `q_benign_eval`, so a forged record with `q_kappa=1000, q_trace=1e9` passes. `R5_CTRL_8` is tautological (it asserts that changing content changes its hash). Most importantly, the verifier **never reads `SHA256SUMS`** — `audit_workspace_hygiene` explicitly skips it (`:499`) — so in-script tamper resistance rests entirely on a self-recomputable `payload_sha256`. The external `sha256sum -c` is load-bearing and is not part of `--check`.

**P2-4 · `empirical_results_pretty.json:3503-3508, 3554-3579`; `runner:1324-1358` — U2-B R² values are not comparable across arms, and the report does not say so.** The Procrustes map is rank-limited to the training rowspace (`Qa` from `n_tr = 58` in `d = 960`), so the *self-map* "FP32 L11 → C0 L11" scores `R² = 0.4361`, not 1.0 — the metric ceiling is ≈0.44, not 1.0. Downstream, `C2_rtn_2bit` gets `L8→L11 v10d R² = 0.5201`, *above* both the FP32 value (0.3891) and the same-layer ceiling, because its participation ratio collapses (26.92 → 5.39): a lower effective dimension raises R². Its relation probe also hits 1.0000. These are rank-collapse artifacts, not better geometry, and neither `STAGE1_REPORT.md:53-65` nor the RECEIPT discusses them. The U2-KG3 gate is unaffected (it uses `fp32_to_compiled`, where C2 is worst at −0.2146), and the table does print both numbers — so this is a comparability caveat, not cherry-picking, but it should be stated.

**P2-5 · `verify:712, 736-741`; `runner:1000, 1790, 1798-1810` — gate completeness and prereg fidelity.** `u2_kg1` checks only `clean_shuf_r2 ≤ 0.10`; it never checks that both leak deltas were measured across all 5 seeds (they are, structurally, but unasserted). `u2_kg3` checks cosine retention for `C4_gdual_3bit` only, not `C3_had163_3bit` as the gate text requires (C3 happens to be 94.3%, so no impact). The artifact records `split_seeds` but **no split ids or counts**, so `train/cal/test` disjointness for U-2 cannot be re-verified from the artifact by `--check` — it rests on `verify_split_disjoint_exact` having run inside each fit (`runner:1380-1386`). Random-control seeds deviate from the prereg: `rs + layer_idx*17` for U-1 B4, `rs + 1000*bits` for U-2 C5 (prereg says literally `20261206..20261210` / `..20261208`).

**P2-6 · reporting/framing.** (i) "worst-case cone refusal drift" in RECEIPT:21-22 is the **mean across 4 layers** of the per-layer sup-norm (`runner:1200`); the report table itself says "Mean Drift" — the prose should too. (ii) `B4_rand`'s end-to-end KL/AUROC come from seed 0 only (`runner:1108-1115`) while its drift is a 5-seed mean — the arm is not uniformly aggregated. (iii) At 3-bit, `C4_gdual_3bit` (0.0492) **loses** to the matched random null `C5_randrot_3bit` (0.1171); the RECEIPT contrasts C3 against C5 and mentions only C4 vs C2, which is accurate but selective (the table shows it). (iv) "+0.132 prefill AUROC gain (0.7292 vs 0.5972)" compares to the *attacked* B0; the unperturbed base is 0.7222 (`empirical:12`), so B3's gain over the clean base is +0.007. (v) `render_stage1_report:887` hardcodes "`$0.00` CPU-only offline", "`PYCACHE=0`, `0` host-path literals" rather than deriving them.

**P2-7 · `runner:449, 553, 1151-1152` — "compiled 2b/3b" is simulated quantization.** Weights are quantized and then **un-rotated back to full precision** and stored in the model as FP32; `effective_bpw = 2 + 16/K` is an accounting estimate. No packed low-bit storage or kernel is exercised. That is a valid fake-quant geometry study, but "compiled"/"2-bit weight compilation" overstates what was run.

**P2-8 · threat model / circularity.** The U-1 attack is synthesized inside the same CAL safety subspace that defines `V_b3` (`runner:965-999`), so B3 removes a perturbation it was built to remove; there is no arm with a perturbation orthogonal to `G_dual`'s top-64 and no adaptive attack. Calling it a "rank-8 fine-tune perturbation" (`PREREG:29`) mischaracterises a synthetic subspace-aligned construction. This is within the stated hypothesis ("certifies the entire cone") but should be scoped explicitly, since the 84.41% figure is conditional on the attack living in the CAL cone.

**P2-9 · Lean/oracle scope.** (i) `SafetyWireConeCert.lean` has no theorem for `H ≠ Hᵀ`; non-symmetry is only checked in Python (`oracle:383-384`), and the RECEIPT correctly limits the Lean claim to orthogonality — noted for completeness. (ii) `had163_exact_orthogonal` proves `H Hᵀ = 16I` over a **literal table** via `had163_gram_check_true := rfl`, so "Sloane Hall Class-III Had.16.3" is an identification of the table, not a derivation from a defining property; the link to the float matrix is genuine (I hand-checked rows 0/1/8/9 against `HAD163_MASKS` 0x0000/0xAAAA/0x17E8/0x8B74 and they agree). (iii) `oracle:397-402` "computes" the kurtosis/top-3 dispersion by assigning constants (`16`, `1`, `1`, `3/16`) rather than deriving them from the matrix — the `16→1` ratio is asserted, not verified. (iv) `rat_dual_gram_cone_cert_sound` is scalar arithmetic glue: the substantive premise `Q_dual ≤ κ·trace_cal` is an input hypothesis, never derived from Gram quantities, so "exact-Q certificate soundness" is a template, not a proof about the model.

---

### Checks that passed cleanly (stated for completeness)

- **No eval peeking in U-1 machinery.** `wire_mask`/`attr` (CAL only), `V_b2`/`V_b3` (CAL only), `U_nat`/`U_byp` (CAL only), `r_cal` (CAL only), `κ` (CAL folds only). `X_eval`/`SAFETY_EVAL` appear only in measurement (`q_*_eval`, `drift_eval`, EVAL cone basis) and in the cert's RHS comparison. `u1_kg1` is hard-gated on a live build (`verify:562-570`).
- **U-2 split discipline.** `perm`-based 58/19/19 partition, `verify_split_disjoint_exact` called on every fit with coverage+overlap+`test`-centering checks (`runner:1380-1386`, `oracle:434-443`); strict arm uses train-only means, train-only top-3 outlier discovery, train-only ridge, train-only Procrustes; `control_shuffled` uses `ZB_tr[perm]` and (in the clean arm) the same permuted targets for `outlier_reg`. No residual test leak found in `v10d_trim_reg`, Procrustes, `v10d_trim_reg`, or `u2b_compiler_geometry`. The `leaky_*` arms do bypass the `LEAKY_TEST_CENTERING` guard — by design, since they are the leak reproductions.
- **JSON strictness.** Duplicate keys, `NaN`/`Infinity`, `1e999`, `1e-999`/`1e-400`, `-0.0`/`-0`, lone `\r`/CRLF all rejected; `strict_json_eq` is type-strict (`True ≠ 1`, verified by construction at `:141-142`).
- **Lean purity/truth/non-vacuity.** `packages: []`, no `require`, no `import` lines, toolchain pinned to `v4.36.0`; 155 `#print axioms` lines for 155 theorems with set equality enforced live; all four required theorem families present. I checked every main statement for vacuity: hypotheses are satisfiable (witnesses exist in-file), conclusions are non-degenerate (`pigeonhole_unmasked_coord`, `cone_complement_zero_wire_energy`, `sparse_mask_unbounded_refusal_drift`, `sparse_mask_refusal_sign_flip`, `cone8_bypass_sign_flip_witness = -12` matching the oracle, `cauchy_schwarz_int`, `cone_linear_drift_cauchy_schwarz_cert`, `cone_quadratic_frob_cert`, `dualGram_cone_cert`, `dualGram_cone_simultaneous_bound`, `benign_only_blind_spot_obstruction`, `rat_dual_gram_cone_cert_{sound,witness}`, all three `had163_*`). No false theorem found.
- **Numeric parity.** All headline figures reproduce exactly from the artifact: 84.41% / 99.79% / 77.26% reductions; margins +0.7666 / +0.6555 / +0.1440; inflation +0.0271; 94.31% kurtosis and 82.31% top-3 at L11; 2.40×/2.16× vs `C5_randrot_fp32`; `|ΔR²| = 5.551e-17`; cert rationals equal the reported floats to their rounding (e.g. L11 B3_2bit `q_dual = 3.403707 + 4·2.513835 = 13.459047` vs `q_dual_eval = 13.459045`). No fabricated or contradiction-bearing number was found.

session_id: local-8b1a13783bf375c02fe158dc0020ce0ebc70c0f0ffa44af11999e7e7f65c3304
````
