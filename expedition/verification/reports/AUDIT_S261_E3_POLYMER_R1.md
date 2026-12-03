# Blinded External Audit Report — Track S261 / EXP-Q129 Arm 4B (`PolymerLean`, Round 1)

- **Target:** `track-s261-transverse-interpretability/arm4b_polymer_lean/` (`Q129-Arm3-E / E3` `PolymerLean` Pure-`Init` Lean `4.36.0` Theorem Pack)
- **Audit Round:** `R1` (Independent Blinded External Adversarial Audit, `SOP-11` / `H4` Non-Claude, strictly CPU-only / `0` GPU / `0` model weights)
- **Timestamp (UTC):** `2026-12-02T22:40:21Z`
- **Auditor Harness / Model:** `opencode` / `opencode-go/glm-5.3` (invoked via `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli opencode --model opencode-go/glm-5.3 --prompt $HOME/.cache/aletheia-snaps/e3_polymer_r1_audit/r1/prompt.md --log $HOME/.cache/aletheia-snaps/e3_polymer_r1_audit/r1/ext.log --cwd $HOME/.cache/aletheia-snaps/e3_polymer_r1_audit/r1/snap --timeout 900 --scope pure-lean`; `rc=0`, `elapsed=585.4s`, `190` JSON events: `53` steps, `63` RO tool calls, `21` text chunks, `homing=ORBITING p_fail=0.16 score=+0.67`; `prompt_sha256=20f333438d98cb5576a9450edb8c3673efd17e872bcfdc9bd2adaad0155f8d49`, `raw_log_bytes=1279134`, `raw_log_sha256=1569d5308de17963330bbf0740151cc9a0c53afb42e1070e2fa39e20618f3906`, raw extracted critique `97` lines / `24,475` B `sha256=b8a90b3e02240be63b51b857f59a610f658db48f4039deb1780d8a1a80c29337`, sanitized disk copy `$HOME/Projects/expedition/scratch/BLIND_AUDIT_S261_E3_POLYMER_R1.md` `98` lines / `24,469` B `sha256=7a18ae0aa977c9cfaafd8ec93ebda1e5aaf89652a7bec3e77ca2ae4392bbc34b`; isolated read-only snapshot `$HOME/.cache/aletheia-snaps/e3_polymer_r1_audit/r1/snap` `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt with `0` model/vendor/tier/CLI names)
- **Audit Verdict:** **`NEEDS-FIX`** (`P0: 0 | P1: 1 | P2: 8` — blinded external R1 returned `NEEDS-FIX` with `P0: 0 | P1: 1 | P2: 8`; router independently cross-checked every finding against exact target lines, verified `3x -I` bit-identical parity, live `/tmp` Lean `4.36.0` `VerifyAxioms` `393/393`, full-env `collectAxioms` `633/633`, `16/16` live kernel-pinned milestone types, isolated `/tmp` standalone gates, `aletheia audit-check`, and all `16` target SHA-256s. Zero soundness/axiom/vacuity/security `P0` defects exist; the single `P1` is a one-conjunct reflexivity tautology in `full_mask_or_full_prefix_zero_conflict` marketed symmetrically as an equivalence theorem, which is a clean, surgical fix before R2 & Wave C3 shipment.)

---

## 1. Audited Snapshot SHA-256 Manifest (`16` Files, `8,898` Lines, `0` `.lake` / `__pycache__` / ELF / Symlinks / CRLF)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `LICENSE` | 202 | 11,358 | `c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c` |
| `PREREG_Q129_ARM4B_POLYMER.md` | 47 | 6,665 | `da8c49bb671118f3eae3b9529ba43c6a9ccf720693c416f948bc02e9321c7428` |
| `README.md` | 53 | 6,927 | `2fcd0bad78ea185b2060340ad45a523155ca8e44da61463885bf5ba52216d9e6` |
| `STAGE1_REPORT.md` | 52 | 4,592 | `94ddc5e737ae3b2abb432f57b67b17745ffa2f3774e4e78e4a9196f2e2a32331` |
| `STAGE1_VERDICT.json` | 211 | 8,465 | `08f4c3cecb3a967fc8324129a7afdfbb52a720df58078dc90bbc2eec66249168` |
| `lean/PolymerLean.lean` | 9 | 434 | `a1acba8d800a6842993477a0f12bd9bfa3d6f0a51fe92004ec68c9fc6cbf00e2` |
| `lean/PolymerLean/AffineBiasCollapse.lean` | 484 | 28,106 | `9eef0a9429cbca134b916720c1bd74e26976f09d3bacd7c84b9af1bb14d3e25a` |
| `lean/PolymerLean/FieldQ.lean` | 2,052 | 93,516 | `d9971f5fa09f03dd13a59a511064cda34d3cc37d0c8009c8c6cfd49a38d43064` |
| `lean/PolymerLean/NonergodicBeliefSimplex.lean` | 649 | 34,853 | `4a552ec3789b935accb2b6a35ec44ab6eefd328bde20590d737d353097f2a7ea` |
| `lean/PolymerLean/PeriodicHarmonicQuantizationWarp.lean` | 1,349 | 85,771 | `131cd70e5470130899361c245116f9547d4b6df27925c4cabea9dc7aa7770fa3` |
| `lean/PolymerLean/PrefixAttentionBypass.lean` | 414 | 25,902 | `2de07f3b2e9584125df6b1370b08f734fff5ddc920d889023f400067cb9a4b3b` |
| `lean/VerifyAxioms.lean` | 397 | 18,455 | `2c184400d08c7f78948591fa650cc980d0b671159fbfb9759524a471eed0e070` |
| `lean/lake-manifest.json` | 6 | 143 | `0b55a9fe74311282e1c99739149160f8aee4eb684d7cc2bcad65280ab68edf64` |
| `lean/lakefile.toml` | 9 | 209 | `4bacb3e37d38394488657f04289253688e2cbcadd0b258698ae5b1e771ef8fae` |
| `lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `verify_polymer_lean.py` | 3,172 | 152,837 | `32248e7042d238b9ff593a0e39387ee17aa166da5945ac19eccb23d6c61c99c2` |
| **Source vs. Snapshot Parity** | 16 | — | `parity=True` (`16/16` exact byte parity) |

- **Sealed Parent Track Anchors (Verified Untouched):**
  - `track-s261-transverse-interpretability/PREREG_Q129.md`: `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55`
  - `track-s261-transverse-interpretability/PRIOR_ART_AND_GAP_AUDIT_Q129.md`: `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c`

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **3x Isolated Python Parity (`PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_polymer_lean.py --check --test`):**
  - **PASS (`RCs=0/0/0`)**, **BIT-IDENTICAL** stdout (`sha256: b2f12702795f0c26c70084224c5cd3dd38d5f76bd0d2b4079ae5ccec876c597a`).
  - `check`: `anchor_mode="expedition"`, `axiom_verification_mode="live_lean_isolated_tmp"`, `decls=393`, `theorems=264`, `live_audited_decls=393`, `full_env_constants=633`, `milestone_pins=16`, `r5_scientific_passed=4`, `overall_pass=true`, `payload_sha256="f15a0abbd750c7f9f3fc68ecb0907b20f3d684be135a80a647026cc755fa18d4"`.
  - `test`: `negative_tamper_controls_passed=28` (`T1_TAMPER_SORRY_STATIC`..`T28_SCIENTIFIC_CONTROLS_4OF4`).
- **Live `/tmp` Lean `4.36.0` Kernel & AST Verification (executed inside `verify_polymer_lean.py`):**
  - Isolated `/tmp` `lake build` (`RC=0`, `0` warnings, `packages=[]`), `lake env lean VerifyAxioms.lean` (`RC=0`, `393/393` `<= [propext, Quot.sound]`: `277` zero-axiom, `32` `propext`-only, `2` `Quot.sound`-only, `82` `[propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`/`Lean.trustCompiler`), full-env `Lean.collectAxioms` (`633/633` constants, `0` unaudited, `0` forbidden), `16/16` live kernel-pinned milestone types.
  - `ast.walk(ast.parse(verify_polymer_lean.py))`: **`ast_nodes_count=23039`** (`STAGE1_VERDICT.json:82` exact match).
- **Isolated `/tmp` Standalone Copy (`PREREG_Q129_ARM4B_POLYMER.md`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` stripped):**
  - `--standalone --generate` -> **`RC=0`** (`anchor_mode="standalone"`, `decls=393`, `theorems=264`, `live_audited_decls=393`, `full_env_constants=633`, `milestone_pins=16`, `r5_scientific_passed=4`, `overall_pass=true`, `payload_sha256="38cd8fcba1daabe4a644bf55c6a8058df6649e469f394f2868c19dc0c323037b"`).
  - `--standalone --check --test` -> **`RC=0`** (`28/28` negative tamper controls + `4/4` R5 sci).
  - `--require-expedition-anchors --check` -> **`RC=2`** (`VERIFICATION_ERROR PREREG_ANCHOR_MISSING`).
  - `--static-lean --generate --check` -> **`RC=1`** (`overall_pass=False`, `mode="static_only_unverified_live"`); `--static-lean --check` against live on-disk `STAGE1_VERDICT.json` -> **`RC=2`** (`VERDICT_PARITY_MISMATCH`).
  - `aletheia audit-check` on `/tmp` standalone copy (`--scripts verify_polymer_lean.py --lean-audit --allow-project-import PolymerLean --safety-scan --include-host-hygiene`) -> **`PASS`** (`15` files, `7` Lean, `r4=1/1`, `0` findings; note `--strict-ancestors` under `/tmp` flags `/tmp`'s `01777` sticky permissions as expected).
- **Expedition Target `aletheia audit-check` (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm4b_polymer_lean --scripts verify_polymer_lean.py --lean-audit --allow-project-import PolymerLean --strict-ancestors --safety-scan --include-host-hygiene`):**
  - **`PASS`** (`passed=True`, `files_scanned=16`, `py_files_scanned=1`, `json_files_scanned=2`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `lean_files_checked=7`, `lean_findings_count=0`, `lean_notices_count=0`, `ancestor_permission_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`).

---

## 3. Executive Summary

Both the blinded external R1 audit (`opencode` / `opencode-go/glm-5.3`) and the router's independent deterministic/live Lean checks verify that `PolymerLean` (`393` Pure-`Init` Lean `4.36.0` public declarations, `264` theorems, `packages=[]`) and `verify_polymer_lean.py` (`4/4` R5 scientific controls, `28/28` adversarial tamper controls, exact-`Q` `Fraction`/`int` oracles, `O_NOFOLLOW` dirfd IO, strict JSON, alias-aware AST audit, full-env `Lean.collectAxioms` `633/633`, `16/16` live kernel-pinned milestone types) are **mathematically sound, non-vacuous, and free of `P0` defects**.

However, R1 returns **`NEEDS-FIX` (`P0: 0 | P1: 1 | P2: 8`)** before R2 sign-off and Wave C3 public shipment (`4,666 -> 5,059` declarations across `Moissanite-Labs/transverse-interp`, `Foundation-0/continuum`, and `Foundation-0/ground0`) due to one **`P1`** theorem-statement/prose strength defect:
- **`P1-1` (`lean/PolymerLean/PrefixAttentionBypass.lean:258-283, 356-359, 408`; `verify_polymer_lean.py:226-236, 2032`):** The 4th (`FP`) conjunct of `full_mask_or_full_prefix_zero_conflict` asserts `F.sub (causalBlockReadout ... alpha v_pref_tgt) (causalBlockReadout ... alpha v_pref_tgt) = F.zero`, discharged by `F.sub_self _` on identical operands, yet `README.md:12`, `PREREG_Q129_ARM4B_POLYMER.md:26,38`, `STAGE1_REPORT.md:30`, and `STAGE1_VERDICT.json:107` market both `rd_all` and `FP` symmetrically as "exact `0`-conflict equivalence for BOTH complete anchor masking (`rd_all`) AND full-prefix (`FP`) transport".

---

## 4. Enumerated Findings (`P0: 0 | P1: 1 | P2: 8`)

### `[P0]` Critical — 0 Findings

None. All 393 public declarations audit under `[propext, Quot.sound]` (`0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler`); all 47 core theorems have non-vacuous satisfiable hypotheses with concrete rational witnesses; zero floats contaminate the exact-`Q` oracles; all 16 file SHA-256s, payload SHA-256 (`f15a0abbd750c7f9f3fc68ecb0907b20f3d684be135a80a647026cc755fa18d4`), and report parity match byte-for-byte.

### `[P1]` Significant — 1 Finding

| ID | File:Lines | Cause & Evidence | Impact | Recommended Fix |
| :--- | :--- | :--- | :--- | :--- |
| **P1-1** | `lean/PolymerLean/PrefixAttentionBypass.lean:258-283, 356-359, 408`; `verify_polymer_lean.py:226-236, 2032`; `README.md:12`; `PREREG_Q129_ARM4B_POLYMER.md:26,38`; `STAGE1_REPORT.md:30`; `STAGE1_VERDICT.json:107` | In `full_mask_or_full_prefix_zero_conflict` (`:262-283`), conjuncts 1–3 (`rd_all`) genuinely prove that zeroing prefix weights equates `causalBlockReadout ... v_pref_clean = causalBlockReadout ... v_pref_tgt` even for differing prefixes. In contrast, conjunct 4 (`FP`, `:270-271`) writes `F.sub (causalBlockReadout ... alpha v_pref_tgt) (causalBlockReadout ... alpha v_pref_tgt) = F.zero`, discharged purely by `F.sub_self _` (`:283`) on syntactically identical operands (`v_pref_tgt` on both sides). The same reflexivity conjunct recurs in `prefix_bypass_2anchor_witness_q` (`:356-359, 408`), `MILESTONE_TYPE_PINS` #12 (`verify_polymer_lean.py:226-236`), and `verify_prefix_attention_bypass_oracle` (`:2032`: `conf_fp = readout(h_tgt, alpha, v_tgt) - y_tgt`). | Misleading symmetry in docs/reports ("exact `0`-conflict equivalence for BOTH `rd_all` AND `FP`"): `rd_all` is a nontrivial theorem whereas the `FP` conjunct as stated is an unconditional `X - X = 0` tautology (`causal_stitching_2x2_diagnostic_identity` at `:289-298` relies only on the nontrivial `rd_all` conjunct). | Introduce an explicit transported prefix `v_pref_fp` with hypothesis `hfp : ∀ s, v_pref_fp s = v_pref_tgt s` (or `IsFullPrefixTransport`) so LHS and RHS differ syntactically and the assumption is explicit in the type signature (plus align `MILESTONE_TYPE_PINS`, oracle, and witness), AND update docs/reports to state explicitly that `rd_all` cancels arbitrary prefix conflict (`v_pref_clean ≠ v_pref_tgt`) whereas `FP` achieves zero conflict by transporting `v_pref_fp = v_pref_tgt`. |

### `[P2]` Minor / Defense-in-Depth / Packaging — 8 Findings

| ID | File:Lines | Cause & Evidence | Impact | Recommended Fix |
| :--- | :--- | :--- | :--- | :--- |
| **P2-1** | `verify_polymer_lean.py:458-465, 1596, 2478-2483, 2550, 2560-2562, 2629, 2701-2703` | `STANDALONE_INTERNAL_NEEDLES` scan checks `README.md`, `LICENSE`, `lean/**`, and generated standalone `STAGE1_*` files (verified needle-free), while `verify_polymer_lean.py` retains inert expedition-branch literals (`"arm4b_polymer_lean"`, `"Track S261"`, `"EXP-Q129"`, `"aletheia audit-check"`). | Meets `PREREG_Q129_ARM4B_POLYMER.md:47` ("zero internal IDs in standalone `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`"), but strict public-repo audits scanning `verify_polymer_lean.py` for internal strings may flag these inert literals. | Gate expedition strings behind an explicit flag/constant or strip expedition-branch literals when exporting standalone public packages. |
| **P2-2** | `verify_polymer_lean.py:665, 702-704, 2220, 2303-2332` | `_audit_python_source_ast` (`:2326`) permits `float` in the generic `ast.Constant` type whitelist, enforcing float bans only via `float()` call line ranges (`:2303-2332`) and pure-`Q` name checks (`:2292-2296`), slightly narrower than docstring `:2220` ("zero float/complex"). | Currently clean (only `0.0`/`1.0` inside `_check_finite_nonneg_zero_float` and `parse_json_strict_allow_finite_float` at `:665, 702-704`). | Reject `ast.Constant` with `type(node.value) is float` outside `_in_allowed_float_helper(node)`. |
| **P2-3** | `verify_polymer_lean.py:410, 2235, 2324-2325` | `ast.AugAssign` `**=`, builtin `pow`, and `__pow__` are banned, but `ast.BinOp(..., ast.Pow, ...)` (`**`) is not explicitly banned. | Unused in source (all `**` occurrences are in markdown/f-strings) and exact for `int`/`Fraction`. | Add `isinstance(node, ast.Pow)` to the AST op ban alongside `ast.Div` (`:2322`) for defense-in-depth. |
| **P2-4** | `verify_polymer_lean.py:1078-1127` | `_has_vacuous_domain_binder` and `_is_vacuous_prop` screen syntactic vacuity (`False`/`Empty`/`Fin 0`, `0 = 1`, `x ≠ x`, `¬True`, `True`), not semantic contradictions (`F.lt F.zero F.zero`) or unfolding vacuity. | Mitigated by `16` live kernel-pinned milestone signatures and concrete rational witnesses for all `4` Lean modules; `T12` probes match the screen's documented scope. | Document the static vacuity screen as syntactic and note that semantic non-vacuity is anchored by the milestone pins and concrete witnesses. |
| **P2-5** | `verify_polymer_lean.py:832-880` | `lex_clean_lean_source` checks `/-` block comments (`:841`) before string literals (`"..."`), so `"/-"` inside a string literal would trigger comment blanking. | Non-exploitable in `PolymerLean` (zero string literals appear across all `7` `.lean` files). | Handle standard/raw string literals before `/-` comment scanning (still fail-closed on unterminated comments). |
| **P2-6** | `LICENSE:189` | `LICENSE` ships the canonical Apache-2.0 text with unfilled appendix template line `Copyright [yyyy] [name of copyright owner]`. | Minor public-release attribution gap for Wave C3 (`LICENSE` §1–9 body is canonical). | Fill in copyright year/owner (or leave explicitly documented per Wave C repo policy). |
| **P2-7** | `README.md:34-39`; `PREREG_Q129_ARM4B_POLYMER.md:47`; `STAGE1_VERDICT.json:2` | Shipped `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` record `anchor_mode="expedition"`; without parent anchors, `--check` auto-detects standalone and properly fails closed (`VERDICT_PARITY_MISMATCH`, `RC=2`) unless regenerated with `--standalone --generate`. | Correct fail-closed behavior, documented in `README.md:34-39`, but shippers must remember to exclude `PREREG_Q129_ARM4B_POLYMER.md` and regenerate standalone `STAGE1_*`. | Add a one-line export note in `README.md` reminding public exporters to regenerate `STAGE1_*` with `--standalone --generate` and omit internal prereg addenda. |
| **P2-8** | `verify_polymer_lean.py:1901-1917`; `lean/PolymerLean/NonergodicBeliefSimplex.lean:395-418` | `verify_nonergodic_simplex_oracle` checks `ORACLE_M1_REGROUP` (`:1916`) using symmetric values `f_by_w = [[2,1],[3,2]]` vs `f_by_c = [[2,3],[1,2]]` under uniform weights, where `var_between_w == var_between_c == 1/4` and `var_within_w == var_within_c == 1/4`, reducing the difference test to `0 == 0`. | `NonergodicBeliefSimplex.regrouping_variance_redistribution` (`:395-418`) is fully general and sound; this only weakens numeric oracle discrimination on `ORACLE_M1_REGROUP`. | Choose asymmetric values/weights in the regrouping witness so `var_between_c - var_between_w ≠ 0` and `var_within_w - var_within_c ≠ 0`. |

*(Router side-note on `PeriodicHarmonicQuantizationWarp.lean:1327-1328, 1344`: `outlier_amplification_and_protected_control_witness_q` proves the `1x` protected control as `qField.div E(1,7) E(1,7) = qOne` via `qField.div_self`, which reflects equal `M_protected = sigma = 1` in `R5_S4` and is benign, though parameterizing `M_prot = qOne` via `let` or explicit hypothesis would also avoid syntactic self-division.)*

---

## 5. Module-by-Module Cross-Check & Readiness Summary

| Component | Scope / Counts | Verification Status |
| :--- | :--- | :--- |
| **`lean/lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `PolymerLean.lean`** | `packages=[]`, `leanprover/lean4:v4.36.0`, Apache-2.0, Pure-`Init` imports only | **CLEAN** |
| **`lean/VerifyAxioms.lean`** | `393` `#print axioms` lines; 1-to-1 set match with `393` explicit public decls; `0` forbidden axioms | **CLEAN** |
| **`lean/PolymerLean/FieldQ.lean`** | `228` decls / `181` thms: `OrderedCharZeroField`, `QRat := Quot QFrac.eqv`, `qField`, `qLeBool`, `qFloorInt`, `qUniformFloorQuant`, `finSum`, Lagrange + `cauchy_schwarz_sq`, `ExtSqrt2` | **CLEAN** |
| **`lean/PolymerLean/NonergodicBeliefSimplex.lean`** | `45` decls / `20` thms: simplex preservation, block-diagonal zero cross-leakage & face invariance, Bayesian factorization, `r = w - c`, Law of Total Variance, regrouping redistribution, `kappa_2 >= 0` & strict positivity, 2-width & coupled witnesses | **CLEAN** *(see `P2-8` for Python regrouping witness)* |
| **`lean/PolymerLean/AffineBiasCollapse.lean`** | `24` decls / `13` thms: dead-support collapse to `b_dec`, tangent & between-variance collapse, dead-zone MSE floor, ReLU threshold theorem, bimodal chart splitting vs unbiased projection, 2nd-order finite-diff jump, witnesses | **CLEAN** |
| **`lean/PolymerLean/PrefixAttentionBypass.lean`** | `23` decls / `9` thms: bypass invariance, exact `LT` conflict + strict lower bound, additive partition, `rd_last`/`rd_older` partial-mask obstruction, `rd_all`/`FP`, `2x2` diagnostic, 2-anchor witness | **NEEDS-FIX (`P1-1`)** |
| **`lean/PolymerLean/PeriodicHarmonicQuantizationWarp.lean`** | `73` decls / `41` thms: `P=2/4` (`F`) and `P=8` (`ExtSqrt2 F`) Parseval, `Block-H4` & `Sylvester H_16` orthogonal invariance, Cauchy-Schwarz DFT distortion bounds, aligned dyadic exactness vs non-aligned `P=8 -> P=4/2` leakage `(4,4)`, `(M/sigma)^2` amplification (`100x` vs `1x`) | **CLEAN** |
| **`verify_polymer_lean.py` (§1–§10)** | `3,172` lines, `23,039` AST nodes, `19` pure-`Q` funcs, `4/4` R5 sci, `28/28` neg/tamper controls, `3x -I` bit-identical (`b2f12702...`), live `/tmp` Lean `393/393` + `633/633` full-env + `16/16` pins, `audit-check` PASS (`16` files, `0` findings) | **CLEAN** *(hardening notes `P2-1..5, P2-8`)* |
| **Docs & Wave C3 Export Readiness** | `README.md`, `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, `PREREG_Q129_ARM4B_POLYMER.md`, `LICENSE`; `+393` Pure-`Init` decls (`4,666 -> 5,059`) | **NEEDS-FIX (`P1-1` + `P2-1,6,7` on export)** |

---

## 6. External Provenance & Next Gate

- **External Critique Disk Artifact:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_S261_E3_POLYMER_R1.md` (`98` lines, `24,469` B, `sha256:7a18ae0aa977c9cfaafd8ec93ebda1e5aaf89652a7bec3e77ca2ae4392bbc34b`, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS`).
- **Required Before Wave C3 / Public Shipment (`R2` Exit Gate):** Remediate `P1-1` (`full_mask_or_full_prefix_zero_conflict` + `prefix_bypass_2anchor_witness_q` + `MILESTONE_TYPE_PINS` + oracle + doc/PREREG/report phrasing) and optionally close `P2-1..8` as appropriate, regenerate `STAGE1_VERDICT.json`/`STAGE1_REPORT.md`, re-run live Lean / `3x -I` / `/tmp` standalone / `audit-check`, and run R2 verification confirming `0 P0 | 0 P1 | 0 P2`.
