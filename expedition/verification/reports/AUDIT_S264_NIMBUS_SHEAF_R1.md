# Blinded External Audit Report — Track S264 (`NimbusSheaf`, Round 1)

- **Target:** `track-s264-nimbus-sheaf-lean/` (`NimbusSheaf` Pure-`Init` Lean `4.36.0` Exact Rational Theorem Library)
- **Audit Round:** `R1` (Independent Blinded External Adversarial Audit, `SOP-11` / `H4` Non-Claude, strictly CPU-only / `0` GPU / `0` model weights)
- **Timestamp (UTC):** `2026-12-02T23:22:43Z`
- **Auditor Harness / Model:** `vibe` / `mistral-large-4-0` (invoked via `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --model mistral-large-4-0 --prompt $HOME/.cache/aletheia-snaps/s264_r1_audit/r1/prompt.md --log $HOME/.cache/aletheia-snaps/s264_r1_audit/r1/ext.log --cwd $HOME/.cache/aletheia-snaps/s264_r1_audit/r1/snap --timeout 600 --scope pure-lean`; `ext_worker_run.py` expands `vibe --workdir <snap> --trust --auto-approve --output json --max-turns 48 --time-limit 600 --prompt-file <prompt> --model mistral-large-4-0`; `rc=0`, `elapsed=235.0s`, `homing=CONVERGING p_fail=0.15 score=+0.70 (0.4ms)`, `52` JSON events: `40` `file_system.read_file` tool events [`10` initial relative-path prefix probes + `30` completed read calls: `3` directory listings + `27` file/slice reads covering `14/14` files completely], `0` bash/write calls, `4` assistant text chunks; `prompt_sha256=12366df44b27bc8fadbfd3b91c3964921bc3dc1ebc6c053b7d405d07f4676dfa` [`67` lines / `9,365` B], `raw_log_bytes=540530`, `raw_log_sha256=63780b5bbf70d04de140fb269a5a64a1d6a36ea3c01c56c273a712030a9d97e7`, extracted critique `$HOME/Projects/expedition/scratch/BLIND_AUDIT_S264_NIMBUS_SHEAF_R1.md` [`47` lines / `8,375` B, `sha256=e10b0964fc17328132f795c3a622969e96a0ec8e106d5fd59ad5fdaa3891f5e5`, `audit-check` PASS]; isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s264_r1_audit/r1/snap` `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt with `0` model/vendor/tier/CLI/host-user strings)
- **Audit Verdict:** **`NEEDS-FIX`** (`P0: 0 | P1: 1 | P2: 6` combined — blinded external R1 returned `PASS` [`P0: 0 | P1: 1 | P2: 4`] confirming zero mathematical unsoundness, zero axiom violations, zero vacuous core theorems, zero core tautologies, zero security bypasses, and zero RH scope overclaims; under `SOP-11` council rules, `P1 >= 1` classifies R1 as **`NEEDS-FIX`**. Router cross-check verified all `5` external findings with corrected line citations, expanded `P1-1` to include `NimbusSheaf.RatQ.lift₂` (`RatQ.lean:387`) alongside `indOn₂` (`:406`) and `indOn₃` (`:411`), verified `0` axioms on all three via live Lean `#print axioms` and `742/742` full-env `Lean.collectAxioms`, verified `3x -I` bit-identical parity, isolated `/tmp` standalone gates, `aletheia audit-check`, and added `2` minor `P2` packaging/docstring nits [`P2-5`, `P2-6`].)

---

## 1. Audited Snapshot SHA-256 Manifest (`14` Files, `8,409` Lines, `0` `.lake` / `__pycache__` / ELF / Symlinks / CRLF)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `LICENSE` | 202 | 11,355 | `b22b5f4a47e686b0a8cc77d5053854f5e8b53d0c303505df7afd07d845d27bc6` |
| `README.md` | 92 | 5,745 | `d550e48f590c937525f3b42aa683dac8d33a6a83e2985975e01456d820bb79be` |
| `STAGE1_REPORT.md` | 52 | 3,464 | `a02615110e8dad46ec1500b2a51626ac772ef440f4abbf189e6326ff974d42a5` |
| `STAGE1_VERDICT.json` | 175 | 7,492 | `b2be0aff1d6fe78282d75abf32f33ae05b7347df198f28243900e61c26bb2523` |
| `lean/NimbusSheaf.lean` | 25 | 1,292 | `d3847374f2b77bd10e4359a86d4c1530e08405e72a0ed11ded5765fd7d26c529` |
| `lean/NimbusSheaf/CellularSheafNormality.lean` | 898 | 45,676 | `1e34e919d1cd85f0978c3743cb01c3e1515365f807fc94ee2716b5eca42eee87` |
| `lean/NimbusSheaf/NimbusVietaCollapse.lean` | 1,124 | 55,042 | `488fce826956e005bc13bc94a2d7c50cd9f85c74added701b90ed975cd95932f` |
| `lean/NimbusSheaf/RatQ.lean` | 1,965 | 84,200 | `e71bf0179b5183f2bd9e4c4fdc4857b4bba459dabcdc2ef1928f8c0fb12349c4` |
| `lean/NimbusSheaf/StepanovWeilToy.lean` | 755 | 37,745 | `fa7ddf5dc86fc4f3fc4ffbd9742e59a85f08b10232a99baa2ee64daba14b3971` |
| `lean/VerifyAxioms.lean` | 452 | 19,349 | `8588ca7cb4a3d1e192e1db95e3963d8e1420f687daa2e315aab8b8804dccc30a` |
| `lean/lake-manifest.json` | 6 | 143 | `42b0a909b392a8e5c449cbfd3f9f014805a0821dedf23d99604c946c5aac204` |
| `lean/lakefile.toml` | 9 | 209 | `b5b8ca93230210aa1f557f0352b8afc6ca7091990a9f2f674a1c82dddf289b80` |
| `lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `verify_nimbus_sheaf.py` | 2,653 | 121,284 | `ed90e5f09b335cce1545fc0ef331706c8a1b7e9d5ca54abcfd4a4da77c29b478` |
| **Source vs. Snapshot Parity** | 14 | — | `parity=True` (`14/14` exact byte parity) |

- **Parent Expedition Anchors (Verified Untouched & Exact SHA-256 Match):**
  - `scratch/BRIEF_nimbus_sheaf_lean.md`: `3e572457ca3a90155e35120fd06bb3b7ffe52d78d9877ea9461e840269d490b6` (`5,809` B)
  - `scratch/PORTALS_364_366_RH_FORMAL_0212.md`: `a2d762ef549fc54f110b2b341964a227887ac97e46d86be853c90affd3b1955d` (`52,641` B)
  - `scratch/PORTALS_367_372_HILBNET_TECH.md`: `14522d978aa36ed317c0f5e111d099f19affff0ff9e2ce5f0376c3574446bf44` (`35,092` B)

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **3x Isolated Python Parity (`PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `-I -O -B`, `-I -B -W error` on `verify_nimbus_sheaf.py --check --test`):**
  - **PASS (`RCs=0/0/0`)**, **BIT-IDENTICAL** stdout (`497` B, `sha256: c18b2b689facaa3da3ac1e4280e3e3f629b45a5329b5b8e57cc0078421d4e147`).
  - Reported summary: `anchor_mode="expedition"`, `axiom_verification_mode="live_lean_isolated_tmp"`, `check_status="PASS"`, `overall_pass=true`, `payload_sha256="323555790f6b6e2e541901534b915edae68cf9b28c3647debd2a7078d2a62b4d"`, `total_public_decls=432`, `total_theorems=298`, `r5_scientific_controls_passed=4`, `r5_negative_tamper_controls_passed=26`, `r5_total_controls_passed=30`.
- **Live `/tmp` Lean `4.36.0` Kernel & AST Verification:**
  - Direct isolated `/tmp` `lake build`: `RC=0`, `0` warnings, `packages=[]`.
  - Direct isolated `/tmp` `lake env lean VerifyAxioms.lean`: `RC=0`, `432` output lines (`<= [propext, Quot.sound]`: `58` zero-axiom, `6` `propext`-only, `2` `Quot.sound`-only, `366` `[propext, Quot.sound]`, `0` forbidden).
  - Full-environment `Lean.collectAxioms` (`FullEnvAudit.lean`): `742/742` constants audited (`0` forbidden, `0` unaudited relative to `DECL_HEAD_RE`; see `P1-1` below).
  - Direct `/tmp` `#print axioms` check on the `3` Unicode-named public decls (`NimbusSheaf.RatQ.lift₂`, `NimbusSheaf.RatQ.indOn₂`, `NimbusSheaf.RatQ.indOn₃`): all `3` report `does not depend on any axioms`.
  - Live kernel-pinned milestone signatures (`PinMilestones.lean`): `18/18` passed.
  - `ast.walk(ast.parse(verify_nimbus_sheaf.py))`: `ast_nodes_audited=18653` (`0` float literals, `0` `ast.Div`, `0` `ast.Pow`, `0` bare `assert`).
  - `--static-lean --generate` fails closed with `RC=2` (`VERIFIER_FAIL GENERATE_REQUIRES_LIVE_LEAN`).
- **Isolated `/tmp` Standalone Copy (`STAGE1_VERDICT.json` & `STAGE1_REPORT.md` stripped before generation; no `scratch/` parent):**
  - `--standalone --generate` -> **`RC=0`** (`anchor_mode="standalone"`, `axiom_verification_mode="live_lean_isolated_tmp"`, `overall_pass=true`, `payload_sha256="8ab11119cb7b81f704d7646c4055c81123b62ea457c526c2960705273fc26d9c"`, `total_public_decls=432`, `total_theorems=298`).
  - `--standalone --check --test` -> **`RC=0`** (`payload_sha256="8ab11119cb7b81f704d7646c4055c81123b62ea457c526c2960705273fc26d9c"`, `4/4` sci + `26/26` neg).
  - Auto-detect `--check --test` (no `--standalone` flag) -> **`RC=0`** (`anchor_mode="standalone"`).
  - `--require-expedition-anchors --check` -> **`RC=2`** (`VERIFIER_FAIL PREREG_ANCHOR_MISSING`).
  - `--static-lean --check` -> **`RC=1`** (`overall_pass=false`, `check_status="FAIL_STATIC_ONLY"`).
  - `aletheia audit-check` on `/tmp` standalone copy (`--scripts verify_nimbus_sheaf.py --lean-audit --allow-project-import NimbusSheaf --safety-scan --include-host-hygiene`) -> **`PASS`** (`14` files, `6` Lean, `r4=1/1`, `0` findings).
  - Standalone internal-ID check: `0` hits across `README.md`, `LICENSE`, `lean/**`, and generated standalone `STAGE1_*`; `4` inert anchor/track literals inside `verify_nimbus_sheaf.py` (documented in `P2-5`).
- **Expedition Target `aletheia audit-check` (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s264-nimbus-sheaf-lean --scripts verify_nimbus_sheaf.py --lean-audit --allow-project-import NimbusSheaf --strict-ancestors --safety-scan --include-host-hygiene`):**
  - **`PASS`** (`passed=True`, `files_scanned=14`, `py_files_scanned=1`, `json_files_scanned=2`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `lean_files_checked=6`, `lean_findings_count=0`, `lean_notices_count=0`, `ancestor_permission_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`).

---

## 3. Executive Summary

Independent blinded external audit (`vibe` / `mistral-large-4-0`, `235.0s`, `40` RO tool events, `0` bash/write calls) and router deterministic cross-checks confirm that `NimbusSheaf` is **mathematically sound, non-vacuous, clean-room Pure-`Init` Lean `4.36.0`, strictly finite-scoped (`0` RH overclaim), and free of `P0` defects**:
- **`RatQ`** builds a constructive ordered rational field (`Quot PreRat.eqv`) with `refl`/`symm`/`trans`, `*_resp` quotient lifts, guarded division/inverse (`inv 0 = 0` never silently exploited without `≠ 0`), constructive Bernoulli inequality, Archimedean property (`exists_nat_gt`), and exact finite sum/matrix/Kronecker algebra.
- **`NimbusVietaCollapse`** proves duplicate-free `chooseMasks` enumeration (`chooseMasks_nodup`, `chooseMasks_length`, `mem_chooseMasks_iff`), face-centroid peak normalization (`normalizedFaceBezier_peak_one`), genuinely general Vieta collapse (`vieta_collapse_general` for arbitrary `n, r`), Vieta generating polynomial, Newton `O(N)` identities (`r = 1, 2, 3`), rank-`<= 3` equivalence, vertex vanishing (`r >= 2`), and non-vacuous curved-simplex non-affineness (`curved_simplex_not_affine`, `curved_simplex_delta2_witness`).
- **`CellularSheafNormality`** proves general symmetric sheaf Laplacian PSD + zero commutator/Henrici/skew (`cellularSheafLaplacian_psd_and_normal`), non-normal obstruction (`nonnormal_not_sheafLaplacian`, `jordanShear`, `directedChain3_witness` transient norm growth `1 < 4 < 16 -> 0`), exact Cayley `SO(2)`, circulant `C_3`, gauge-invariant `C_3`/`C_4` holonomy, and non-degenerate flat vs. non-flat cycle witnesses (`968/125` and `8` defects).
- **`StepanovWeilToy`** strictly maintains finite-dimensional rational algebraic scope (`0` claim of analytic RH, adelic forms, or infinite period determinants across code, `README.md`, `STAGE1_REPORT.md`, and `STAGE1_VERDICT.json`), proving exact 2x2 determinant equivalence (`quadPoly_nonneg_iff_det2_nonneg`, `weil_self_pairing_nonneg_iff_det2`), Kronecker tensor-power PSD & determinant power-tower (`4, 48, 448`), constructive threshold (`k* = 49`), and indefinite `(1,n)`/`(2,n)` minor obstructions (`-7`, `-1`, `-13`).

R1 classifies as **`NEEDS-FIX` (`P0: 0 | P1: 1 | P2: 6`)** due to one material static-coverage / count discrepancy (`P1-1`): ASCII-only regexes in `verify_nimbus_sheaf.py` silently skip three Unicode-named public declarations (`lift₂`, `indOn₂`, `indOn₃`) in `RatQ.lean`, omitting them from `VerifyAxioms.lean` (`432` vs true `435` public decls, `298` vs true `300` theorems). Although live full-environment `Lean.collectAxioms` (`742` constants) and direct `#print axioms` confirm all three depend on **zero axioms**, the 1-to-1 `VerifyAxioms.lean` claim and decl totals should be brought into exact alignment before R2 sign-off.

---

## 4. Enumerated Findings (`P0: 0 | P1: 1 | P2: 6`)

### `[P0]` Critical — 0 Findings

None. All `742/742` environment constants audit under `[propext, Quot.sound]` (`0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`ofReduceNat`/`trustCompiler`), all core theorems are non-vacuous and non-tautological, exact-`Q` oracles use `0` floats/`ast.Div`/`ast.Pow`, `StepanovWeilToy` makes zero RH overclaim, and all `14` file SHA-256s match byte-for-byte.

### `[P1]` Significant — 1 Finding

| ID | File:Lines | Cause & Evidence | Impact | Recommended Fix |
| :--- | :--- | :--- | :--- | :--- |
| **P1-1** | `verify_nimbus_sheaf.py:855, 860, 1081-1082`; `lean/NimbusSheaf/RatQ.lean:387, 406, 411`; `lean/VerifyAxioms.lean:60-63` | External R1 flagged `indOn₂` & `indOn₃`; router cross-check confirmed and expanded to all `3` Unicode-named public declarations in `RatQ.lean`: `def lift₂` (`L387`), `theorem indOn₂` (`L406`), and `theorem indOn₃` (`L411`). `DECL_HEAD_RE` (`verify_nimbus_sheaf.py:855`), `PRINT_AX_RE` (`L860`), and `zero_ax_re`/`dep_ax_re` (`L1081-1082`) match only ASCII `[A-Za-z0-9_']`, so `audit_lean_source_text` skips all `3`. Consequently `VerifyAxioms.lean` (`L60-63`) omits `#print axioms` for `NimbusSheaf.RatQ.lift₂`, `indOn₂`, and `indOn₃`, and `STAGE1_*`/`README.md` report `268/185` (`RatQ`) and `432/298` (total) instead of the true `271/187` (`RatQ`) and `435/300` (total). *(Note: `FullEnvAudit.lean` still checks `missing = [d for d in expected_public if d not in seen_consts]` at `L1140`, so it would not catch newly added Unicode/indented decls in `missing`, though it DID audit all `742` constants with `Lean.collectAxioms` and found `0` forbidden; router directly verified `lift₂`/`indOn₂`/`indOn₃` depend on `0` axioms.)* | Undermines the "exact 1-to-1 `VerifyAxioms.lean` for all public declarations" guarantee and underreports public decl/theorem totals by `3`/`2`. | Widen `DECL_HEAD_RE`, `PRINT_AX_RE`, `NS_RE`, `END_RE`, `zero_ax_re`, and `dep_ax_re` to Lean Unicode identifier characters (e.g., `[^\W\d][\w'₀-₉]*` or explicit Lean subscript/letter classes, plus fail-closed check against non-ASCII/indented decl heads), add `#print axioms NimbusSheaf.RatQ.{lift₂,indOn₂,indOn₃}` to `VerifyAxioms.lean` (or rename to ASCII `lift2`/`indOn2`/`indOn3` while still widening the regexes), and regenerate `STAGE1_*` / `README.md` (`435` decls / `300` thms if kept). |

### `[P2]` Minor / Defense-in-Depth / Packaging — 6 Findings

| ID | File:Lines | Cause & Evidence | Impact | Recommended Fix |
| :--- | :--- | :--- | :--- | :--- |
| **P2-1** | `verify_nimbus_sheaf.py:411-434` *(ext cited `:396-418`)* | In `_open_dir_chain`, `os.close(dfd)` runs before `dfd = nxt` (`:429-430`), and `except Exception:` unconditionally calls `os.close(dfd)` (`:433`). If `os.close(dfd)` itself raised an `OSError`, the `except` block would call `os.close(dfd)` a second time on the invalid/closed fd, masking the original error. | Very low likelihood (`os.open` runs prior to `os.close`), purely exception-hygiene hardening. | Assign `old_dfd = dfd; dfd = nxt; os.close(old_dfd)` (with `dfd = -1` / `try/except OSError: pass` in `except`). |
| **P2-2** | `verify_nimbus_sheaf.py:22, 2646` *(ext cited `:27, 2638-2642`)* | Module docstring (`L22`) states `"--static-lean exits 1; --check exits nonzero on overall_pass=false"`, whereas `main` (`L2646`) returns `0` when `(do_test and not do_check and not do_generate and not run_live_lean)`. Thus `verify_nimbus_sheaf.py --static-lean --test` exits `0` while printing `"overall_pass": false`. | Docstring/CLI contract inconsistency on `--static-lean --test`. | Either document explicitly at `L22` that `--static-lean --test` (without `--check`/`--generate`) exits `0` to allow offline R5 unit-control runs, or exit `1` whenever `--static-lean` is passed. |
| **P2-3** | `verify_nimbus_sheaf.py:1645-1661, 1811-1820` *(ext cited `:1790-1800`)* | `audit_python_ast_source` checks `getattr(obj, attr)` only when `_const_str_fold(node.args[1])` succeeds; `getattr` (and `setattr`/`delattr`) with a non-constant variable name is not banned in `BANNED_CALL_NAMES` (`L1645-1661`). | Unused in `verify_nimbus_sheaf.py` (only `T20` probe uses `getattr`), defense-in-depth hardening only. | Add `"getattr"`, `"setattr"`, `"delattr"` to `BANNED_CALL_NAMES` (removing `"getattr"` from `T20` or adapting `T20` to test `AST_BANNED_BUILTIN` on `getattr`). |
| **P2-4** | `lean/NimbusSheaf/StepanovWeilToy.lean:585-590` *(ext cited `:681-684`)* | `power_tower_on_line_stable` proves `(0 : RatQ) ≤ C - (0 : RatQ) * (q ^ k)` from `hC : (0 : RatQ) ≤ C` via `rw [RatQ.zero_mul, RatQ.sub_zero]; exact hC`. | Honest, non-vacuous converse boundary lemma (`eps = 0`), harmless as stated. | Keep as boundary lemma or note explicitly in docstring that it is the `eps = 0` reduction to `0 <= C`. |
| **P2-5** | `verify_nimbus_sheaf.py:51-53, 320-332, 2010, 2550` *(router finding)* | Standalone scans check `README.md`, `LICENSE`, `lean/**`, and generated standalone `STAGE1_*` (`0` internal IDs confirmed). However, `verify_nimbus_sheaf.py` itself contains `EXPECTED_ANCHOR_SHA256` keys (`PORTALS_364...`, `PORTALS_367...`, `BRIEF_nimbus_sheaf_lean.md` at `L51-53, L2550`) and `"Track S264"` (`L2010`), which trigger external internal-ID greps scanning `verify_nimbus_sheaf.py`. | Standalone `STAGE1_*`, `README.md`, `LICENSE`, and `lean/**` are 100% clean; only strict scanners grepping `verify_nimbus_sheaf.py` itself flag those 4 literals. | Acceptable for dual-mode expedition/standalone script, or gate/obfuscate expedition anchor names cleanly if public repo scans inspect the verifier script directly. |
| **P2-6** | `lean/NimbusSheaf/StepanovWeilToy.lean:729` *(router finding)* | Docstring for `kronecker_power_tower_witness_q` contains an informal draft question `(G = diag(2, 1) = B^T B? Using integer Gram B = [[1, 1], [1, -1]], G = B^T B = diag(2, 2)...)`. | Cosmetic comment polish only; theorem statement (`diag(2, 2)`, `4, 48, 448`) is exact. | Remove the stale `` `G = diag(2, 1) = B^T B`? `` fragment from the docstring. |

*(Router side-note on `audit_lean_source_text` at `verify_nimbus_sheaf.py:855, 914`: besides non-ASCII identifiers [`P1-1`], `DECL_HEAD_RE` requires column-0 `^(theorem|def|abbrev|structure|inductive|instance)` without `lemma`/`class`/`private`/`protected` or indentation. All current `.lean` files use column-0 declarations and `Private` helpers only where intended, and `FullEnvAudit.lean` catches any `private` constant axioms in `env.constants`, though banning or scanning `lemma`/`class`/indented decls in `audit_lean_source_text` is also good defense-in-depth alongside `P1-1`.)*

---

## 5. Module-by-Module Cross-Check & Readiness Summary

| Component | Scope / Counts | Verification Status |
| :--- | :--- | :--- |
| `lean/NimbusSheaf/RatQ.lean` | `268` ASCII (`271` true) decls / `185` (`187` true) thms | Sound (`Quot PreRat.eqv`, `<= [propext, Quot.sound]`; `P1-1` on `lift₂`, `indOn₂`, `indOn₃`) |
| `lean/NimbusSheaf/NimbusVietaCollapse.lean` | `63` decls / `44` thms | Sound, non-vacuous, clean-room (`chooseMasks_nodup`, general `vieta_collapse_general`, Newton `e1..e3`, `curved_simplex_not_affine`, `1`, `7/3`) |
| `lean/NimbusSheaf/CellularSheafNormality.lean` | `60` decls / `42` thms | Sound, non-vacuous (`cellularSheafLaplacian_psd_and_normal`, `jordanShear` `32`, `directedChain3` `[1,4,16,0]`, `C_3`/`C_4` holonomy `968/125`, `8`) |
| `lean/NimbusSheaf/StepanovWeilToy.lean` | `41` decls / `27` thms | Sound, **strictly finite-scoped (`0` RH overclaim)** (`quadPoly_nonneg_iff_det2_nonneg`, Kronecker `[4,48,448]`, `k*=49`, `-7`, `-1`, `-13`; `P2-4`, `P2-6`) |
| `lean/VerifyAxioms.lean` + `lake*` | `432` lines (`packages=[]`, `Lean 4.36.0`) | `0` forbidden axioms across `742/742` env constants & `18/18` milestone pins; missing `3` Unicode `#print axioms` (`P1-1`) |
| `verify_nimbus_sheaf.py` + `STAGE1_*` + `README`/`LICENSE` | `2,653L` verifier + `4` sci + `26` neg R5 + `audit-check` | `3x -I` bit-identical PASS (`0/0/0`), `/tmp` standalone PASS, `audit-check` PASS (`0` findings); `P1-1` + `P2-1,2,3,5` |

**Final R1 Verdict:** **`NEEDS-FIX`** (`P0: 0 | P1: 1 | P2: 6`) — fix `P1-1` (`DECL_HEAD_RE`/`PRINT_AX_RE`/output regexes + `VerifyAxioms.lean` `lift₂`/`indOn₂`/`indOn₃` coverage & counts `435`/`300`) and optional `P2-1..6` polish, then route to R2.
