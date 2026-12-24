# Receipt: `EXP-SGQ4-ERIKSSON-NONVACUOUS-FILTER-AND-R3` (`eriksson-mit-filter-exec`)

- **Date (UTC):** `2026-12-07`
- **Queue ID / Score:** `EXP-SGQ4-ERIKSSON-NONVACUOUS-FILTER-AND-R3` (`32/1`, `$0.00` CPU, `0` Modal, `PYCACHE=0`, `WEIGHTS=0`, `ORPHAN_LEAN=0`)
- **Upstream Org PR:** `https://github.com/Foundation-0/aletheia/pull/153` (branch `feat/lean-nonvacuous-license-gate`, commit `e4ed655e9b3c673a4e3aae62e4180c5703f63dbd` onto `origin/main` `5fd1a24`, `398/398` `3x -I` bit-identical `e62e3bbe...`, `13/13` R5 mutation kill, `audit-check PASS` `822` files, CodeQL green)

## 1. Stage-1 Fail-Closed License Gate (`494` P534 Repos)
- Source manifest: `scratch/portals_nedo_eriksson/eriksson/all_repos.json` (`494` public repos)
- **Allowed:** **`433/494`** (`429` `MIT` + `4` `Apache-2.0`)
- **Hard-Rejected:** **`61/494`**
  - `LICENSE_NULL_QUARANTINED`: **`35/494`** (`100%` of `license:null` repos)
  - `LICENSE_COPYLEFT_REJECTED`: **`3/494`** (`THE-ERIKSSON-PROGRAMME`, `ym-audit`, `riemann-prime-resolvent`)
  - `LICENSE_NOASSERTION_AGPL_REJECTED`: **`4/494`** (`2/247`: `lean-os-positivity`, `ym-mass-gap-lean-verification`, `rooted-tree-catalan-closure`, `lean-rooted-tree-polymer-expansion`) -> **all `7` `AGPL-3.0` repos blocked**
  - `LICENSE_NOASSERTION_REJECTED`: **`19/494`** (`1/26`)
- Synthetic adversarial license gate checks: `20/20` PASS (incl. `jbrukh/thomasse-path-conjecture` `null` & quarantined override, `GPL-3.0`, `CC-BY-SA-4.0`, `CC-BY-4.0`, `BSD-3-Clause`, private repos, key/SPDX mismatch, copyleft `LICENSE` text contamination, per-file `SPDX-License-Identifier` mismatch).
- Zero code copied from any `license:null`, `NOASSERTION`, or `AGPL-3.0` repo; `staged_phase2b*` and `studies/siligoedel-qwen4/artifacts/` untouched.

## 2. Stage-2 AST Non-Vacuity Classifier (`KG-EN-1`)
- Labeled benchmark (`test_filter_suite.py`, `85` cases: `38` genuine positive controls across `TwoParity`/`D4`/`FKH`/synthetic + `47` vacuous traps across real P534 `TEP` arithmetic seal shapes, `FKH` Cycle `#1203` padding, and all 8 synthetic rules):
  - **Precision:** `1/1` (`47/47`, `FP = 0`)
  - **Recall:** `1/1` (`47/47`, `FN = 0`, `0` vacuous `TEP` leakage)
  - **F1 / Accuracy:** `1/1` (`85/85`)
  - **3× `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** bit-identical `sha256:5945f172a8e670e7ef855c5d37832bcf4ab1fc824206709c7d90a1aec2665898` (`0` bare `assert`s).
- Ordered-field real-world bug found & fixed during live `AmosBound.lean` testing: discrete integer strict bounds (`0 < x => x >= 1`, floor division `1/4 = 0`) restricted strictly to `Nat`/`Int`; ordered-field variables use exact `Fraction` open/closed intervals (`0 < x ∧ x ≤ 1/4` accepted, `0 < x ∧ x ≤ 0` rejected).

## 3. Stage-3 Guarded Lean `4.36.0` Harvest & Zero-Leak Verification
- Execution discipline: `workers=1`, `host_resource_guard.py --exec --pool lean --min-mem-gib 3`, `start_new_session=True` + `os.killpg`, `ORPHAN_LEAN=0`.
- `15` Stage-1-verified `MIT`/`Apache-2.0` repos (`493` extracted theorems):
  - Stage 2 accepted: `454/493`, Stage 2 rejected: **`39/493`** (`NON_PURE_INIT_IMPORT`: `22` on `physmath-lean-lemmas` & `mathlib-plane-tree-catalan`; `GROUND_NUMERIC_TAUTOLOGY`: `12`; `DEFINITIONAL_ONLY_WRAPPER`: `5`; `TRIVIAL_TAUTOLOGY`: `2`; `FKH` Cycle `#1203` rejection rate `5/20 = 1/4`).
  - Stage 3 verification: **`13/13` Pure-`Init` MIT repos compiled `RC=0` + `leanchecker --fresh RC=0` + `0` axiom violations (`stage3_compile_fail = 0`)** (`hypercube-two-parity-conjecture` explicitly marked `compat_436_patched=true` for upstream L276–279 4.36.0 `rw` motive fix).
  - **Verified Public Non-Vacuous Yield:** **`345` theorems** (`43` literal `[]` axioms, `211/345` zero-`Classical.choice`).
  - **Zero-Leak Check:** **`0/788`** overlap with `studies/siligoedel-qwen4/data/test_pure_init.jsonl` AND **`0/485`** overlap with `studies/siligoedel-qwen4/data/val.jsonl` across `exact_header_sha256`, `normalized_statement_sha256`, `alpha_canonical_statement_sha256`, and `sgq4_alpha_canonical_statement_sha256` (`6/3,426` `train.jsonl` overlaps excluded).
  - **Honest Law-4 RSS Disclosure:** Individual `lean` compiles stay `<400 MiB`; `leanchecker --fresh` replaying `Init` peaked at `~565–912 MiB` single-file and `3,229,848 KiB` (`~3.08 GiB`) on the 13-repo corpus umbrella (`--min-mem-gib 3`, `workers=1`, `ORPHAN_LEAN=0`).

## 4. `KG-EN-2` ($r=3$ Exact-$\mathbb{Q}$ Oracle) & `KG-EN-3` ($D_4$ $K_4$ Hodge Pure-`Init` Lean `4.36.0`)
- **`KG-EN-2` (`r3_hypergraph_oracle.py`, `3x -I` `a7ac3913...`):** Proved parity obstruction `w1 = w3 = 0` at `{(1,1,0),(1,0,1),(0,1,1)}` and `w2 = w3 = w4 = 0` at `v=(1,0,0,0)` for $E(4;2,1,1)$ (falsifying uniform weight-3 local hypergraph join at $v \notin S$); proved unconditionally across all $2^{32}$ colorings of $Q_5$ that $\Lambda(E(4;2,1,1),5) = 8 = 2^{5-4} I(K_{2,1,1},5)$ (`4/5`, witness `{0,3,12,15}`) and $\Lambda(E(3;1,1,1),4) = 8/8 = 1$ (antipodal `{7,8}`).
- **`KG-EN-3` (`D4HodgePureInit.lean`):** Proved all-momentum symbolic $D_4$ $K_4$ Hodge-complement `totalK4BlochHodgeEnergy = 3 * (16 * normSq12 x)` (`H_{K_3}(p) + H_{grad}^{K_4}(p) = 16 I_12` for all unit-modulus Bloch phases $|\phi|^2=1$) + sharpness on `v*` (`384 = 3 * 16 * 8`). `-DwarningAsError=true RC=0` (`7.40s`), `leanchecker --fresh RC=0` (`47.85s`), `ORPHAN_LEAN=0`, `23/23` AST-accepted, `17/17` zero `Classical.choice` (`14/17` `[propext]`, `3/17` `[propext, Quot.sound]`; honest Law-4 disclosure that Lean `4.36.0` `Init` `Int` lemmas pull `propext`).

## 5. Artifact SHA-256 Seals (`aletheia audit-check PASS`, `0` Bare `assert`s)
- `studies/eriksson-nonvacuous-filter/license_gate.py`: `0f230ab87fa953632c49d62cfd65e8d57b2a60418c0e4342262a470036e4628a`
- `studies/eriksson-nonvacuous-filter/nonvacuous_classifier.py`: `fa3b0189fe66d8c36f2b96b9905d29f71b9a8d47edceb0c138dbd10851a54603`
- `studies/eriksson-nonvacuous-filter/lean_verifier.py`: `aca55ba174dab494f98fbb98c344b10f97047f7a4cb908f9cd1870fc5ad6830e`
- `studies/eriksson-nonvacuous-filter/harvest_pipeline.py`: `da2abbc48022bb3d5ce71dded0b91bb0966c3d66661aa4bb5be9dd6ad8935a25`
- `studies/eriksson-nonvacuous-filter/test_filter_suite.py`: `38a251ee6cf7fe2c465cc9af1966cc44cf54c28e613e0660a1ba0c3a549e07fd`
- `studies/eriksson-nonvacuous-filter/r3_hypergraph_oracle.py`: `41e2f1e53eb3c071064bc4b4f197ee2608a8fcfec2a3a8822fdc621b1a8ccb30`
- `studies/eriksson-nonvacuous-filter/D4HodgePureInit.lean`: `1b0c358b1d92804b3107303508cf29f2dfb80d19a8d62b02890eb89dff57469c`
- `studies/eriksson-nonvacuous-filter/FINDINGS.md`: `2ca3d82c9bbc0919db07c04f6d95990205087593e68108f21ffc3899ef8f8ab4`
- `studies/eriksson-nonvacuous-filter/artifacts/license_audit_494.json`: `dcf566edf451c021bafc3a08a1c029a96a0a09ce21b5cc0c2c62961ee466897f`
- `studies/eriksson-nonvacuous-filter/artifacts/eriksson_mit_nonvacuous_pure_init.jsonl`: `ccd7f1aaeaecf2256c5bf0f0eb06e5a32867d1ac5fe5f9e01912b875108d5aa0`
- `studies/eriksson-nonvacuous-filter/artifacts/harvest_summary.json`: `22ad222de79afe403354b1f70267b6e5652a9897a3fdbbcee39db01808022ae6`
- `studies/eriksson-nonvacuous-filter/artifacts/kg_en2_r3_oracle.json`: `a7ac39130741647db5b4a304da2289bba9798d481f9661cfca22f856e60b60a3`
- `studies/eriksson-nonvacuous-filter/artifacts/kg_en3_d4_hodge_verification.json`: `0cac94162b79c461ad03c855e0215a2fdf1ee20560c374405f69a80c41187109`
- `studies/eriksson-nonvacuous-filter/artifacts/SHA256SUMS`: `dd58f12a6b9847ce2870d3cd5b6a008f5006ab926f9328bcf3e54509589fce6d`
