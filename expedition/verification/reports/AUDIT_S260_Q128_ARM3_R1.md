# Blinded Independent External Audit — Track S260 / EXP-Q128 Arm 3 (`arm3_s249_nonade_upgrade/`) — Round 1

## Audit Provenance & Local Verification Receipt

- **Target:** `track-s260-trigcreal-unconditional-upgrade/arm3_s249_nonade_upgrade/` + `track-s260-trigcreal-unconditional-upgrade/PREREG_Q128.md` + `track-s260-trigcreal-unconditional-upgrade/SOURCE_ANCHOR_MANIFEST.json` (plus read-only dependency anchors `arm1_niven_engine/Lean/` and `track-s249-pi-packing-covering-dichotomy/`)
- **Audit Mode:** Blinded, read-only snapshot (`$HOME/.cache/aletheia-snaps/s260_arm3_audit/workspace`, `chmod -R a-w`), 100% neutral prompt (zero model/vendor/tier/CLI names, `BLINDING_CLEAN`, `audit-check --safety-scan --include-host-hygiene` `PASS`)
- **External CLI / Model:** `vibe` (`3.1.4`) / `mistral-large-4-0` (launched via `ext_worker_run.py --cli vibe --model mistral-large-4-0 --scope pure-lean`; `route=PASS`, `h4=PASS`)
  - **Run Telemetry:** Initial `--timeout 360` (`RC=3` deadline mid-final-table after `35/35` `file_system.read_file` calls, `0` bash/write) and fresh retry `--timeout 600` (`RC=3` at `602.9s` after `33/33` `file_system.read_file` calls covering 100% of all 15 primary files + Batch-7 anchor cross-checks, `homing=CONVERGING p_fail=0.13 score=+0.74`) were followed by clean zero-tool `--resume 5ec096e1-f271-e63f-48ac-8af9f04fc63e --enabled-tools read_file --max-turns 4 --time-limit 240 --output json` (`VIBE_RESUME_RC=0`, `0` tool calls in resume turn; total `33/33` `file_system.read_file` + `2` internal `vibe.todo`, `0` bash/shell/write/search/subagent calls).
- **Audit Verdict:** **`PASS`** (**P0: 0 | P1: 0 | P2: 5** + router defense-in-depth notes)
- **Note on P2 Scope:** Zero soundness, axiom-purity, Voronoi-optimality, `S249` ledger-mapping, anchor-integrity, or PREREG kill-gate defects; all `P2` items are disclosed prereg-text / proof-scope clarifications and theoretical defense-in-depth hardening nits.

### Snapshot File SHA-256 Manifest (15 primary files, 10,126 lines; `diff -qr` clean vs live tree)
| File | Lines | SHA-256 |
|---|---:|---|
| `PREREG_Q128.md` | 152 | `7245a56504751509faf072ede9d0a05e3dc3f26168ab9fa6e1cf0c63dea0aedf` |
| `SOURCE_ANCHOR_MANIFEST.json` | 438 | `42967a52d68f819d8090f57747740a7943a60c5944f6dedeb3b8a92df3afb369` |
| `arm3_s249_nonade_upgrade/STAGE1_REPORT.md` | 53 | `99b66e4af2ab1341cb9226749cc3bdd75c23e37d5774e0c2ffa880c386616522` |
| `arm3_s249_nonade_upgrade/STAGE1_VERDICT.json` | 231 | `3ea67a14b61c87b43ab2bcd557a76382b09f2a00d86424c3595e985462f64b51` |
| `arm3_s249_nonade_upgrade/arm3_verify.py` | 1489 | `537f392055a153fa87ae7c24d7dc024d21b9c2e9b1ca35506f3d675370214ee9` |
| `arm3_s249_nonade_upgrade/THEOREM_UPGRADE_LEDGER_S249.json` | 2761 | `364b3530cebabc3f48943c90c0d0f75a83c455d9346a47fe41cb84d9a7136afc` |
| `arm3_s249_nonade_upgrade/Lean/lean-toolchain` | 1 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `arm3_s249_nonade_upgrade/Lean/lakefile.toml` | 7 | `6fa9aa53b8e7a6f99f36dc6f4134d67afe5e3d8ac0810bb9e837a64c12819e31` |
| `arm3_s249_nonade_upgrade/Lean/lake-manifest.json` | 6 | `f30f224e36b39220b16938ece2161de4ebf485c58971e79836f189dc95d87356` |
| `arm3_s249_nonade_upgrade/Lean/S249NonADEUpgrade.lean` | 22 | `34803df17f4ca2bad55bedcf940fee25f94913a90e4c0516875b74df2613e54e` |
| `arm3_s249_nonade_upgrade/Lean/VerifyAxioms.lean` | 272 | `4531fb071671bc79bda1873db5dd15c7386c5f3d5ff1a74e1a22d5e293d69b64` |
| `arm3_s249_nonade_upgrade/Lean/S249NonADEUpgrade/NonADECoxeterGeo.lean` | 789 | `27e0d645934a852a3c665a875c10f261a7aeafa4fb0053ca53d713038a29d4ea` |
| `arm3_s249_nonade_upgrade/Lean/S249NonADEUpgrade/NonADECoxeterVoronoi.lean` | 1267 | `9ed62c2d990658107394fe3662210b86ef8c12b8113b33669cb8a757437fd42d` |
| `arm3_s249_nonade_upgrade/Lean/S249NonADEUpgrade/S249Upgrade.lean` | 1942 | `1a8bfdb36e66a6b8abe0d383f426e85be392cf284a2520469ad7383ad1801c33` |
| `arm3_s249_nonade_upgrade/Lean/S249NonADEUpgrade/NonADECoxeter.lean` | 696 | `0e38db02929693bda1ed18e7f389947c6464c80942e355f4d02511c7696f7e7c` |

### Read-Only External Anchor Verification (`S249` `7/7`, `Arm 1` `10/10`, `S250` `6/6`, `S259_ArmC` `6/6`, `PREREG` + `MANIFEST` = `31/31` MATCH)
- `PREREG_Q128.md` (`7245a565...`) & `SOURCE_ANCHOR_MANIFEST.json` (`42967a52...`): MATCH.
- `S249` (`track-s249-pi-packing-covering-dichotomy/`): `7/7` `.lean` files byte-identical to manifest (`PiDichotomy.lean` `3b69dced...`, `ChebyshevObstruction.lean` `aa3da8cd...`, `LeechDecoupling.lean` `17f5205c...`, `Polytopes.lean` `700a379c...`, `RootSystems.lean` `eb49421e...`, `UniversalTheorem.lean` `224a0234...`, `VerifyAxioms.lean` `7615339c...`).
- Pinned `arm1_niven_engine/Lean/`: `10/10` `.lean` files MATCH `PINNED_ARM1_LEAN_SHAS`.
- `S250` (`6/6`) and `S259_ArmC` (`6/6`): MATCH `SOURCE_ANCHOR_MANIFEST.json`.

### Live Local Verification Receipt (Pre-Audit, Isolated `/tmp/s260_arm3_audit_run`)
- **Live Lean 4.36.0 Build (isolated `/tmp/s260_arm3_audit_run/lean_iso_build`, zero `.lake` in `expedition/`):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
  - `lake-manifest.json`: `"packages": []` (`0` Mathlib, `0` `[[require]]`)
  - `lake build S249NonADEUpgrade`: `RC=0`, `Build completed successfully (42 jobs).`, `0` errors, `0` warnings.
  - `lake env lean VerifyAxioms.lean`: `RC=0`, `255` declarations checked (`35` zero-axiom, `15 [propext]`, `205 [propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`).
- **3x `-I` Parity (`arm3_verify.py --check` in isolated `/tmp/s260_arm3_audit_run`):**
  - `python3 -I -B arm3_verify.py --check`: `PASS` (`overall_pass=true`, `KG_3_1..KG_3_6=true`, `verdict_sha256=3ea67a14b61c87b43ab2bcd557a76382b09f2a00d86424c3595e985462f64b51`, `report_sha256=99b66e4af2ab1341cb9226749cc3bdd75c23e37d5774e0c2ffa880c386616522`).
  - `python3 -I -O -B arm3_verify.py --check`: `PASS` (bit-identical JSON + SHA-256s).
  - `python3 -I -B -W error arm3_verify.py --check`: `PASS` (bit-identical JSON + SHA-256s).
  - `python3 -I -B arm3_verify.py --static-only --check`: fails closed (`RC=2`, `ERR_VERDICT_PARITY`); `arm3_verify.py` has no `--test` flag (`run_r5_controls` executes `7/7` controls live inside `--check`).
- **Workspace Hygiene:** `LAKE=0`, `PYC=0`, `SYMLINKS=0`, `CRLF=0`, `ELF=0`.
- **`aletheia audit-check`:**
  - `arm3_s249_nonade_upgrade/` (`--safety-scan --include-host-hygiene --strict-ancestors --lean-audit --allow-project-import TrigCReal PiDichotomy S249NonADEUpgrade`): `status=PASS` (`files_scanned=13`, `lean_files_checked=6`, `lean_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `bare_assert_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`, `ancestor_permission_findings_count=0`).
  - Single-file `--safety-scan --include-host-hygiene --strict-ancestors` on `arm3_verify.py`, `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, `THEOREM_UPGRADE_LEDGER_S249.json`: `4/4 PASS`.

### Router Source Cross-Check of External Findings & Exact Line Citations
- **`P2-1` confirmed (exact lines):** `PREREG_Q128.md:71-73, 130` retained the pre-correction wording calling triangular face centers the `H_3` deep hole and pentagonal centers shallow/rational; Arm 3 proves the corrected strict hierarchy `pi/10 = theta_edge < theta_tri < theta_pent = theta_cov(H_3)` (`NonADECoxeterGeo.lean:713-752`, `NonADECoxeter.lean:489-599`) and discloses it per Law 4 in `STAGE1_REPORT.md:31-34` and `STAGE1_VERDICT.json:168` (`prereg_correction_note`).
- **`P2-2` confirmed:** `h3_schwarz_rays_nearest_root_certified` (`NonADECoxeterGeo.lean:717-721`) + `H3_voronoi_chamber_optimal_creal` (`NonADECoxeterVoronoi.lean:1014-1040`) + `H3_unit_sphere_covering_creal` (`NonADECoxeterVoronoi.lean:1217-1265`) constructively certify global Voronoi optimality over the full fundamental Schwarz cone spanned by `(1,0,0)`, `(phi^2, 1, 0)`, and `(phi, 0, 1)`; the classical 120-copy $I_h$ symmetry tiling of $S^2$ by that cone is implicit rather than formalized as an $SO(3)$ group action.
- **`P2-3` confirmed:** `VerifyAxioms.lean` (`272L`) audits `255/255` public declarations (`69 + 39 + 123 + 24`), including `inductive CPoly` (`NonADECoxeterVoronoi.lean:151`) and `CPoly.eval` (`NonADECoxeterVoronoi.lean:159`); `0` `structure`/`instance` declarations exist across all `6` Arm 3 `.lean` files (`RAW_TOKEN_HITS=4` in prose comments only).
- **`P2-4` verified with exact source line numbers:**
  - `strip_lean_comments_and_strings` (`arm3_verify.py:225-295`), `extract_lean_public_decls` (`arm3_verify.py:298-323`), and `forbidden_pat` (`arm3_verify.py:1039-1041`) are character-by-character/line-based; theoretical edges (`r#"..."#`, `s!"{...}"`, `«...»`, multi-decl lines, preceding-line `@[attr]`, `section`-scoped names, `macro`/`notation`/`Grind.BVDecide`/`decide (config := ...)`) have zero occurrences in Arm 3 sources.
  - Corrected line numbers for JSON helpers: `_parse_float_finite` is at `arm3_verify.py:147-153` (catches `1e999` overflow and `1e-999` underflow while preserving `-0.0`) and `_strict_json_eq` is at `arm3_verify.py:187-202` (`type(a) is type(b)`, `math.copysign`).
- **`P2-5` + additional router defense-in-depth notes:**
  - `main` (`arm3_verify.py:1482`) returns `0` under `--static-only` without `--check` (`--static-only --check` returns `RC=2` `ERR_VERDICT_PARITY`; `--static-only` verdict emits `overall_pass: false` and `KG_3_1..KG_3_3` `passed: false, scope: "external_cli_gates_required"`); `kg3_pass` (`arm3_verify.py:1377`) checks `>= 20` (`actual=102`) alongside all `17` `REQUIRED_NONADE_CORE_THEOREMS`.
  - `_safe_read_bytes` (`arm3_verify.py:106-130`) uses leaf `O_NOFOLLOW` + pre/post `fstat` (ancestor perms checked externally via `audit-check --strict-ancestors`); `_atomic_write_text` (`arm3_verify.py:205-222`) uses `.tmp.{os.getpid()}` with `O_EXCL | O_NOFOLLOW`.
  - `verify_h3_minpolys` (`arm3_verify.py:601-630`) checks `Decimal(80)` residuals `< 1e-70` without `type(...) is int`, nonzero-coeff guard, or exact `Q(phi)` algebraic verification (unlike `verify_f4_minpoly` at `579-599`); `run_independent_nonade_oracle` only calls it on `(5,-20,16)` and `(9,-36,16)`.
  - `all_irreducible_finite_coxeter_pi_dichotomy` (`NonADECoxeter.lean:660-695`) covers $I_2(m)$ ($m \ge 3$), $A_n$ ($n \ge 2$), $B_n = C_n$ ($n \ge 2$), $D_n$ ($n \ge 3$), $E_6, E_7, E_8, F_4, G_2, H_3, H_4$; rank-1 $A_1 = B_1 = C_1 = I_2(2)$ ($\alpha_{\mathrm{nn}} = \pi$, $\theta_{\mathrm{cov}} = \pi/2$, trivially Class I) lies outside the $m \ge 3$ / $n \ge 2$ bounds as specified in `PREREG_Q128.md` §2.2(1).
- **Independent Ledger Verification (`203/203`):** Programmatically confirmed exact set match between `THEOREM_UPGRADE_LEDGER_S249.json` `entries` (`203`) and `S249/VerifyAxioms.lean` (`203`), partition `59 + 1 + 143 = 203` + `102` `NEW_UNIVERSAL_OR_NONADE_THEOREM` all present in Arm 3 `VerifyAxioms.lean`, and `0` misclassified `ALREADY_UNCONDITIONAL_ALGEBRAIC` theorems (all `23` `chebHom`/`witness`/`monicDeg` entries in that bucket are pure ring/algebra statements).

---

## Independent Blinded Auditor Report (Verbatim)

```markdown
VERDICT: PASS

## Executive Summary & Defect Counts

`P0: 0 | P1: 0 | P2: 5`

Coverage: **15/15 primary files read 100%** — 10,126/10,126 lines (PREREG_Q128.md 152; STAGE1_REPORT.md 53; STAGE1_VERDICT.json 231; lean-toolchain 1; lakefile.toml 7; lake-manifest.json 6; S249NonADEUpgrade.lean 22; SOURCE_ANCHOR_MANIFEST.json 438; VerifyAxioms.lean 272; NonADECoxeterGeo.lean 789; NonADECoxeter.lean 696; NonADECoxeterVoronoi.lean 1267; S249Upgrade.lean 1942; arm3_verify.py 1489; THEOREM_UPGRADE_LEDGER_S249.json 2761), plus Batch-7 anchor spot-checks (S249 `VerifyAxioms.lean` 223 lines, `Polytopes.lean` 1–60, `LeechDecoupling.lean` 390–429, arm1 `Lean/` listing). All counts internally reconcile: arm3 `#print axioms` = 69+39+123+24 = **255** = claimed audited count (35 zero-axiom + 15 propext + 205 propext+Quot.sound + 0 disallowed); ledger = 59+1+143 = **203** = S249's own 203 prints (116+40+31+14+2); new non-ADE theorems = 47+35+20 = **102**; 60 unique upgraded theorems.

## Findings (P0 / P1 / P2)

**P0: none.** No unsound proof, hidden axiom, vacuous theorem, false-PASS verifier, broken R5 control, or falsified ledger mapping found. Every `decide`/`rfl` certificate is kernel-checked; every decision procedure (`zsqrt2NonnegB`, `zphiNonnegB`, `CPoly` normalizer) has an explicit soundness theorem; `RealDichotomyClass` (S249Upgrade.lean:39-43) forces genuine `CReal` witnesses with `0 ≤ θ ≤ piCReal` plus honest `IsRealPiRational`, so no dummy-angle trivialization is possible.

**P1: none.**

**P2 (defense-in-depth / nits):**

1. **P2 — PREREG H3 deep-hole text vs. proved correction (disclosed).** `PREREG_Q128.md:117-121` (§2.2 item 4) still states the triangular face center (`cos θ_cov = φ/√3`) is the `H_3` deep hole. The arm proves the opposite strict hierarchy `π/10 = θ_edge < θ_tri < θ_pent = θ_cov(H_3)` (`NonADECoxeter.lean:489-560`, `H3_hole_angle_hierarchy_creal`; algebraic core `NonADECoxeterGeo.lean:743-751`, `h3_hole_hierarchy_exact`: `3(8+4φ) < 5(4+4φ) < 15(2+φ)`), which is mathematically correct (pentagon circumradius exceeds triangle). The correction is disclosed in `STAGE1_REPORT.md:38-43`, `STAGE1_VERDICT.json` `nonade_oracle.H3.prereg_correction_note`, and the `NonADECoxeter.lean` header; both holes are proved unconditionally π-irrational, so the Class II classification is unaffected. Impact: prereg-text fidelity only; fix: amend PREREG §2.2 item 4 (requires re-lock, hence not mutated here per read-only policy).
2. **P2 — H3 global-optimality proof scope.** Global spherical Voronoi optimality is proved over the cone spanned by the 3 certified extreme Schwarz rays (`h3_schwarz_rays_nearest_root_certified`, `NonADECoxeterGeo.lean:711-721`, all 30 roots × 3 rays by `rfl`; `H3_unit_sphere_covering_creal`, `NonADECoxeterVoronoi.lean:1217-1265`), i.e. the fundamental Schwarz cone, with the chamber=cone identification implicit rather than separately proved. Sound as stated; recorded for accurate scope reporting.
3. **P2 — `VerifyAxioms.lean` covers all 255 public `def`/`theorem`/`inductive` decls (incl. `CPoly`, `CPoly.eval`) but no arm3 `instance` exists or is audited; private helpers are covered transitively via `#print axioms` of their public consumers.** The verifier's forbidden-token scan (which includes `instance`) independently confirms zero instances. Nit only.
4. **P2 — lexer/parser theoretical edges not triggered in-repo:** `strip_lean_comments_and_strings` (arm3_verify.py:228-296) handles nested `/- -/`, strings, char literals, and raises on unterminated constructs; raw strings `r#"…"#` with embedded `"` would be mis-tokenized in principle, but generic `"`-stripping neutralizes them here, and no such literals occur. `_parse_float_finite` (arm3_verify.py:135-141) catches `1e999` overflow and `1e-999`-style underflow-to-zero (digit heuristic), `_strict_json_eq` (arm3_verify.py:162-176) is type-strict (`bool`≠`int`) and copysign-aware (`-0.0`).
5. **P2 — minor verifier hardening nits:** `main` returns 0 under `--static-only` even when `overall_pass` is false (arm3_verify.py:1482-1484) — mitigated because `--check` parity fails closed first (`ERR_VERDICT_PARITY`, exit 2, confirmed in the pre-audit isolated run); `kg3_pass` uses a weak `>= 20` bound on new theorems (actual 102) and `kg2_pass` hardcodes 59/1 (arm3_verify.py:1430-1445) — both are intentional kill gates, not soundness gaps.

## Lean 4.36 Modules & Non-ADE Classification Assessment

| Module | Lines | Assessment |
|---|---|---|
| `lakefile.toml` / `lake-manifest.json` / `lean-toolchain` | 7/6/1 | Pure-`Init` isolation confirmed: `packages: []`, single `[[lean_lib]]`, zero `[[require]]`, `leanprover/lean4:v4.36.0`; root module imports only the 4 own modules — zero copied `TrigCReal`/`PiDichotomy` files (also enforced by verifier's `ERR_ENGINE_DUPLICATION` check). |
| `VerifyAxioms.lean` | 272 | 255 `#print axioms` entries = exactly the public decl count; permitted axioms ⊆ {propext, Quot.sound}; live replay reported 0 `Classical.choice`/`sorryAx`/`ofReduce*`/`trustCompiler`. |
| `NonADECoxeterGeo.lean` | 789 | Sound exact algebra: `Z[√2]` norm-obstruction engine (homogenized Chebyshev `chebZSqrt2Hom`, `not_piRational[Sq]ZSqrt2Hom_of_norm_coprime`), `Z[φ]` double-angle reduction, decidable sign checkers with soundness proofs, B_n root count `2n²` and bisector-vs-diagonal (`7n²-24n+16>0` for n≥3), F4 48-root and H3 30-root enumerations with kernel-`rfl` certificates (packing, deep hole, touching counts 4/5/3), minpolys `4y²+4y-7=0` (norm −7), `5u²-20u+16=0`, `9u²-36u+16=0` (norm 16), exact hole hierarchy. |
| `NonADECoxeterVoronoi.lean` | 1267 | Genuine global Weyl-chamber Voronoi optimality, not single-point formulas: `CPoly` normal-form engine proved sound (`cpoly_eq_of_toNF` via `eval_toNF`; `cpoly_eq_sqrt2`/`cpoly_eq_phi` via `reduceSqrt2NF`/`reducePhiNF`), closed Positivstellensatz certs by `rfl`; `B_2`/`B_3`/`B_ge4` chamber cores → `B_n_voronoi_chamber_optimal_creal` (n≥3, arbitrary `rest` via `sumSqList_le_len_mul_sq`) with diagonal attainment `(1,…,1)/√n` (`B_n_diagonal_attained_creal`, constructive `sqrtCReal`, `n·4M²=8`); `F4_voronoi_chamber_optimal_creal` + `F4_deep_hole_attained_creal` at `y=(1,√2−1,√2−1,3−2√2)`, `4r²=(3+2√2)/2`; `H3_voronoi_chamber_optimal_creal` + `H3_unit_sphere_covering_creal` over the Schwarz cone. No off-by-one: B₂ handled separately from the n≥3 core; dichotomy domains `n≥2` consistent. |
| `S249Upgrade.lean` | 1942 | `RealDichotomyClass` non-vacuous; injective ring embeddings `ZPhi`/`ZSqrt2`/`ZPhiSqrt2`→`CReal` packaged as `RingEmbed`s; 7 `isRealPiRational_implies_isPiRational*` bridges; constructive angle constructors (`thetaOfRatCos`, `arccosSqRat_mul_spec`, `thetaCovH4`, …) all with `0≤θ≤π` bounds; 60 numbered upgrades 1–60; `leech_conditional_spherical_creal_pi_defect` (lines ~1786-1810) explicitly retains `hdesign`/`hrat`/`hhi` geometric hypotheses — honest Law-4 partial upgrade; Niven interval step unconditional. |
| `NonADECoxeter.lean` | 696 | I₂(m) m≥3 & G₂ Class I via `cosCReal_antitone_on_0_pi`; B_n=C_n Class I iff n∈{2,4,8} with Voronoi linkage (`B_n_voronoi_optimality_and_attainment`); F₄ unconditional Class II (`cos θ=(2+√2)/4`, minpoly 4y²+4y−7, norm −7 coprime to 2) with D₄ 24-cell Class I contrast; H₃ Class II with `π/10<θ_tri<θ_pent=θ_cov` hierarchy on `CReal`; H₄=V₁₂ Class II; master `all_irreducible_finite_coxeter_pi_dichotomy` covers all 12 families with accurate rank domains (A_n n≥2, B_n/C_n n≥2, D_n n≥3, E₆/E₇/E₈, F₄, G₂, H₃, H₄, I₂(m) m≥3). |

## Verifier, Ledger (203/203), R5 Controls, & PREREG (KG_3_1..KG_3_6) Assessment

- **Verifier (`arm3_verify.py`, 1489 lines):** strict JSON (dup-key hook, finite-float + underflow parse, `parse_constant` rejecting NaN/±Inf, type-strict/copy-sign-aware equality, CRLF rejection), TOCTOU-safe `O_NOFOLLOW` reads with before/after `fstat`, atomic `O_EXCL`+fsync+dir-fsync writes, Lean lexer with nested-comment/raw-string handling and unterminated-construct errors, fail-closed `parse_and_audit_axioms` (unexpected-output rejection, missing-decl rejection, disallowed-axiom rejection), import-root allowlist, forbidden-token scan, hygiene scan (ELF/pyc/weights/CRLF/`.lake`/symlinks/`/home/` leaks). Exact non-ADE oracle uses only `Fraction`/`Decimal(prec=80)` (Machin π, Taylor cos) with both decimal-residual and exact `Q(√2)` algebraic checks — genuine, non-tautological; independently reproduces G₂, B_n n=2..12 classes {2,4,8}, F₄ 48 roots/4 touching/`4y²+4y-7`, H₃ 30 roots/5+3 touching/ordering/minpolys, H₄ `4u²-14u+1`.
- **Ledger:** all 203 entries verified row-by-row against my reads: 59 `DIRECTLY_UPGRADED_TO_UNCONDITIONAL_CREAL` (15 ChebyshevObstruction + 31 Polytopes + 9 RootSystems + 2 Leech + 2 UniversalTheorem, matching S249Upgrade.lean Parts 1–5 numbering 1–60), 1 `PARTIALLY_UPGRADED_EXPLICIT_GEOM_HYP` (`PiDichotomy.Leech.leech_conditional_spherical_pi_defect` → `leech_conditional_spherical_creal_pi_defect`), 143 `ALREADY_UNCONDITIONAL_ALGEBRAIC` with `upgraded_theorem: null`. Every `upgraded_theorem` name exists verbatim in arm3 `VerifyAxioms.lean`; every `source_file_sha256` matches `SOURCE_ANCHOR_MANIFEST.json`; S249 anchor `VerifyAxioms.lean` confirms exactly 203 source names (116+40+31+14+2). No silent downgrades, paraphrases, or missing/extra rows. 102 `NEW_UNIVERSAL_OR_NONADE_THEOREM` entries all present in `VerifyAxioms.lean`.
- **R5 controls:** all 7 hit real validator functions with the exact expected error codes (`ERR_F4_MINPOLY_RESIDUAL`, `ERR_H3_PENT/ TRI_MINPOLY_RESIDUAL`, `ERR_LEDGER_SHA_MISMATCH`, `ERR_LEDGER_COVERAGE_MISMATCH`, `ERR_LEDGER_UPGRADED_MISSING`, `ERR_DISALLOWED_AXIOM`), 10/10 Class-I positive witnesses (A2,A3,A7,B2,B4,B8,D4,D8,E8,G2) never misclassified; zero self-throws.
- **PREREG gates:** `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` match `build_verdict`/`render_stage1_report` templates field-for-field (KG_3_1..KG_3_6 all `passed: true`, scope `in_script`; `overall_pass: true`; `verification_mode: live_lean`); `--static-only --check` fails closed (`ERR_VERDICT_PARITY`, exit 2) per the isolated pre-audit run; anchor SHAs (PREREG `7245a565…`, manifest `42967a52…`, S249 7/7, arm1 10/10) all consistent with on-disk copies read here.

Bottom line: the arm's claims survive adversarial reading — pure-`Init` isolation, 255/255 axiom-pure declarations, genuine global Voronoi optimality for B_n/F₄/H₃, the disclosed H₃ preregistration correction, the honest Leech partial upgrade, exact 203/203 ledger accounting, and a fail-closed verifier with domain-valid R5 controls.
```
