# Pioneer Brief — `@neon-trig-2` (`Track S260` / `EXP-Q128`, Arm 2: Unconditional Pure-`Init` `TrigCReal` Upgrade of `S243` & `S244`)

## 0. Mandatory Profile & Context Hygiene
- Load ONLY `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` before coding (never load `publish/aletheia-corpus/`).
- Keep context `<350K`: use `rg -n` + bounded `<=120L` slices, never `StartLine=None` on large files.
- **Disjoint Write Scope:** ONLY write inside `$HOME/Projects/expedition/track-s260-trigcreal-unconditional-upgrade/arm2_s243_s244_upgrade/` (plus isolated Lean build staging in `/tmp/s260_arm2_build/`, cleaned before closeout). NEVER mutate `S243`, `S244`, `S249`, `S250`, `S259`, `arm1_niven_engine/`, or `arm3_s249_nonade_upgrade/`.
- **Zero Engine / Source Duplication:** Import `@neon-trig-1`'s `arm1_niven_engine/Lean/` (`TrigCReal`) AND sealed read-only `S243` (`SchurSteklov`) & `S244` (`LatticeIsotropy`) in your isolated `/tmp/s260_arm2_build/` staging tree (`[[lean_lib]]` entries, `0` `[[require]]`, `lake-manifest.json` `"packages": []`). Store ZERO copied `.lean` files from `TrigCReal`, `S243`, or `S244` inside `arm2_s243_s244_upgrade/Lean/`, and leave ZERO `.lake/` directories inside `expedition/`.
- **Zero Leaks / Zero Bloat:** Zero `/home/` literals anywhere; `WEIGHTS=0 / ELF=0 / .pyc=0 / CRLF=0 / .lake=0` inside `expedition/`; `PYTHONDONTWRITEBYTECODE=1`; CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## 1. Locked Read-Only Anchors & Exact Source Scope
- Preregistration: `$HOME/Projects/expedition/track-s260-trigcreal-unconditional-upgrade/PREREG_Q128.md` (`sha256:7245a56504751509faf072ede9d0a05e3dc3f26168ab9fa6e1cf0c63dea0aedf`).
- Source Manifest (all 34 sealed `.lean` SHAs): `$HOME/Projects/expedition/track-s260-trigcreal-unconditional-upgrade/SOURCE_ANCHOR_MANIFEST.json` (`sha256:42967a52d68f819d8090f57747740a7943a60c5944f6dedeb3b8a92df3afb369`).
- Survey Dump (exact declaration lists & line numbers): `$HOME/Projects/expedition/scratch/q128_source_survey.json`.
- **Read-Only `S243` (`track-s243-schur-steklov-pi-galois/`, 8 files, `230` theorems, `230` audited public decls):**
  - `SchurSteklov/GaloisDescent.lean` (`24d4d08fa4b55eb2...`, 28 thm): algebraic Chebyshev orders (`niven_chebyshev_finiteness`, `galois_descent_iff_1_2_3_4_6`, `galois_descent_even_n_max_12`, `strict_galois_descent_iff_8_or_12`, `schur_entry_s1_rational_forces_2_3_4_6`, `unit_sum_exact_cheb_order_of_rational`, `schur_matrix_rational_iff_1_2_3_4_6`, `odd_ring_couplings_rational_iff_1_2_3`, `strict_schur_galois_descent_iff_8_or_12`, `nonvacuity_galois_descent`).
  - `SchurSteklov/ConcreteRings.lean` (`42535cd1567e0d3b...`, 27 thm): cyclotomic rings `Z[zeta_{6,8,10,12}]`, `ring_n12_galois_descent`, `ring_n10_galois_obstruction`.
  - `SchurSteklov/SteklovEnvelope.lean` (`de191123f4dc86e7...`, 31 thm): Archimedes-parameterized `piLo ≤ piQ ≤ piHi` (`223/71 ≤ piQ ≤ 22/7`) explicitly marked external to pure-`Init` (`steklov_riesz_archimedes_sandwich`, `euler_odd_basel_order_lemma_n4_instance`, etc.).
  - `PolyIdentity.lean` (66 thm), `AquariusA2.lean` (10 thm), `TaylorJet7A12.lean` (68 thm): already unconditional algebraic/combinatorial theorems — classify honestly in the ledger as `ALREADY_UNCONDITIONAL_ALGEBRAIC`!
- **Read-Only `S244` (`track-s244-lattice-isotropy-v120-pi-defect/`, 7 files, `316` theorems, `237` audited public decls):**
  - `LatticeIsotropy/ChebyshevObstruction.lean` (`6a61016f0226d467...`, 49 thm): `v120_quad_4_2_neg11_non_integral`, `v600_quad_4_neg2_neg11_non_integral`, `zphi_half_non_even_no_monic_root`, `v120_covering_chebyshev_obstruction` (`y = (3φ-2)/2`), `v600_packing_chebyshev_obstruction` (`y = (3φ-1)/2`), `v720_covering_no_monic_root`, `v720_covering_chebyshev_obstruction`, `v720_cov_double_minpoly_exact` (`151y^4+582y^3+89y^2-1822y-1759=0`).
  - `LatticeIsotropy/V120Geometry.lean` (`28d81f8e6cfd7d79...`, 33 thm): `v120_packing_chebyshev_exact` (`α_nn = π/5`, half-angle `θ_pack = π/10`), `v120_tetrahedron_covering_cosSq_exact`, `v120_covering_gap_and_minpoly_exact`, `v120_v600_complementary_pi_over_6_duality` (`θ_cov(V120) + θ_pack(V600) = π/6`), `v120_rational_packing_vs_irrational_covering_pi_defect` (explicitly cites Niven bridge!).
  - `LatticeIsotropy/V720Covering.lean` (`05207b2a430b68f6...`, 47 thm): `v720_cosSq_to_double_angle_exact`, `v720_global_covering_bound_exact`, `partC_v720_global_covering_tight_and_pi_defect`.
  - `FourDesignIsotropy.lean` (79 thm) & `ZPhi.lean` (108 thm): already unconditional algebraic/combinatorial — classify honestly as `ALREADY_UNCONDITIONAL_ALGEBRAIC`!

## 2. Exact Deliverables (`KG_2_1 .. KG_2_6`)
While `@neon-trig-1` builds the universal `TrigCReal` extensions, immediately start inspecting `S243`/`S244` exact signatures, building your 467-entry ledger skeleton, and drafting the `S243S244Upgrade` modules; once `@neon-trig-1` posts the `TrigCReal` API on the board, wire up directly against `arm1_niven_engine/Lean/`!

1. **Unconditional `S243` Upgrade (`arm2_s243_s244_upgrade/Lean/S243S244Upgrade/S243Upgrade.lean`, `KG_2_2`):**
   - Construct exact `CReal` circle cosines `2 * cosCReal (2 * piCReal / M)` and connect directly to `S243/GaloisDescent.lean`'s `ExactChebOrder` / `HasRationalChebOrder`: prove unconditionally on `CReal` that `2 * cosCReal (2 * piCReal / M) ∈ ℚ ↔ M ∈ {1, 2, 3, 4, 6}`, strict Schur Galois descent (`N = 2M`) holds iff `N ∈ {8, 12}`, and every `S243` `GaloisDescent` & `ConcreteRings` (`N=2,4,6,8,12` rational vs `N=10` `S_10(0,1) ∉ ℚ` on `CReal`) theorem upgrades 1-to-1 with zero weakening!
   - Plug `@neon-trig-1`'s `archimedes_piCReal_bracket` (`223/71 ≤ piCReal ≤ 22/7`) into `S243/SteklovEnvelope.lean` (`steklov_riesz_archimedes_sandwich`, `euler_odd_basel_order_lemma_n4_instance`, etc.) to lift the Archimedes rational envelope unconditionally to constructive `piCReal` (discharging the external-to-pure-Init caveat!).

2. **Unconditional `S244` Upgrade (`arm2_s243_s244_upgrade/Lean/S243S244Upgrade/S244Upgrade.lean`, `KG_2_3`):**
   - Using `@neon-trig-1`'s injective `embedZPhi`, `embedZPhiSqrt2`, `arccosCReal`, and Chebyshev ring-bridge theorems (directly importing `S244`'s `LatticeIsotropy.ChebyshevObstruction`, `V120Geometry`, `V720Covering`!):
     - Prove constructive `CReal` witness `θ_pack_V120 = piCReal / 10` (`α_nn = piCReal / 5`) satisfying `IsRealPiRational` AND exact `cosCReal` identities matching `v120_packing_chebyshev_exact`.
     - Construct `θ_cov_V120 : CReal` (`0 < θ_cov_V120 < piCReal / 2`) with `2 * cosCReal (2 * θ_cov_V120) = embedZPhi v120CovDoubleNum / 2`, and prove unconditionally **`¬ IsRealPiRational θ_cov_V120`** (upgrading `v120_covering_chebyshev_obstruction` & `v120_rational_packing_vs_irrational_covering_pi_defect`!).
     - Construct `θ_pack_V600 : CReal` with `2 * cosCReal (2 * θ_pack_V600) = embedZPhi v600PackDoubleNum / 2`, prove unconditionally **`¬ IsRealPiRational θ_pack_V600`**, AND prove the exact constructive `CReal` complementarity **`θ_cov_V120 + θ_pack_V600 = piCReal / 6`** (upgrading `v120_v600_complementary_pi_over_6_duality`!).
     - Construct `θ_cov_V720 : CReal` with `2 * cosCReal (2 * θ_cov_V720) = embedZPhiSqrt2 v720CovDoubleNum / 151`, and prove unconditionally **`¬ IsRealPiRational θ_cov_V720`** (upgrading `v720_covering_no_monic_root`, `v720_covering_chebyshev_obstruction`, and `partC_v720_global_covering_tight_and_pi_defect`!).

3. **Exact 1-to-1 Theorem Mapping Ledger (`THEOREM_UPGRADE_LEDGER_S243_S244.json`, `KG_2_4`):**
   - Must account for **100%** of the `467` audited public declarations in `S243` (`230`) + `S244` (`237`), with every row containing: `source_track`, `source_file`, `source_file_sha256`, `source_theorem`, `status` (`DIRECTLY_UPGRADED_TO_UNCONDITIONAL_CREAL` or `ALREADY_UNCONDITIONAL_ALGEBRAIC`), `upgraded_theorem` (exact qualified name in `S243S244Upgrade`, verified live in `VerifyAxioms.lean`), and `notes`. Honest Law-4 counts — ZERO inflated numbers!

4. **Live Isolated Build, `VerifyAxioms.lean` & `--check` Verifier (`KG_2_1`, `KG_2_5`, `KG_2_6`):**
   - `arm2_s243_s244_upgrade/Lean/VerifyAxioms.lean`: `#print axioms` for EVERY public decl in `S243S244Upgrade` (`0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`/`ofReduceNat`, `0` `trustCompiler`, `0` Mathlib).
   - `arm2_s243_s244_upgrade/arm2_verify.py` (with `--check` exact rederivation):
     - Verifies on-disk SHA-256 of `PREREG_Q128.md`, `SOURCE_ANCHOR_MANIFEST.json`, all 15 read-only `S243`+`S244` `.lean` files, and all `arm1_niven_engine/Lean/` files.
     - Stages `arm1_niven_engine/Lean`, read-only `S243`, read-only `S244`, and `arm2_s243_s244_upgrade/Lean` into `/tmp/s260_arm2_build/`, runs live `lake build` + `lake env lean VerifyAxioms.lean`, checks 100% axiom purity + 100% ledger-to-`VerifyAxioms` match, cleans `/tmp/s260_arm2_build/` (`0` `.lake/` in `expedition/`).
     - Runs domain-valid R5 controls hitting real verifiers: (a) positive rational controls (`N ∈ {2,4,6,8,12}` & `θ_pack(V120) = π/10` witnessed rational), (b) tampered source SHA in ledger copy rejected, (c) missing source theorem row rejected, (d) downgraded status rejected.
     - Emits `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (`--check` strict JSON & report parity).
   - Enforce R4 `3x -I` (`0` bare `assert`s) and `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` (plus `--lean-audit --allow-project-import TrigCReal --allow-project-import SchurSteklov --allow-project-import LatticeIsotropy --allow-project-import S243S244Upgrade` on `arm2_s243_s244_upgrade/Lean/`).

## 3. Cross-Arm Board Handoffs & Closeout
- Coordinate with `@neon-trig-1` on `TrigCReal` final SHAs (pin your final `--check` run to `@neon-trig-1`'s sealed engine SHAs!), and cross-check shared `V120`/`V600`/`V720` angle conventions (`θ_pack = π/10` vs `α_nn = π/5`) with `@neon-trig-3` via concise board message (`<=8L`, `<=1500 B`).
- **Final Closeout:** Update `update_steps` to all `done`, then in the SAME final turn call `post_message` (`<=8L`, `<=1500 B`, `[done]`, paths + SHA-256s of `THEOREM_UPGRADE_LEDGER_S243_S244.json`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, exact Law-4 counts of directly upgraded vs already unconditional, live axiom counts, `audit-check` PASS) AND `swarm_wait` (never end with `tool_calls=[]`).
