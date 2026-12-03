# `Foundation-0/ground0` Wave B Preparation & Remediation Status (`S250` + `S244` + `S260A2`)

- **Prepared By:** `@g0-wave-b-prep` (CPU-only, 0 GPU/weights, 0 `git push`, 0 `gh pr create`)
- **Timestamp (UTC):** `2026-12-02T16:00:00Z`
- **Reference Plan:** `$HOME/Projects/expedition/scratch/GROUND0_REGISTRATION_PLAN.md`
- **Wave B Scope:** `S250 ContinuumCore` (`444` decls) + `S244 LatticeIsotropy` (`237` decls) + `S260 Arm 2` `S243S244Upgrade` (`190` decls)

---

## 1. Executive Summary

| Package | Decls (`4.36.0`, Pure-`Init`) | Current Status | Sealed Anchor Constraint | Next Action Before `SOP-14` / `ground0` PR |
|---|---:|---|---|---|
| **`S250` `ContinuumCore`** | **`444`** (`213 RatQ + 122 ConstructiveReal + 18 SinEnclosure + 91 ContinuumBridge`) | **R2-AUDIT-READY** (all `H1`, `M1..M5`, `L1..L6`, `.lake/` purged, `3x -I`, `176/176` mutate, `audit-check PASS`) | **0 anchor mutations** (`6/6` `.lean` SHAs still match `S259 Arm C` & `S260 SOURCE_ANCHOR_MANIFEST.json`) | Run blinded **R2** external CLI audit (`0 P0 / 0 P1`), then stage `Foundation-0/continuum/packages/continuum-core/` |
| **`S244` `LatticeIsotropy`** | **`237`** (`124 ZPhi + 27 Chebyshev + 16 V120 + 39 FourDesign + 31 V720`) | **BLOCKED IN-PLACE** by Peer B `0C/3H/9M/8L` (`AUDIT-S244-R2-PEER-B.md`); `.lake/` on disk (`audit-check` FAIL `1 undecodable`) | **ALL `7/7` `.lean` files SHA-256-locked** by `S260` `SOURCE_ANCHOR_MANIFEST.json`, `arm2_verify.py`, & `THEOREM_UPGRADE_LEDGER_S243_S244.json` | Remediate `3H/9M/8L` in a **clean public staging copy** (`packages/lattice-isotropy-v120/`) leaving `track-s244-*` untouched; run R3 audit |
| **`S260A2` `S243S244Upgrade`** | **`190`** (`1 propext`, `189 [propext, Quot.sound]`) | **SEALED R1 `PASS`** (`0 P0 / 0 P1 / 6 P2`; `AUDIT_S260_Q128_ARM2_R1.md`) | Imports `LatticeIsotropy` (`V720Covering`, `V120Geometry`, `ChebyshevObstruction`, `ZPhi`); **`0` symbols from `FourDesignIsotropy`** | Stage `packages/schur-lattice-creal-upgrade/` against staged `../lattice-isotropy-v120` (aligning any H1 symbol renames in lockstep) |

---

## 2. Pillar 1 — `S250 ContinuumCore` (`444` decls) R2-Ready Closure

### 2.1 Root-Cause Diagnosis Before Remediation
Post-R1 Lean hardening (`SinEnclosure.lean` + `ConstructiveReal.lean` + `ContinuumBridge.lean` + `RatQ.lean` + `ContinuumCore.lean` + `VerifyAxioms.lean` = `444` decls) and the rewritten `core/continuum_core_gate.py` (`677` lines) were already sealed into `S259 Arm C` and `S260 SOURCE_ANCHOR_MANIFEST.json`, while the remaining track files had not been synchronized:
1. Stray `core/.lake/` build directory existed on disk (`audit-check` undecodable `.olean`/`.ilean` failure).
2. `core/verify_continuum_core.py` (`898` lines) did **not** import `continuum_core_gate.py` (`M3`), duplicated stale `/-.*?-/` regexes and `audited >= 250` (`M4`), ran `lake build` directly inside `core/` (recreating `.lake/`), failed immediately under `--skip-lean` (`ERR_TIER0_LEAN_FILE_COUNT: expected 5 .lean files, got 6`), lacked `SinEnclosure` (`sinPartial`, `steklovCouplingAt`) and `RegReal` checks (`H1`, `L4`), and targeted early input guards in 5/10 R5 controls (`L5`).
3. `core/test_continuum_core_r5.py` (`188` lines) targeted the stale `230`-line `continuum_core_gate.py` API (`ModuleNotFoundError` under `-I`, missing `iinv`, mismatched `audit_tier1_manifest` and `audit_verify_axioms_stdout` signatures).
4. `LICENSE` had placeholder line 189 (`L1`), `analytic-bridge/lakefile.toml.spec` used unpinned `rev = "v4.36.0"` (`L3`), `analytic-bridge/TIER1_MANIFEST.json` had stale schema/keys vs `continuum_core_gate.py` and third-party/internal identifiers (`L2`), `analytic-bridge/README.md` overclaimed the `ImportGraph` model (`M5`), and `CONTINUUM_CORE_RECEIPT.md` still reported `294` decls and internal IDs (`L2`, `L6`).

### 2.2 Remediations Applied (Zero Mutation to the 6 Sealed `.lean` Anchors)
- **Hygiene & `.lake/` Purge:** Removed `$HOME/Projects/expedition/track-s250-continuum-core-option2/core/.lake/`. Verified `0` `.lake`, `0` `__pycache__`, `0` `.pyc`/`.olean`/`.ilean`/`.so`/`.o`/ELF binaries, `0` symlinks, and `0` CRLF bytes.
- **`M3` + `M4` + `H1`/`L4`/`L5` (`core/verify_continuum_core.py`, `670` lines):**
  - Rewritten to import `continuum_core_gate` directly (zero duplicated gate logic; works under `python3 -I -B`).
  - Enforces strict JSON (`object_pairs_hook` dup-key reject, `_reject_float`, LF-only UTF-8), workspace cleanliness (`.lake`/`__pycache__`/ELF/symlinks/home paths), SPDX headers on all `.lean` & `.py` files, exact `6`-file Lean layout, `444` public declarations (`213 + 122 + 18 + 91`), import-graph parity against `ContinuumBridge.coreModuleNames`/`coreImportTable`, and **isolated temporary-directory `lake build` (`12/12` jobs, `0` warnings) + `lake env lean VerifyAxioms.lean` (`444/444` exact name-set equality)**.
  - Exercises `SinEnclosure` (`15` `check_sin_bracket` checks + `324` `steklov_coupling_at`/`check_coupling_enclosed` checks across `k=2,3,4` and `k >= N0`), `RegReal` (`regreal_add`, `regreal_neg`, `check_regular`), 8-step lumpability (`check_lumpable_rows`, `chain_apply`, `block_lift`, `lump_step`, `check_lift_matches_quotient`), `24` $D_4$ roots, `6` Krein boost steps, and `14/14` deep semantic negative controls.
- **`M3` Mutation Suite (`core/test_continuum_core_r5.py`, `512` lines):** Rewritten to cover every guard, edge boundary, parser, and AST/comment branch of `core/continuum_core_gate.py` under `3x -I`.
- **`L1` / `L2` / `L3` / `M5` / `L6` (`LICENSE`, `analytic-bridge/*`, `CONTINUUM_CORE_RECEIPT.md`):**
  - `LICENSE`: filled line 189 (`Copyright 2026 The ContinuumCore Authors`).
  - `analytic-bridge/lakefile.toml.spec` + `TIER1_MANIFEST.json`: pinned `mathlib4` `v4.36.0` to exact 40-hex commit SHA `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (verified via `git ls-remote https://github.com/leanprover-community/mathlib4.git refs/tags/v4.36.0`) and aligned schema (`continuum_core.lean_tier_manifest.v1`) and clean-room keys with `continuum_core_gate.py`.
  - Scrubbed internal IDs (`track-s250*`, `Wave-33`, `STRIKE-*`, `LOCK-C*`, `Law-4/5`, `N0/N1`, `Foundation-0`, `aletheia.*`, third-party repo names) across all non-Lean files (`README.md`, `BRIDGE_SPEC.md`, `TIER1_MANIFEST.json`, `CONTINUUM_CORE_RECEIPT.md`, `*.py`) and aligned `CONTINUUM_CORE_RECEIPT.md` to `444` decls and exact observed results.

### 2.3 Observed Live Verification (Post-Edit)
- **Sealed Anchor Check (`SOURCE_ANCHOR_MANIFEST.json` `S250`):** `6 / 6` `.lean` files match byte-for-byte (`mismatches: 0`):
  - `ContinuumCore/ConstructiveReal.lean`: `5ed4f097230370a342fd4b3f5e6176bc692176436af7e556849e5c9729a8fce0`
  - `ContinuumCore/ContinuumBridge.lean`: `a872dd097de500836124d233452419512c8cac9a0efff75dea1c0e7c7c2036cc`
  - `ContinuumCore/RatQ.lean`: `3f7b726235a34085acf7916bb00b2715b8a331c918228500d9eee1a4238b2143`
  - `ContinuumCore/SinEnclosure.lean`: `a7b939b460aae9b0e70f2da211857143a2411c4caa3dea3c94258053648a078e`
  - `ContinuumCore.lean`: `37f8a7debfd0400c535838728d3f92d32a1034c8e7086f8471a2838d18d932be`
  - `VerifyAxioms.lean`: `2c647b35894df3292b5a2532742fc0f409a96e17bb3a1ef6d2f6ca11c2998195`
- **Isolated Live Lean 4.36.0 Build & Axioms:** `lake build` `PASS` (`12/12` jobs, `0` warnings); `VerifyAxioms.lean` `PASS` (`444/444` exact match: `40 [] + 18 [propext] + 1 [Quot.sound] + 385 [propext, Quot.sound]`).
- **`3x -I` Parity (`verify_continuum_core.py`):** Byte-identical `RC=0` across `-I -B`, `-I -O -B`, `-I -B -W error` (`stdout_sha256: 0513f750b364652cc3273da05d224e14b239234809fca9b9684822ab2c1d25f8`, `intervals=225`, `sin_enclosure=15+324`, `steklov=80`, `bruhat=20+40`, `bridge_pts=328+64`, `neg_controls=14/14`, `lean_audited=444`).
- **Uncapped Mutation Testing (`mutate --max-mutants 0` on `core/continuum_core_gate.py` via `core/test_continuum_core_r5.py`):** **`176 / 176` killed (`100.0%`, `0` survivors)**; `test_continuum_core_r5.py` `3x -I` `PASS`.
- **`aletheia audit-check` (with `--safety-scan --include-host-hygiene --strict-ancestors --lean-audit --allow-project-import ContinuumCore --scripts core/verify_continuum_core.py core/test_continuum_core_r5.py`):** **`PASS`** (`files_scanned=19`, `lean_files_checked=6`, `r4_scripts_passed=2/2`, `0` findings).

---

## 3. Pillar 2 — `S244 LatticeIsotropy` (`237` decls) & `S260A2` (`190` decls) Import Linkage

### 3.1 Exact Dependency & Anchor Lock Analysis
1. **Sealed SHA-256 Lock:** `track-s260-trigcreal-unconditional-upgrade/SOURCE_ANCHOR_MANIFEST.json` (`arm2_verify.py:741-755`) and `THEOREM_UPGRADE_LEDGER_S243_S244.json` (`237` `S244` rows) pin exact SHA-256 digests of **all `7/7` `.lean` files** in `track-s244-lattice-isotropy-v120-pi-defect/` (`0` mismatches verified on disk). Editing any `.lean` file in `track-s244-*` directly invalidates `S260A2`.
2. **Direct Lean Import Linkage (`S244Upgrade.lean` -> `LatticeIsotropy`):**
   - `arm2_s243_s244_upgrade/Lean/S243S244Upgrade/S244Upgrade.lean:22` executes `import LatticeIsotropy` and `open LatticeIsotropy`, matching `87` declaration names across `ZPhi.lean` (`40`), `ChebyshevObstruction.lean` (`31`), `V120Geometry.lean` (`7`), and `V720Covering.lean` (`9`) (and **`0`** declarations from `FourDesignIsotropy.lean`).
   - Specifically, `S244Upgrade.lean` calls ALL `16` upgraded theorems by exact name, including **Peer B's H1 targets**:
     - `v720_global_covering_bound_exact` (`S244Upgrade.lean:1798`)
     - `partC_v720_global_covering_tight_and_pi_defect` (`:1812`)
     - `v120_v600_complementary_pi_over_6_duality` (`:1685`)
     - `v120_covering_gap_and_minpoly_exact` (`:1614`)
     - Plus `v720_cov_double_minpoly_exact`, `v720_covering_chebyshev_obstruction`, `v720_covering_no_monic_root`, `v720_cosSq_to_double_angle_exact`, `v120_rational_packing_vs_irrational_covering_pi_defect`, `v120_covering_chebyshev_obstruction`, `v600_packing_chebyshev_obstruction`, `v120_packing_chebyshev_exact`, `v120_tetrahedron_covering_cosSq_exact`, `v120_quad_4_2_neg11_non_integral`, `v600_quad_4_neg2_neg11_non_integral`, `zphi_half_non_even_no_monic_root`, and carrier/helper symbols (`ZPhi`, `ZPhiSqrt2`, `Vec4ZPhi`, `Vec4S2`, `chebC`, `evalClearedZPhi`, `evalClearedS2`, `conePoint`, `bisW1`, `certForm`, `ray0`, `ray3`, `v720CosSqNum`, `v720CovDoubleNum`, `v120CovDoubleNum`, `v600PackDoubleNum`, `tetSum`, `tetV1`).
3. **Why In-Place `3H` Remediation Was Properly Deferred:** `S244` Peer B `H1` attacks the exact names imported by `S260A2`, and `H2`/`H3` modify `FourDesignIsotropy.lean` whose SHA-256 is locked by `SOURCE_ANCHOR_MANIFEST.json`. **Remediation MUST occur in a dedicated Wave B public staging directory** (e.g. `packages/lattice-isotropy-v120/` + `packages/schur-lattice-creal-upgrade/` for `Foundation-0/continuum`), keeping `track-s244-*` untouched as `S260A2`'s historical anchor.
4. **Stray Build Artifact Note:** `track-s244-lattice-isotropy-v120-pi-defect/.lake/` currently remains on disk (`audit-check` returns `FAIL: 1 undecodable, 5 skipped`), though `arm2_verify.py` builds in `/tmp` and passes unaffected. Do not copy `.lake/` into public staging.

### 3.2 Surgical Staging Remediation Checklist for `S244` (`0C / 3H / 9M / 8L`)

Apply ALL items below inside the **clean public staging copy** `packages/lattice-isotropy-v120/` (and lockstep `packages/schur-lattice-creal-upgrade/` for `S260A2` CI linkage):

#### High Findings (`3H` — Release Blockers)
1. **H1 — Source-level theorem names & docstrings vs algebraic scope** (`V720Covering.lean:588`, `ChebyshevObstruction.lean:1040`, `V120Geometry.lean:772`):
   - *Fix:* Rename over-broad Lean declarations and update module docstrings to match what pure `Init` actually proves:
     - `v720_global_covering_bound_exact` $\to$ `v720_chamber_cone_covering_bound`
     - `v720_cov_double_minpoly_exact` $\to$ `v720_cov_double_annihilating_quartic`
     - `v120_v600_complementary_pi_over_6_duality` $\to$ `v120_v600_algebraic_complementarity_identities`
     - `*_pi_defect` / `v120_rational_packing_vs_irrational_covering_pi_defect` / `partC_v720_global_covering_tight_and_pi_defect` $\to$ `*_chebyshev_obstruction` / `v120_packing_vs_covering_chebyshev_obstruction` / `partC_v720_chamber_tight_and_chebyshev_obstruction`
   - *`S260A2` Lockstep:* Update the staged `packages/schur-lattice-creal-upgrade/S243S244Upgrade/S244Upgrade.lean` references (and staged `lakefile.toml` `[[require]] path = "../lattice-isotropy-v120"`) to the renamed `LatticeIsotropy` identifiers (`S260A2`'s `creal_*` theorems ALREADY discharge the real $\mathbb{R}/\pi/\cos$/Niven half!).
2. **H2 — `HyperoctahedralShell4` & Zener predicate degeneracy / general `hM` assumption** (`FourDesignIsotropy.lean:44, 49, 188, 418`):
   - *Fix:* Require `0 < beta` (or `0 < S_card ∧ 0 < R2 ∧ 0 < beta`) in a non-degenerate `NonDegenerateShell4` / Zener predicate so `alpha = beta = 0` is excluded; define explicit cleared Zener numerator/denominator (`2 * beta = alpha - beta` only when `beta > 0`); rename `HyperoctahedralShell4` $\to$ `FourthMomentBalance` and `zener_isotropy_iff_four_design` $\to$ `zener_balance_iff_moment_proportions` so docstrings/names state clearly that `shell_quartic_sum` assumes moment tensor `hM` (discharged explicitly for $D_3/D_4$, `V120`, and $E_8$ below). *(`0` impact on `S260A2`.)*
3. **H3 — `E_8` nodup/full odd-moment theorem & `Leech` hard-coded formulas** (`FourDesignIsotropy.lean:1053, 1843, 1854, 1877`):
   - *Fix:* Add `twoE8Shell_nodup` (`twoE8D8Part`/`twoE8SpinorPart` disjointness since `2 ∣ coord` vs odd `±1`) + combined `e8_odd_moment_zero` covering both orbits; rescope `leech24_four_design_zener_isotropic_from_golay` & `partB_all_n_four_design_zener_isotropy` names/statements to `leech24_conway_sloane_shape_eval_from_golay` & `partB_shell_balance_and_finite_checks` (explicitly noting full 196,560-vector enumeration lives in Python). *(`0` impact on `S260A2`.)*

#### Medium Findings (`9M`)
4. **M1 (`VerifyAxioms.lean:6`, `verify_strike1.py:1178`):** Document in `VerifyAxioms.lean` that `#print axioms` enforcement occurs via live `verify_strike1.py` stdout checks; make `--static-lean` label output explicitly as `STATIC_SKIPPED_AXIOM_EXECUTION` (never claiming live axiom clearance).
5. **M2 (`V120Geometry.lean:742, 754`):** Rename `v120_circumcenter_global_optimality` $\to$ `v120_single_circumcenter_voronoi_optimality` (update `S244Upgrade.lean` if referenced — currently unreferenced by `S244Upgrade.lean`) and state "single regular tetrahedral cell circumcenter".
6. **M3 (`V720Covering.lean:693`):** Add `v720S2 := v120S2 ++ v600S2`, prove `v720S2.length = 720` and `v720S2_nodup` (all `v120S2` entries have `v=0` or `u` even? Actually `2 * v120` has `sqrt2`-part `= 0`, whereas `sqrt2 * v600` has `u`-part `= 0` and nonzero `v`-part, so disjointness is trivial!), and state `0 ≤ Vec4S2.dot x ray0` / `ray3` directly in the covering theorem.
7. **M4 (`FourDesignIsotropy.lean:498, 724, 934`):** Prove `shellMoment4 (dnRootList n) = dnMoment4 n` for all `n` (or generalize `d3`/`d4` equivalence lemma to `dnMoment4`), package full directional `v120_quartic_isotropic` using `shell_quartic_sum` + `v120_four_design_zener_isotropic`, and explicitly state degrees 1–3 vanish by signed symmetry.
8. **M5 (`verify_strike1.py:362, 946`):** Add cross-reference note in Python printouts that `q <= 30` / `q <= 24` are finite spot-checks accompanying the Lean $\forall q \ge 1$ proofs (avoiding universal phrasing in Python logs).
9. **M6 (`verify_strike1.py:964, 983`):** Validate in-code inside `arctan_bounds` / `cos_bounds` that alternating term magnitudes are strictly positive/decreasing, endpoints satisfy `0 < cos_hi_upper` and `0 < cos_lo_lower` before squaring, and `verify_angle_enclosure` independently validates caller `pi_bounds` against Machin's bounds (or removes unvalidated caller override).
10. **M7 (`verify_strike1.py:738, 914, 1009`):** Clean up line 745 (`+ code_weights.get(n2, 0) * 1 * (n4 == 1)` dead `n4=1` term for `n2=4` -> check exact `weights.get(4, 0) == 0` explicitly via `require`), and clarify Part C Python summary as finite cone samples + matrix positivity while Lean certifies the full $\mathbb{Z}[\phi, \sqrt{2}]_{\ge 0}$ chamber.
11. **M8 (`test_strike1_r5.py:101`, `verify_strike1.py:248`):** Replace parameter-knob negatives (`V120_KISSING`, `V600_CELL_PENTAGONS`, `B_V120`, `E8_MOMENTS`, `MOD151_*`, `C_*`) with mutated geometric/matrix data; add direct negative/boundary tests for `QPhi.inv(0)`, `QPhiS2.inv(0)`, `frac_inv(0)`, builders, vector length mismatches, `q_max=0`, Golay row `-1`, quadratic `a<0`, and `121`-vertex $V_{120}$.
12. **M9 (`test_strike1_r5.py:52`, `verify_strike1.py:1132`, receipt `:42`):** Refactor `test_*.py` into `pytest`-compatible zero-arg functions (`@pytest.fixture` or helper call), test `verify_leech_196560` without bypassing `build_leech_min_vectors`, test `default_run_cmd` against a real temp command, and reword receipt `:42` from `"17250 odd monomials computed directly"` to `"sign-flip invariance proved across all 1,059 unsigned classes and 17,250 odd monomials, plus direct summation on 3 representative odd monomials"`.

#### Low Findings (`8L`)
13. **L1 (`ZPhi.lean:113`):** Export `ZPhi.conj_add`, `ZPhi.conj_mul`, `ZPhi.norm_mul` + `ZPhiSqrt2.conj` / `norm`.
14. **L2 (`README.md:13`):** Change `"positive-entry"` to `"entrywise nonnegative"` (since `certMatrix_D0` has zeros).
15. **L3 (`V720Covering.lean:14`):** Change header `"7 orbits: ... + 192"` to `"8 orbits: 24 + 64 + 64 + 64 + 96 + 96 + 96 + 96 = 600"` matching `Orbit1..Orbit7b`.
16. **L4 (`ATTRIBUTION.md:7`):** Add primary bibliographic citations for Golay (1949), Leech (1967), Chebyshev (1854/1859), Gauss (1801), and Machin (1706) / Taylor (1715).
17. **L5 (`verify_strike1.py`, `test_strike1_r5.py`, `STRIKE1_RECEIPT.md`):** Rename staged files to clean public names (`verify_lattice_isotropy.py`, `test_lattice_isotropy.py`, `VERIFICATION_RECEIPT.md`) to purge `_r5` / `strike1` / `STRIKE1` internal codenames (mandatory for `ground0` / `SOP-14` hygiene!).
18. **L6 (`test_strike1_r5.py:86, 163, 188, 398`):** Remove unused dead setups (`v120_big`, `v120_deg`, `ca`, `cb`, `d4`, `src`).
19. **L7 (`verify_strike1.py:287, 1266`):** Enforce `require(x.a.denominator == 1 and x.b.denominator == 1, "Z_NOT_INTEGRAL")` inside `zvec`, avoid `{len}/{len}` self-referential count, and add top-level negative controls for remaining validator families.
20. **L8 (`test_strike1_r5.py:337`):** Verify under real test execution (and add explicit guard isolation) that `CERT_M3_NEGATIVE` is triggered directly rather than pre-empted by `C_BISECTOR_OFFSETS` or `C_EQUAL_NORM_16`.

---

## 4. Recommended Wave B Execution Order

1. **Wave B1 (`S250` `444` decls):** Dispatch blinded external **R2** audit on `$HOME/Projects/expedition/track-s250-continuum-core-option2/` (`0 P0 / 0 P1` expected). On PASS, stage clean `packages/continuum-core/` in `Foundation-0/continuum` (without duplicate `codeql.yml`, since default setup is `configured`) and register `continuum-core-constructive-limits` (`444`, `N1`) in `Foundation-0/ground0` topic `02-continuum-foundations-and-constructive-limits`.
2. **Wave B2 (`S244` `237` decls + `S260A2` `190` decls):** Clone `track-s244-*` into a clean public staging directory `packages/lattice-isotropy-v120/` (leaving `track-s244-*` untouched as `S260A2`'s sealed anchor), execute the §3.2 `3H/9M/8L` checklist alongside lockstep staging of `packages/schur-lattice-creal-upgrade/` (`S260A2`), clear blinded R3 (`S244`) + public CI build (`lattice-isotropy-v120` -> `schur-lattice-creal-upgrade`), and register both in `Foundation-0/ground0` (`+190` `S260A2` [`03-steklov-schur-and-spectral-galois-descent`], plus `+237` if `S244` is indexed).

