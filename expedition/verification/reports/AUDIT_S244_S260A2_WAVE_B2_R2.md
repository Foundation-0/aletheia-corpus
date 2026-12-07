# Blinded External R2 Confirmation Audit Report — Wave B2 Staging (`S244 LatticeIsotropy` + `S260A2 SchurLatticeUpgrade`)

## 1. Audit Provenance, Blinding & Snapshot Isolation (`SOP-11`)

- **Timestamp (UTC):** `2026-12-02T17:28:22Z`
- **Target Package:** `$HOME/Projects/expedition/scratch/stage_s244_s260a2/` (`36` files total: `10` primary `.lean` files [`639` audited public declarations = `449` `LatticeIsotropy` (`259` theorems) + `190` `SchurLatticeUpgrade` (`153` theorems)], `16` read-only SHA-pinned upstream mirrors under `deps/`, `2` Python files [`2,306` L], `8` config/doc/receipt files) + reference checklist `$HOME/Projects/expedition/scratch/GROUND0_WAVE_B_STATUS.md` (`115` L).
- **Prior Baseline:** `verification/reports/AUDIT-S244-R2-PEER-B.md` (`0C / 3H / 9M / 8L`) + `verification/reports/AUDIT_S260_Q128_ARM2_R1.md` (`PASS`, `0 P0 / 0 P1 / 6 P2`).
- **External CLI / Model:** `muse` (`Muse Code 1.4.25-R9361.1`) / `muse-wonder-full-1.0` launched via `ext_worker_run.py` (`route=PASS`, `h4=PASS`, CPU-only `CUDA_VISIBLE_DEVICES=""`).
- **Invocation Mode:** `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli muse --model muse-wonder-full-1.0 --cwd $HOME/.cache/aletheia-snaps/s244_b2_r2_audit/snap --prompt $HOME/.cache/aletheia-snaps/s244_b2_r2_audit/prompt.md --log $HOME/.cache/aletheia-snaps/s244_b2_r2_audit/muse.log --scope pure-lean --timeout 1200` (underlying invocation: `muse exec --json --disable-approval --trust-workspace --workspace $HOME/.cache/aletheia-snaps/s244_b2_r2_audit/snap --prompt-file $HOME/.cache/aletheia-snaps/s244_b2_r2_audit/prompt.md --model muse-wonder-full-1.0`).
- **Snapshot & Blinding Guarantees:** Clean read-only (`chmod -R a-w`, `0555`/`0444`) snapshot at `$HOME/.cache/aletheia-snaps/s244_b2_r2_audit/snap/` (`37` files, `SNAP_MANIFEST_SHA256=61e810fa6ac145d836c9ff515807aa47bf4a1ac645b3136cc8ecaef4de201144`; verified `0` `.lake`, `0` `__pycache__`, `0` `.pyc`/`.olean`/`.ilean`, `0` ELF binaries, `0` symlinks). Prompt strictly blinded (`BLINDING_HITS=[]`, `9,495 B`, `prompt_sha256=03b422c9da33299c22913873c9e2707540636b30d2472ce4aeb776bd3ffc6a8c`; `0` model/vendor/tier/CLI/host-path strings), L1 enforced single-agent read-only execution (`0` workflow/subagent/shell/write/skill tools). Snapshot directory and empty parent deleted + `rmdir` post-verdict (`SNAP_DELETED=1`).
- **Execution Telemetry:** `cli=muse rc=0`, `elapsed=563.8s`, `homing=CONVERGING (p_fail=0.13, score=+0.75, 0.3ms)`, `16` model calls (`16` completed, `0` failed, `0` cancelled, `children_included=False`, `100%` `muse-wonder-full-1.0`, `3,887,934` in / `3,398,476` cached / `27,424` out / `13,932` reasoning tokens), `74` strictly read-only tool calls (`52` `tool.read_file` + `22` `tool.search`; `0` shell/write/workflow calls). `raw_log_sha256=7a00ec15f012e9a1a648a60456ea5c6c7cdfb64cb22fb6675abf4e7cf7ab4c91` (`3,368,488 B`); `extracted_critique_sha256=7cfdc854cc4b1f37bd1c70bc987f21153d4d8a1a3da14c154d0d5d0657c6f0c3` (`16,516` chars).
- **Adjudicated R2 Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 4`**) — **ALL `20/20` Peer B findings (`3/3 HIGH`, `9/9 MED`, `8/8 LOW`) verified `CLOSED`** with zero soundness, vacuity, axiom, `3x -I`, R5 control, or `SchurLatticeUpgrade` regression defects. The `4` non-blocking `[P2]` items are minor doc-subcount/local-comment/defensive-verifier polish items.

---

## 2. Router-Side Deterministic & Live Verification Receipts

1. **Workspace Hygiene (`stage_s244_s260a2/`):** `0` `.lake/`, `0` `__pycache__/`, `0` `.pyc`/`.pyo`/`.olean`/`.ilean`/`.so`/`.o`, `0` ELF binaries, `0` symlinks, `0` CRLF bytes, `0` host-path leaks (`36` files scanned).
2. **`VERIFICATION_RECEIPT.md` & Dependency Mirror Parity:**
   - All `35/35` source/config/doc rows in `VERIFICATION_RECEIPT.md` match exact line count and 64-hex SHA-256 (`0` mismatches).
   - Upstream mirrors in `deps/` (`16` files: `7` `SchurSteklov` + `9` `TrigCReal`) match `EXPECTED_DEPS_SHAS` (`16/16`); `7/7` `SchurSteklov` files and `6/9` `TrigCReal` files match `track-s243-*` / `track-s260/.../arm1_niven_engine` byte-for-byte, while `3` `TrigCReal` files (`RatQ.lean`, `ConstructiveReal.lean`, `AlgebraicBridge.lean`) have strictly comment-only diffs scrubbing internal track IDs (`Track S250`, `S244`) with zero code or theorem changes.
   - Sealed anchor integrity (`track-s260-trigcreal-unconditional-upgrade/SOURCE_ANCHOR_MANIFEST.json`): **`34/34` matched, `0` mismatches** (`S244`, `S243`, `S249`, `S250`, `S259_ArmC` untouched).
3. **Isolated Live Lean `4.36.0` Build & Exhaustive Axiom Replay (`/tmp`):**
   - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
   - `lake-manifest.json`: `"packages": []` (`0` Mathlib, `0` external `[[require]]`).
   - `lake build`: **`PASS`** (`RC=0`, `55/55` jobs, `0` errors, `0` warnings).
   - `lake env lean VerifyAxioms.lean`: **`PASS`** (`RC=0`, `0` diagnostics, `641` output lines = `639/639` exported public declarations matched 1-to-1; `LatticeIsotropy` `449`: `247 [] + 40 [propext] + 1 [Quot.sound] + 161 [propext, Quot.sound]`; `SchurLatticeUpgrade` `190`: `1 [propext] + 189 [propext, Quot.sound]`; **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`**).
4. **`3x -I` Live Determinism Parity (`verify_lattice_isotropy.py --check --test` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** (`3/3` `RC=0`, `3X_I_PARITY=IDENTICAL`, `stdout_sha256: 2bfa2cd0be128235dd7774294b62ef39e14020017377fc4e24ebec07ffdf1d6a`): `19,625` AST nodes (`0` floats, `0` `/`, `0` bare `assert`s), `639/639` live Lean decls, `16/16` `deps/` SHA-pinned, `14/14` R5 negative controls rejected, `5/5` test groups passed.
   - Standalone `$HOME/.venvs/aletheia-gpu/bin/pytest -q -o cache_dir=/tmp/... test_lattice_isotropy.py`: **`5 passed in 5.67s`** (`0` warnings).
5. **`aletheia audit-check` (`--safety-scan --include-host-hygiene --strict-ancestors --lean-audit --allow-project-import LatticeIsotropy SchurLatticeUpgrade TrigCReal SchurSteklov --scripts verify_lattice_isotropy.py test_lattice_isotropy.py --json`):**
   - **`PASS`** (`status=PASS`, `files_scanned=36`, `py_files_scanned=2`, `json_files_scanned=1`, `lean_files_checked=27`, `lean_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `bare_assert_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`, `ancestor_permission_findings_count=0`, `r4_scripts_checked=2`, `r4_scripts_passed=2`).

---

## 3. Router Source Cross-Check of `4` `[P2]` Findings (Targeted `<= 120`-Line Reads)

- **`P2-1` (`README.md:19-21` vs `VerifyAxioms.lean:476,542,614`):** **Confirmed (doc-only typo).** `README.md:19-21` lists per-file theorem subcounts `64 (45)`, `70 (62)`, `56 (46)` (sum `153`), whereas actual `theorem` counts and `VerifyAxioms.lean:476,542,614` list `49`, `57`, `47` (sum `153`). Totals (`190` decls, `153` theorems) and `VerifyAxioms.lean` are exact.
- **`P2-2` (`verify_lattice_isotropy.py:1268-1274, 1618-1635`):** **Confirmed (untriggered defense-in-depth).** `LEAN_FORBIDDEN_TOKENS` omits `csimp` (`0` occurrences across all `27` `.lean` files verified), and `audit_lean_project` computes `449`/`259`/`190`/`153`/`639` dynamically rather than asserting `449`/`190` directly (both are pinned in `test_lattice_isotropy.py:474`, and `VerifyAxioms.lean` + `EXPECTED_DEPS_SHAS` pin the exact exported symbol set).
- **`P2-3` (`V720Covering.lean:331,370,435`, `ChebyshevObstruction.lean:695`):** **Confirmed (local comment residue).** Section/helper comments retain legacy phrases (`"Exact Global V720 Covering"` `:331`, `"Exact global covering cosine squared"` `:370`, `"positive-entry"` `:435`, `"minimal polynomial"` `ChebyshevObstruction.lean:695`), while all theorem names (`v720_chamber_cone_covering_bound`, `v720_cov_double_annihilating_quartic`, etc.), module headers (`V720Covering.lean:1-35`), `README.md`, and `VERIFICATION_RECEIPT.md` state the exact bounded scope honestly.
- **`P2-4` (`verify_lattice_isotropy.py:1458-1487, 1736-1742`):** **Confirmed (untriggered defensive hardening).** `run_negative_controls` returns a literal `labels` list checked against `EXPECTED_NEGATIVE_CONTROLS = 14` after all `14` `expect_rejection` calls execute (`:1692-1735`), and `lean_exported_decls` rejects unmatched `end` without checking `not stack` at EOF (`stack` is empty in all staged `.lean` files and enforced by live `lake build`).
- **Spot-Check of Closed High/Medium Fixes:** Directly confirmed `FourthMomentBalance`/`zenerNum`/`zenerDen`/`cauchy_born_zener_eq_one_iff` (`FourDesignIsotropy.lean:51-104`), `twoE8Shell_nodup` (`:1776-1788`), `leech24_conway_sloane_shape_eval_from_golay` (`:2877-2898`), `partB_shell_balance_and_finite_checks` (`:2903-2922`), `v720_chamber_cone_dots_nonneg` (`V720Covering.lean:589-615`), `v720_chamber_cone_covering_bound` (`:623-655`), `v720S2_card_nodup_and_norm` (`:735-795`), `v120_single_circumcenter_voronoi_optimality` (`V120Geometry.lean:761-807`), `creal_v720_chamber_cone_covering_bound_exact`/`creal_partC_v720_chamber_tight_and_pi_defect` (`LatticeUpgrade.lean:1755-1853`), `arctan_bounds`/`cos_bounds`/`verify_angle_enclosure` (`verify_lattice_isotropy.py:1070-1133`), `leech_shape_counts` (`:848-860`), and `L8` `CERT_M3_NEGATIVE` isolation + `M9` `default_run_cmd` (`test_lattice_isotropy.py:316-329, 451-475`).

---

## 4. Independent Blinded External Auditor Report (Sanitized Verbatim — Snapshot Prefix Redacted)

VERDICT: PASS

SEVERITY_COUNTS (P0 / P1 / P2): 0 / 0 / 4

SCOPE_NOTE: This session performed read-only source/artifact inspection only; live `lake build`, live `VerifyAxioms.lean` output, Python execution, and SHA-256 recomputation were not executed in this read-only inspection.

**R2 Closure Matrix (`3H / 9M / 8L`)**

| ID | Status | Evidence |
|---|---|---|
| H1 | CLOSED | Renamed theorems in [ChebyshevObstruction.lean:1042](LatticeIsotropy/ChebyshevObstruction.lean:1042), [V120Geometry.lean:774](LatticeIsotropy/V120Geometry.lean:774), [V720Covering.lean:623](LatticeIsotropy/V720Covering.lean:623); lockstep use in [LatticeUpgrade.lean:1801](SchurLatticeUpgrade/LatticeUpgrade.lean:1801); no old `LatticeIsotropy` names remain |
| H2 | CLOSED | Non-degenerate predicate in [FourDesignIsotropy.lean:51](LatticeIsotropy/FourDesignIsotropy.lean:51); `zenerNum`/`zenerDen` and iff theorems at [FourDesignIsotropy.lean:56](LatticeIsotropy/FourDesignIsotropy.lean:56), [FourDesignIsotropy.lean:98](LatticeIsotropy/FourDesignIsotropy.lean:98); explicit `hM` in [FourDesignIsotropy.lean:438](LatticeIsotropy/FourDesignIsotropy.lean:438) |
| H3 | CLOSED | `twoE8Shell_nodup` in [FourDesignIsotropy.lean:1776](LatticeIsotropy/FourDesignIsotropy.lean:1776); combined odd moment in [FourDesignIsotropy.lean:2033](LatticeIsotropy/FourDesignIsotropy.lean:2033); rescoped Leech/Part B in [FourDesignIsotropy.lean:2877](LatticeIsotropy/FourDesignIsotropy.lean:2877), [FourDesignIsotropy.lean:2903](LatticeIsotropy/FourDesignIsotropy.lean:2903) |
| M1 | CLOSED | Live-enforcement note in [VerifyAxioms.lean:5](VerifyAxioms.lean:5); static label in [verify_lattice_isotropy.py:1637](verify_lattice_isotropy.py:1637) and printed at [verify_lattice_isotropy.py:1792](verify_lattice_isotropy.py:1792) |
| M2 | CLOSED | Single-cell naming/scope in [V120Geometry.lean:759](LatticeIsotropy/V120Geometry.lean:759) |
| M3 | CLOSED | `v720S2` definition in [V720Covering.lean:735](LatticeIsotropy/V720Covering.lean:735); card/nodup/norm in [V720Covering.lean:776](LatticeIsotropy/V720Covering.lean:776); dots nonneg in [V720Covering.lean:589](LatticeIsotropy/V720Covering.lean:589) and used in [V720Covering.lean:623](LatticeIsotropy/V720Covering.lean:623) |
| M4 | CLOSED | All-`n` bridge in [FourDesignIsotropy.lean:1003](LatticeIsotropy/FourDesignIsotropy.lean:1003), [FourDesignIsotropy.lean:1045](LatticeIsotropy/FourDesignIsotropy.lean:1045), [FourDesignIsotropy.lean:1088](LatticeIsotropy/FourDesignIsotropy.lean:1088); degrees 1–3 in [FourDesignIsotropy.lean:569](LatticeIsotropy/FourDesignIsotropy.lean:569), [FourDesignIsotropy.lean:1409](LatticeIsotropy/FourDesignIsotropy.lean:1409), [FourDesignIsotropy.lean:2184](LatticeIsotropy/FourDesignIsotropy.lean:2184) |
| M5 | CLOSED | Finite spot-check docstrings in [verify_lattice_isotropy.py:475](verify_lattice_isotropy.py:475), [verify_lattice_isotropy.py:1052](verify_lattice_isotropy.py:1052); printouts in [verify_lattice_isotropy.py:1795](verify_lattice_isotropy.py:1795) |
| M6 | CLOSED | Decreasing-term checks in [verify_lattice_isotropy.py:1070](verify_lattice_isotropy.py:1070), [verify_lattice_isotropy.py:1088](verify_lattice_isotropy.py:1088); Machin validation and pre-squaring positivity in [verify_lattice_isotropy.py:1112](verify_lattice_isotropy.py:1112) |
| M7 | CLOSED | Weight-4 absence required in [verify_lattice_isotropy.py:848](verify_lattice_isotropy.py:848), with no dead `n4` branch; finite-sample scope in [README.md:29](README.md:29) |
| M8 | CLOSED | Mutated-data and boundary tests in [test_lattice_isotropy.py:62](test_lattice_isotropy.py:62), including inverses at [test_lattice_isotropy.py:72](test_lattice_isotropy.py:72), `q_max=0` at [test_lattice_isotropy.py:125](test_lattice_isotropy.py:125), 121 vertices at [test_lattice_isotropy.py:140](test_lattice_isotropy.py:140) |
| M9 | CLOSED | Five zero-arg tests starting in [test_lattice_isotropy.py:62](test_lattice_isotropy.py:62); real Leech builder coverage in [test_lattice_isotropy.py:252](test_lattice_isotropy.py:252); subprocess in [test_lattice_isotropy.py:451](test_lattice_isotropy.py:451); receipt wording in [VERIFICATION_RECEIPT.md:25](VERIFICATION_RECEIPT.md:25) |
| L1 | CLOSED | `ZPhi` exports in [ZPhi.lean:200](LatticeIsotropy/ZPhi.lean:200); `ZPhiSqrt2` exports in [ZPhi.lean:1541](LatticeIsotropy/ZPhi.lean:1541) |
| L2 | CLOSED | Entrywise-nonnegative wording in [README.md:18](README.md:18) |
| L3 | CLOSED | Exact 8-orbit arithmetic in [V720Covering.lean:16](LatticeIsotropy/V720Covering.lean:16) |
| L4 | CLOSED | Primary citations in [ATTRIBUTION.md:10](ATTRIBUTION.md:10), [ATTRIBUTION.md:16](ATTRIBUTION.md:16), [ATTRIBUTION.md:22](ATTRIBUTION.md:22) |
| L5 | CLOSED | Clean filenames present; workspace search found no `strike1`/`STRIKE1`/`verify_strike`/`test_strike` in [stage_s244_s260a2](stage_s244_s260a2) |
| L6 | CLOSED | Prior dead names absent from [test_lattice_isotropy.py](test_lattice_isotropy.py); inspected setups are consumed |
| L7 | CLOSED | `zvec` integrality in [verify_lattice_isotropy.py:388](verify_lattice_isotropy.py:388); 14 controls in [verify_lattice_isotropy.py:1687](verify_lattice_isotropy.py:1687) |
| L8 | CLOSED | Explicit prechecks and `CERT_M3_NEGATIVE` isolation in [test_lattice_isotropy.py:316](test_lattice_isotropy.py:316) |

**Lean 639-Decl Soundness, Deps Isolation & Upgrade Linkage**

Toolchain and package isolation match the stated contract in [lean-toolchain:1](lean-toolchain:1), [lake-manifest.json:3](lake-manifest.json:3), and [lakefile.toml:5](lakefile.toml:5): only local `[[lean_lib]]` targets, no `[[require]]`, and all imports found were under `LatticeIsotropy`, `SchurLatticeUpgrade`, `TrigCReal`, or `SchurSteklov`.

The axiom ledger sections sum textually to 639: 449 `LatticeIsotropy` plus 190 `SchurLatticeUpgrade`, beginning in [VerifyAxioms.lean:17](VerifyAxioms.lean:17) and [VerifyAxioms.lean:476](VerifyAxioms.lean:476). Searches across all Lean files, including `deps/`, found forbidden tokens only in comments, docstrings, the Python ban list, or lexer test strings; no code-level `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `noncomputable`, `Classical.choice`, compiler-trust, `set_option`, or Mathlib import was found. This does not replace live kernel/axiom execution.

The 16 dependency files are listed consistently in [VERIFICATION_RECEIPT.md:68](VERIFICATION_RECEIPT.md:68) and [verify_lattice_isotropy.py:1276](verify_lattice_isotropy.py:1276), and are not counted in the public-library exporter path in [verify_lattice_isotropy.py:1611](verify_lattice_isotropy.py:1611). Spot inspection found non-vacuous hypotheses and explicit bridges in `shell_quartic_sum`, all-`n` `D_n`, `V120`, `E_8`, chamber covering, and the `CReal` reciprocal/subtraction arguments; `creal_*` uses of `pi`/`pi_defect` occur in the upgrade layer that proves the corresponding `CReal` statements.

**Python Verifier, AST/Lexer, R5 Controls & Receipt Parity**

Exact arithmetic is structurally enforced by the AST audit in [verify_lattice_isotropy.py:1214](verify_lattice_isotropy.py:1214), the character lexer including interpolation in [verify_lattice_isotropy.py:1312](verify_lattice_isotropy.py:1312), declaration export in [verify_lattice_isotropy.py:1458](verify_lattice_isotropy.py:1458), axiom parsing in [verify_lattice_isotropy.py:1501](verify_lattice_isotropy.py:1501), and hygiene in [verify_lattice_isotropy.py:1528](verify_lattice_isotropy.py:1528). I counted 14 actual `expect_rejection` controls and five zero-arg test groups.

Receipt totals and arithmetic are internally consistent: 449+190=639 and the stated axiom breakdowns sum to those totals in [VERIFICATION_RECEIPT.md:5](VERIFICATION_RECEIPT.md:5) and [VERIFICATION_RECEIPT.md:14](VERIFICATION_RECEIPT.md:14). The only numerical parity defect found is P2-1 below.

**New / Residual Findings**

P0: None. P1: None.

- **P2-1 — README per-file theorem subcounts are wrong.** [README.md:19](README.md:19) states 45, [README.md:20](README.md:20) states 62, and [README.md:21](README.md:21) states 46; direct `^theorem` counts and [VerifyAxioms.lean:476](VerifyAxioms.lean:476), [VerifyAxioms.lean:542](VerifyAxioms.lean:542), and [VerifyAxioms.lean:614](VerifyAxioms.lean:614) give 49, 57, and 47. The errors cancel to the correct 153 total, so soundness is unaffected. Fix: change the three README subcounts to 49, 57, and 47.
- **P2-2 — Verifier does not pin all claimed counts or ban every listed construct.** The main audit derives rather than requires 449/259/190/153/639 in [verify_lattice_isotropy.py:1618](verify_lattice_isotropy.py:1618); only 449/190 are pinned by [test_lattice_isotropy.py:474](test_lattice_isotropy.py:474). The token list in [verify_lattice_isotropy.py:1268](verify_lattice_isotropy.py:1268) omits `csimp`. No `csimp` or count drift is present. Fix: add `csimp` and, if the 639 ledger is intended as a release invariant, pin all five counts in the main audit.
- **P2-3 — Residual broad wording remains in comments.** Examples are “Exact Global” in [V720Covering.lean:331](LatticeIsotropy/V720Covering.lean:331), “global covering cosine” in [V720Covering.lean:370](LatticeIsotropy/V720Covering.lean:370), “positive-entry” in [V720Covering.lean:435](LatticeIsotropy/V720Covering.lean:435), and “minimal polynomial” in [ChebyshevObstruction.lean:695](LatticeIsotropy/ChebyshevObstruction.lean:695). Theorem names and module-level scope statements are honest, so this is documentation residue only. Fix: align these local comments with “chamber”, “entrywise nonnegative”, and “annihilating quadratic”.
- **P2-4 — Two reporting counts are not tied directly to executed calls, and static namespace balance is incomplete.** The control labels are a literal list checked only against 14 in [verify_lattice_isotropy.py:1736](verify_lattice_isotropy.py:1736), while [lean_exported_decls](verify_lattice_isotropy.py:1458) rejects an unmatched `end` but does not reject an unclosed namespace at EOF. The staged files contain the full 14 calls and balanced namespaces, and live Lean would reject the latter. Fix: increment returned labels inside each control and require an empty declaration stack at EOF.
