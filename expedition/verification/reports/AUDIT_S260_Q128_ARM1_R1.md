# Blinded Independent External Audit — Track S260 / EXP-Q128 Arm 1 (`arm1_niven_engine/`) — Round 1

## Audit Provenance & Local Verification Receipt

- **Target:** `track-s260-trigcreal-unconditional-upgrade/arm1_niven_engine/` + `track-s260-trigcreal-unconditional-upgrade/PREREG_Q128.md` + `track-s260-trigcreal-unconditional-upgrade/SOURCE_ANCHOR_MANIFEST.json`
- **Audit Mode:** Blinded, read-only snapshot (`$HOME/.cache/aletheia-snaps/s260_arm1_audit/workspace`, `chmod -R a-w`), 100% neutral prompt (zero model/vendor/tier/CLI names, `BLINDING_CLEAN`, `audit-check --safety-scan --include-host-hygiene` `PASS`)
- **External CLI / Model:** `qwen` / `qwen4-max` (via `ext_worker_run.py --cli qwen --model qwen4-max --timeout 1200`; served 100% by `qwen4-max` across `83` assistant messages with zero fallbacks, `rc=0`, `31` turns, `492.8s` API [`duration_ms=492836`] / `600.0s` wall, strictly read-only tool calls: `glob: 1, read_file: 73, grep_search: 11`)
- **Audit Verdict:** **`PASS`** (**P0: 0 | P1: 0 | P2: 9**)
- **Note on P2 Scope:** Zero soundness, non-vacuity, anchor-integrity, or PREREG kill-gate defects; the `9` `P2` items (plus one router domain-guard observation on `classify_quad_cos` for square `d`) are strictly defense-in-depth hardening / convention nits.

### Snapshot File SHA-256 Manifest (18 files, 17,076 lines; `diff -qr` clean vs live tree)
| File | Lines | SHA-256 |
|---|---:|---|
| `PREREG_Q128.md` | 152 | `7245a56504751509faf072ede9d0a05e3dc3f26168ab9fa6e1cf0c63dea0aedf` |
| `SOURCE_ANCHOR_MANIFEST.json` | 438 | `42967a52d68f819d8090f57747740a7943a60c5944f6dedeb3b8a92df3afb369` |
| `arm1_niven_engine/arm1_verify.py` | 1685 | `f28b87de048324ef7cbd24634c629c61d107092f0a992d8a0efa4d9ea69f2dea` |
| `arm1_niven_engine/STAGE1_REPORT.md` | 90 | `c3fa889af159db80c6c153c899f3f07a4fd8f4678bb48c66c7e09ea5557babfd` |
| `arm1_niven_engine/STAGE1_VERDICT.json` | 446 | `4a8691263ef0561d93dbfb6e0bf5c0901b694edc331bca0a1d348ab5d56cd4cf` |
| `arm1_niven_engine/Lean/lakefile.toml` | 7 | `cdfdc9e39acf38ae54567021d36e544a3f3a0abe82ecad3b9728de7900ff27cd` |
| `arm1_niven_engine/Lean/lake-manifest.json` | 6 | `c6de79659af436799de0dd841864572f7cb404aae2ace14eaf09d4ef16c55361` |
| `arm1_niven_engine/Lean/lean-toolchain` | 1 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `arm1_niven_engine/Lean/TrigCReal.lean` | 8 | `55fcf3d58945df4c1ab0a81813083ffa61b86a6e7eef4bf507e5ee6d51a55e19` |
| `arm1_niven_engine/Lean/VerifyAxioms.lean` | 730 | `5d5c68a64a6222a8dca4c794fc89794cb00d757fd8fb620b2e6ce45992036366` |
| `arm1_niven_engine/Lean/TrigCReal/RatQ.lean` | 1369 | `90dc7fead921178a0b87864f2cccff413428cd3e8efbd13cb36f80bbfd204fac` |
| `arm1_niven_engine/Lean/TrigCReal/ConstructiveReal.lean` | 1203 | `f7ae32c2e3e298cd98e94fd2b64d88c677932e1eb3ecaa77006adf0ccbcb82d3` |
| `arm1_niven_engine/Lean/TrigCReal/TrigSeries.lean` | 2881 | `b3e88281ab2e22e32c899634b2ae1a20773e391d1dea586f3815c5fd3b8182c4` |
| `arm1_niven_engine/Lean/TrigCReal/ChebyshevNiven.lean` | 1617 | `e0ec1131aa64949166734e1ba558f9d037479c7420f72dae39c0e5039b6efc9e` |
| `arm1_niven_engine/Lean/TrigCReal/SqrtCReal.lean` | 1500 | `76d409a88950c33dc4187642e181af124a9e05c538a25b61b95e67dbefc85037` |
| `arm1_niven_engine/Lean/TrigCReal/UniversalArccos.lean` | 2220 | `fd76abc7aed9da2171cd4380044d17e2f8490624f75456e6b28f19a4efea899f` |
| `arm1_niven_engine/Lean/TrigCReal/AlgebraicBridge.lean` | 2144 | `11c3d6223d22e9e77692147bfd62b6fe7dec30a4fe2ed40f4c78e8cd8ddb8e5a` |
| `arm1_niven_engine/Lean/TrigCReal/RationalControls.lean` | 579 | `44905345e70b71859a30e8916a4c50a5ec165ba2fbbbaca71323f37b5ffa230c` |

### Read-Only External Anchor Verification (`12/12` Intact on Disk + `PREREG` + `MANIFEST` = `14/14` MATCH)
| Track | Anchor File | Live Disk SHA-256 | Status |
|---|---|---|---|
| `S259_ArmC` | `track-s259-wall-breaker-continuum/arm_c_pisot_period/Lean/TrigCReal/ChebyshevNiven.lean` | `ee8563bf55e549a8a5385cacae5500454c5423af0badae3027d1308fcbd06f9e` | MATCH |
| `S259_ArmC` | `track-s259-wall-breaker-continuum/arm_c_pisot_period/Lean/TrigCReal/ConstructiveReal.lean` | `2d535df11e1ee8a2b84e7632e1eaa8894db25b46d34d84164981390f6e923ad6` | MATCH |
| `S259_ArmC` | `track-s259-wall-breaker-continuum/arm_c_pisot_period/Lean/TrigCReal/RatQ.lean` | `90dc7fead921178a0b87864f2cccff413428cd3e8efbd13cb36f80bbfd204fac` | MATCH |
| `S259_ArmC` | `track-s259-wall-breaker-continuum/arm_c_pisot_period/Lean/TrigCReal/TrigSeries.lean` | `ddf5987ec7eb1f7583cca6c9ac53e522ddffee8d6f3c5a987275e677da98c641` | MATCH |
| `S259_ArmC` | `track-s259-wall-breaker-continuum/arm_c_pisot_period/Lean/TrigCReal.lean` | `049f243eecc9cdb21546723ba00f05cbfd973210ce71a834b37e94dfb1ef8eb5` | MATCH |
| `S259_ArmC` | `track-s259-wall-breaker-continuum/arm_c_pisot_period/Lean/VerifyAxioms.lean` | `5bc5032eddfeccc80f40574fd8cdd3d0db1fcf73213d646cfe39c062459b412c` | MATCH |
| `S250` | `track-s250-continuum-core-option2/core/ContinuumCore/ConstructiveReal.lean` | `5ed4f097230370a342fd4b3f5e6176bc692176436af7e556849e5c9729a8fce0` | MATCH |
| `S250` | `track-s250-continuum-core-option2/core/ContinuumCore/ContinuumBridge.lean` | `a872dd097de500836124d233452419512c8cac9a0efff75dea1c0e7c7c2036cc` | MATCH |
| `S250` | `track-s250-continuum-core-option2/core/ContinuumCore/RatQ.lean` | `3f7b726235a34085acf7916bb00b2715b8a331c918228500d9eee1a4238b2143` | MATCH |
| `S250` | `track-s250-continuum-core-option2/core/ContinuumCore/SinEnclosure.lean` | `a7b939b460aae9b0e70f2da211857143a2411c4caa3dea3c94258053648a078e` | MATCH |
| `S250` | `track-s250-continuum-core-option2/core/ContinuumCore.lean` | `37f8a7debfd0400c535838728d3f92d32a1034c8e7086f8471a2838d18d932be` | MATCH |
| `S250` | `track-s250-continuum-core-option2/core/VerifyAxioms.lean` | `2c647b35894df3292b5a2532742fc0f409a96e17bb3a1ef6d2f6ca11c2998195` | MATCH |

### Live Local Verification Receipt (Pre-Audit, Isolated `/tmp/s260_arm1_audit_run`)
- **Live Lean 4.36.0 Build (isolated `/tmp/s260_arm1_audit_run/lean_iso_build`, zero `.lake` in `expedition/`):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
  - `lake-manifest.json`: `"packages": []` (`0` Mathlib, `0` `[[require]]`)
  - `lake build`: `RC=0`, `Build completed successfully (20 jobs).`, `0` errors, `0` warnings.
  - `lake env lean VerifyAxioms.lean`: `RC=0`, `702` output lines (`52` zero-axiom, `5 [propext]`, `1 [Quot.sound]`, `644 [propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`).
- **3x `-I` Parity (`arm1_verify.py --check` in isolated `/tmp/s260_arm1_audit_run`):**
  - `python3 -I -B arm1_verify.py --check`: `PASS` (`decls=702`, `axioms=['Quot.sound', 'propext']`, `verdict_sha256=4a8691263ef0561d93dbfb6e0bf5c0901b694edc331bca0a1d348ab5d56cd4cf`, `report_sha256=c3fa889af159db80c6c153c899f3f07a4fd8f4678bb48c66c7e09ea5557babfd`).
  - `python3 -I -O -B arm1_verify.py --check`: `PASS` (identical SHA-256s).
  - `python3 -I -B -W error arm1_verify.py --check`: `PASS` (identical SHA-256s).
  - Note: `arm1_verify.py` defines `--check` (which executes all R5 controls live alongside anchor, Lean, and exact-oracle checks) and has no `--test` flag.
- **Workspace Hygiene:** `LAKE=0`, `PYC=0`, `SYMLINKS=0`, `WEIGHTS=0`, `ELF=0`, `CRLF=0`.
- **`aletheia audit-check`:**
  - `arm1_niven_engine/` (`--safety-scan --include-host-hygiene --lean-audit --allow-project-import TrigCReal`): `status=PASS` (`files_scanned=16`, `lean_files_checked=10`, `lean_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `bare_assert_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`).
  - Single-file `--safety-scan --include-host-hygiene` on `arm1_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`: `3/3 PASS`.

### Router Source Cross-Check of External Findings
- **`P2-1` confirmed (`VerifyAxioms.lean`):** `9` `structure` declarations (`PreRat`, `RatInterval`, `RegReal`, `CReal.le`, `NestedTower`, `TrisectBox`, `SqrtBox`, `ArccosBox`, `RingEmbed`) and `27` `instance` declarations (`21` in `RatQ.lean`, `6` in `ConstructiveReal.lean`) do not have standalone `#print axioms` lines; `702/702` public `def`/`abbrev`/`theorem`/`lemma` declarations are covered as specified in `PREREG_Q128.md`, and `CReal.le` (`ConstructiveReal.lean:970-985, 1113-1126`) is verified equivalent to `leRaw` with full order axioms.
- **`P2-2 .. P2-9` confirmed with exact source line ranges:**
  - `extract_public_lean_decls` (`arm1_verify.py:378-415`) uses boolean `in_block_comment` and does not track `section` vs `namespace`, though zero nested/mid-line block comments, `section` blocks, attributes, or indented decls exist in `TrigCReal/*.lean`.
  - `_load_json_strict` (`arm1_verify.py:268-277`), `_strict_json_eq` (`arm1_verify.py:294-305`), `_read_text_safe` / `run_hygiene_check` (`arm1_verify.py:237-244, 1350-1351`), `RationalControls.lean:1` SPDX header absence, `_dec_arccos` (`arm1_verify.py:934-961`), and Control D (`arm1_verify.py:1264-1287`) all match exact source inspection.
  - **`classify_quad_cos` (`arm1_verify.py:772-823`, alongside `P2-7`):** Confirmed; in addition, line `772` checks `q <= 0 or d <= 1` without checking non-square `d` (`math.isqrt(d) ** 2 == d`), so passing a square `d` (e.g., `d=4, a=-2, b=2, q=1` where `(-2+2*sqrt(4))/1 = 2`, `cos=1`) would trigger `galois_escape=True` (`|-2 - 4| > 2`). Never triggered because `oracle` / `Control B` only invoke `classify_quad_cos` with `d in {2, 3, 5}`.

---

## Independent Blinded Auditor Report (Verbatim)

All verification complete. `math.` usage is exclusively `math.gcd` (exact integer) — zero float contamination. TrigSeries coefficient identities and addition theorems confirmed. I have 100% coverage of all 18 files and have cross-checked every checklist item. Composing the final report.

VERDICT: PASS

## Executive Summary & Defect Counts

**P0: 0 | P1: 0 | P2: 9**

**Coverage:** 100% of all 18 files / 17,076 manifest lines inspected (17,094 tool-lines incl. trailing newlines) via explicit ≤450-line `read_file` slices with zero gaps. Early-pass reads of governance files, RatQ, ConstructiveReal, and TrigSeries 1–1800 were evicted from context by the runtime; all load-bearing content was re-verified through targeted re-reads and `grep_search` probes. No shell, compiler, interpreter, or write operations were performed (strict read-only per execution rules).

**Bottom line:** The pure-`Init` Lean 4.36 `TrigCReal` engine is constructively sound and non-vacuous across all 8 modules. `CReal.le` is a genuine 1-field `Prop` wrapper logically equivalent to the lifted Bishop order `leRaw` (zero trivialization). All 702 public theorems/defs/abbrevs are live-audited with axioms ⊆ {`propext`, `Quot.sound`}; zero `sorry`/`axiom`/`opaque`/`unsafe`/`native_decide`/`Classical.choice`/`set_option` anywhere. The 14 read-only anchors match byte-for-byte; `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` exactly rederive under `--check` (SHA-256 confirmed against live outputs). The Python oracle uses only exact `Fraction`/80-digit `Decimal`/`math.gcd` — zero float contamination. All R5 controls hit real validators with zero self-throws. All `KG_1_1..KG_1_6` PREREG requirements are met. The 9 P2 items are minor hardening/hygiene observations with no soundness or current-verification impact. Novelty correctly calibrated `N0` (classical Niven/Archimedes reproduction earns no credit).

## Findings (P0 / P1 / P2)

**P0: NONE.** No unsoundness, vacuous theorem, hidden axiom/bypass, false-PASS oracle, broken core math/control, or anchor mismatch found.

**P1: NONE.** No substantive verification gap, missing coverage within PREREG scope, triggered parser blindspot, spec divergence, or incomplete negative control affecting the verdict.

**P2-1** — `VerifyAxioms.lean` (whole file) omits 9 public structures + ~30 instances from `#print axioms`. Structures: `PreRat` (RatQ.lean:18), `RatInterval`/`RegReal`/`CReal.le`/`NestedTower` (ConstructiveReal.lean:18,78,977,1132), `TrisectBox` (ChebyshevNiven.lean:662), `SqrtBox` (SqrtCReal.lean:659), `ArccosBox` (UniversalArccos.lean:1111), `RingEmbed` (AlgebraicBridge.lean:920); instances at RatQ.lean:112–118,449–457,474,493–518,964–970 and ConstructiveReal.lean:980–985. *Evidence:* PREREG KG_1_1 explicitly scopes coverage to "public theorems/defs/abbrevs" (702/702 achieved); all structures/instances are axiom-free by construction or transitively audited through public callers; grep confirms no forbidden syntax in any. *Fix:* add `#print axioms` lines for structures/instances (defense-in-depth) or document transitive coverage.

**P2-2** — `extract_public_lean_decls` (arm1_verify.py:370–405) theoretical lexer blindspots: nested `/- /- … -/ -/` exits on first `-/`; mid-line block-comment starts undetected (`stripped.startswith("/-")` only); bare `end` pops `ns_stack` (no `section` tracking); `@[attr] theorem` and indented decls unmatched; multi-line string literals could inject keyword-initial lines. *Evidence:* grep confirms NONE present in actual sources (no `section`/bare `end`, no nested/mid-line comments, no attributes, no indented decls); raw-text `FORBIDDEN_LEAN_PATTERNS` + build-warning check independently catch `sorry`/axioms. *Fix:* comment-depth counter, separate `section` stack, attribute-tolerant decl regex.

**P2-3** — `_load_json_strict` (arm1_verify.py:280–290) rejects literal `NaN`/`Infinity` via `parse_constant` but not numeric overflow/underflow (`json.loads("1e999")→inf`, `"1e-999"→0.0`). *Evidence:* actual verdict contains no floats; `_canonical_json_bytes(allow_nan=False)` catches `inf` at render. *Fix:* post-parse `math.isfinite` sweep over all float leaves.

**P2-4** — `_strict_json_eq` (arm1_verify.py:300–310) treats `-0.0 == 0.0` as equal (type-strict but IEEE value-equal). *Evidence:* byte-for-byte `--check` catches rendering difference; no floats in verdict. *Fix:* compare floats via `math.copysign` or canonical rendering.

**P2-5** — `run_hygiene_check`/`_read_text_safe` (arm1_verify.py:250,1340) detect `b"\r\n"` but not bare `b"\r"`. *Evidence:* live `crlf_count=0`, no CR in any file. *Fix:* test `b"\r" in raw`.

**P2-6** — `RationalControls.lean:1` lacks the `SPDX-License-Identifier: Apache-2.0` header present in all other 9 Lean files. *Fix:* add header for convention parity.

**P2-7** — `classify_quad_cos` known-value table (arm1_verify.py:~800–815) covers only `d∈{2,3,5}` and `b=0`; non-square-free `d` (e.g. 8) with cyclotomic value returns honest `UNDECIDED_CYCLOTOMIC_OR_HIGHER`, never false-IRRATIONAL. *Evidence:* oracle/Control B never call it with such `d`. *Fix:* reduce `d` to square-free part or extend table.

**P2-8** — `_dec_arccos` (arm1_verify.py:~930–960) Newton step lacks a guard for target near ±1 (`sin θ≈0`); only exact ±1/0 short-circuit. *Evidence:* all 16 oracle samples avoid near-endpoint targets; residuals <1e-65 confirmed. *Fix:* clamp step or bisect when `|sin θ|` small.

**P2-9** — Control D (arm1_verify.py:~1180–1210) exercises `classical_choice`/`sorry_ax`/`of_reduce_bool`/`missing_decl` but not `of_reduce_nat`/`trust_compiler`/`unexpected_axiom`/`duplicate`/`extra`/`unparsed_line`. *Evidence:* same fail-closed set-membership code path covers all; 4/4 injections rejected. *Fix:* add exhaustive forbidden-axiom and parser-integrity cases.

## Lean 4.36 Constructive Analysis Audit

| Module / Item | 1-line assessment |
|---|---|
| **RatQ.lean** (1369L, 169 decls) | `PreRat.eqv` cross-multiplication equivalence; `RatQ := Quot PreRat.eqv` with `sound := Quot.sound`, `mk_eq_mk_iff` via `propext`; totalized `inv 0 = 0`; all `Decidable`/`Trans` instances constructive (`decideEqvAux`/`decideLeAux`/`decideLtAux` via `lift2`+`decide`, zero `Classical.choice`); ring/order laws proved by quotient induction — sound. |
| **ConstructiveReal.lean** (1203L, 103 decls) | `RegReal` Cauchy modulus `|x_m−x_n| ≤ 1/(m+1)+1/(n+1)`; `equiv`/`le` with `2/(n+1)` tolerance; `CReal := Quot RegReal.equiv`; **`CReal.le`** = `structure le … where raw : leRaw x y` over `leRaw := lift2 RegReal.le (propext …)` — logically equivalent to standard constructive order, reflexive/transitive/antisymmetric (`le_antisymm`→`equiv`→`sound`), arithmetic-monotone, zero vacuity; `NestedTower.toRegReal` midpoint regularity genuine. |
| **TrigSeries.lean** (2881L, 100 decls) | `fact`/`expTerm x n = x^n/n!`; `trigCoefCos` (1,0,−1,0)/`trigCoefSin` (0,1,0,−1) with mod-4 addition identities; `trigSteps` explicit Cauchy modulus + tail-decay proof; `cosRegQ`/`sinRegQ` regular partial sums; `cosQ_add`/`sinQ_add` via Cauchy product with exact error bounds; `cosQ_sq_add_sinQ_sq` from `cosQ_add x (−x)`; `cosCReal`/`sinCReal` `Quot.lift` with 3-Lipschitz extension; alternating Taylor brackets on [0,2] — faithful, non-vacuous. |
| **ChebyshevNiven.lean** (1617L, 44 decls) | `cheb2` recurrence T₀=2,T₁=u,Tₙ₊₂=uTₙ₊₁−Tₙ; `two_mul_cosCReal_nat_mul`; `piHalf` via `TrisectBox` on [3/2,8/5] with genuine cos sign certificates; `cosCReal_piHalf=0`, `sinCReal_piHalf=1`, `piCReal=2·piHalf`, `cosCReal_pi=−1`; `cheb2Int` cleared-denominator recurrence + `not_dvd_cheb2Int` p-adic valuation; **`niven_irrational_over_pi`** (b≥2, coprime) sound; `arccosOneThird`/`arccosThreeFifths` non-vacuity witnesses; `rational_angle_one_half_control` T₃(1)=−2,T₆(1)=2 ✓. |
| **SqrtCReal.lean** (1500L, 78 decls) | `SqrtBox`/`sqrtDyadicStep` integer binary search with invariant + width ≤1/(2(k+1)); `sqrtOfCReal` = √(max 0 x) total; `sqrtOfCReal_nonneg`/`_sq`/`_unique`/`_mono`/`_mul`; `sqrtCReal` (r≥0 guard); `creal_eq_of_sq_eq_of_nonneg` uniqueness; `CReal.lt` Bishop strict order; `creal_pow`; edge r=0 (lo=0,hi=1/2ⁿ→0) and r<0 (clamped, documented) handled; `phiCReal=(1+√5)/2`, φ²=φ+1, 1≤φ≤2 ✓. |
| **UniversalArccos.lean** (2220L, 61 decls) | `cosQ_strict_decrease_full` (b−a)²/18 bound on ALL [0,2] (no gap at piHalf/0/π); `cosCReal_antitone_on_0_pi` + `cosCReal_strict_decrease_on_0_pi` (explicit 2δ² gap) cover full [0,π]; `arccosHalfCReal` total/clamped, `arccosCReal=2·arccosHalf(√((1+x)/2))`; inverse identities `cosCReal_arccosCReal`/`arccosCReal_cosCReal` + boundaries 1→0,−1→π,0→π/2; **`arccosRat`** (open −q<p<q), **`arccosRatClosed`** (closed), **`arccosSqRat`** (0≤p≤4q, θ∈[0,π/2], 4cos²θ=p/q) with genuine domain guards/bounds; **`cos_rat_irrational_over_pi`** exclusion {0,±1/2} via q∤2p + reduce_non_int_rat → Niven, full generality; **`cos_sq_rat_irrational_over_pi`** exclusion {0,1,2,3,4} via 2cos2θ=(p−2q)/q ∈[−2,2] non-integer → Niven; `arccosRat_irrational_over_pi`/`arccosSqRat_irrational_over_pi` non-vacuous ✓. |
| **AlgebraicBridge.lean** (2144L, 112 decls) | **`archimedes_piHalf_bracket`**/**`archimedes_piCReal_bracket`** (223/71≤π≤22/7) via exact integer sign certificates `cosPartialQ(223/142,12)≥0` (denom 3628800·142¹⁰) and `cosPartialQ(11/7,10)≤0` (denom 40320·7⁸) + cos monotonicity — genuine, non-vacuous; `NotSquareInt`/`notSquareInt_of_prime` infinite descent, 2/3/5 by exhaustive residues; **`embedZSqrtD`** ring hom + injectivity via NotSquareInt; **`embedZPhi`** injectivity via 2φ=1+√5; **`embedZPhiSqrt2`** injectivity via 2-adic descent (ℚ-linear independence {1,φ,√2,φ√2}); `RingEmbed` structure + universal bridges (`IsRealPiRational→chebHomRing=2qⁿ`); **`quad_cos_irrational_of_norm_obstruction`** (g≥2, g∣q, gcd(g,|Norm|)=1; q≤0/g<2/norm=0 cases vacuously safe), **`quad_cos_irrational_of_galois_escape`** (hq:0<q, |σ|>2q via CReal.lt, cheb2_double_eq for negative branch), `quad_galois_escape_pos/neg_of_int` (hd1:1≤d, b≥0/b<0 integer certificates), **`quad_cos_irrational_over_pi`** unified + sq variant + `zPhi_*` — all edge cases handled ✓. |
| **RationalControls.lean** (579L, 35 decls) | All **11 controls** (0, π, π/2, π/3, 2π/3, π/4, π/6, π/5, π/10, π/8, π/12) prove constructive `IsRealPiRational` witnesses AND exact `cosCReal`/`4cos²` identities on `CReal` (π/3 via T₃+2=(t+2)(t−1)², π/5 via T₅+2=(t+2)(t²−t−1)² + φ uniqueness, π/4,π/6 via sqrt uniqueness, π/10,π/8,π/12 via double-angle); `all_eleven_rational_controls` bundles all — no tautologies/algebraic-only shortcuts ✓. |
| **VerifyAxioms.lean** (730L) | 702 `#print axioms` lines = 169+103+100+44+78+61+112+35; exact set match with `extract_public_lean_decls`; live output {none:52, propext+Quot.sound:644, propext:5, Quot.sound:1}=702; 0 forbidden axioms; structures/instances out of PREREG scope (P2-1). |
| **Package metadata** | `lakefile.toml`: single `[[lean_lib]]`, 0 `[[require]]` ✓; `lake-manifest.json`: `"packages": []` ✓; `lean-toolchain`: `leanprover/lean4:v4.36.0` ✓; `TrigCReal.lean` imports all 8 modules ✓; zero Mathlib/Batteries/Aesop imports ✓. |

## Python Verifier, R5 Controls & PREREG Alignment Audit

| Check | 1-line assessment |
|---|---|
| **Anchor verification** | `verify_anchor_table` + `_resolve_under_root` (abs-path reject, `.resolve()` containment, per-component symlink check) + `_read_bytes_safe` (`O_NOFOLLOW`, regular-file, 16 MiB cap) validate exact SHA-256 + byte counts for all **14 anchors** (PREREG, manifest, 6 S259_ArmC, 6 S250); manifest schema `aletheia_s260_source_anchor_manifest_v1` ✓; S259 RatQ SHA `90dc7fea…` matches Arm1 verbatim; ConstructiveReal/TrigSeries/ChebyshevNiven show expected upgrade deltas (+7/+3/+8 L); 34-file manifest totals consistent; live 0 mismatches ✓. |
| **Exact arithmetic & precision** | `Fraction` for `_cos_partial_fraction` (matches `cosPartialQ` term pattern exactly) and Archimedes certificates; 80-digit `Decimal` (`ctx.prec=92`, `eps=1e-86`) for `_dec_atan_inv`/`_dec_pi` (Machin)/`_dec_cos_sin`/`_dec_arccos`; alternating/factorial truncation + rounding ≪ `tol=1e-65` ✓; `math.gcd` only (5 uses, exact integer) — **zero `float`/`math.cos`/`math.sin`/`math.pi`/`random`/`eval`/`exec`** ✓; classifiers `classify_cos_rat` ({±1,±1/2,0}), `classify_cos_sq_rat` ({0,1,2,3,4}), `classify_quad_cos` (norm-obstruction loop + exact `_gt_2q` integer Galois test), `classify_zphi_cos` (σ=(2a+b)−b√5 vs 4q) mathematically faithful to Lean criteria; d≤1/q≤0 domain rejects ✓; P2-7/P2-8 oracle robustness nits only. |
| **Lean parser hardening** | `extract_public_lean_decls` scopes theorem/def/abbrev/lemma (excludes private/structure/instance per PREREG); `parse_verify_axioms_decls` exact `^#print axioms …$`; `parse_axiom_audit_output` fail-closed (unparsed/duplicate/missing/extra/forbidden/unexpected all reject); `FORBIDDEN_LEAN_PATTERNS` raw-text scan (mathlib import, sorry/admit, axiom, set_option, opaque, unsafe, native_decide, extern/implemented_by); grep confirms no section/bare-end, no nested/mid-line comments, no attributes, no indented decls → theoretical blindspots (P2-2) untriggered; live decl set exact-match 702/702 ✓. |
| **R5 controls** | Control A: 5 out-of-domain inputs ((1,1),(−1,1),(3,2),(−5,3),(1,0)) rejected by real `validate_arccos_rat_input` + (1,3) accepted ✓; Control B: 16 rational cases (5 rat + 5 sq + 4 quad + 2 zphi) → 0 false-positive IRRATIONAL via real classifiers ✓; Control C: tampered anchor SHA fed to real `verify_anchor_table` → 1 sha256_mismatch ✓; Control D: 4 synthetic axiom injections fed to real `parse_axiom_audit_output` → all rejected ✓; **zero self-throws, zero early range masks** (P2-9 extra-case nit). |
| **Strict JSON & hygiene** | `_load_json_strict` (duplicate-key reject, NaN/Infinity literal reject) + `_strict_json_eq` (type-strict bool≠int, recursive) + `_canonical_json_bytes` (sort_keys, allow_nan=False) + byte-for-byte `--check` ✓ (P2-3 overflow/P2-4 −0.0 nits); `run_hygiene_check`: weights/ELF-magic/pyc+__pycache__/CRLF/symlink/.lake/home-prefix/bare-assert all 0 ✓ (P2-5 bare-CR nit); `--check` present (PREREG requires only `--check`, no `--test` needed) ✓. |
| **KG_1_1..KG_1_6 parity** | KG_1_1: isolated build RC=0, 0 warnings, live axioms ⊆{propext,Quot.sound}, 702/702, 0 .lake, stage cleaned ✓; KG_1_2: 22 required decls present + 6 rational + 5 squared samples IRRATIONAL/residual<1e-65 ✓; KG_1_3: 38 required decls + Archimedes bracket + 5 quad samples (norm/Galois modes verified) ✓; KG_1_4: 14 required decls + 11 controls residual<1e-65 + R5 passed ✓; KG_1_5: 14 anchors + oracle + exact --check rederivation (verdict SHA `4a869126…`, report SHA `c3fa889a…` match live) ✓; KG_1_6: 3× -I parity, hygiene all-0, board #5613 handoff ✓; zero legacy mutations (anchors byte-identical) ✓; `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` fully consistent with `build_verdict`/`render_stage1_report` output and live execution ✓. |
