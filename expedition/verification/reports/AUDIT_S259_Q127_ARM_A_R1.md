# Blinded External Audit Report — Track S259 / EXP-Q127 Arm A (Round 1)

- **Target:** `track-s259-wall-breaker-continuum/arm_a_lean_adelic/` + `PREREG_Q127.md`
- **Audit Round:** `R1` (Independent Blinded External Audit, `SOP-11`)
- **Auditor Harness / Model:** `muse` / `muse-wonder-full-1.0` (invoked via `ext_worker_run.py --cli muse --model muse-wonder-full-1.0 --scope pure-lean`, `rc=0`, `elapsed=366.0s`, read-only snapshot workspace, `17` read-only `tool.read_file` calls, `0` shell/write/workflow calls)
- **Audit Verdict:** **`CONDITIONAL`** (`P0: 0 | P1: 3 | P2: 4`)
- **Transcript Normalization Note:** Absolute snapshot links in the raw auditor transcript were normalized to workspace-relative paths (`arm_a_lean_adelic/...`, `PREREG_Q127.md`) and host-path literal mentions sanitized for `CYA-GAP-06` host-path hygiene; all technical findings, line citations, and verdicts are preserved verbatim.

## 1. Audited Snapshot SHA-256 Manifest (14 Files)

| File | SHA-256 |
| --- | --- |
| `PREREG_Q127.md` | `0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6` |
| `arm_a_lean_adelic/arm_a_verify.py` | `6627bf608cb4b625894eead493851c0a7a844746ccf7f512cbfe5aa4252b3576` |
| `arm_a_lean_adelic/STAGE1_VERDICT.json` | `823cded46c319f3df61ec9b9e32fd2e2748795952ca6c7eef65332f72c3c16be` |
| `arm_a_lean_adelic/STAGE1_REPORT.md` | `c048b54a1d24d54cd754692c5e845d8df014c0bd366c14e7367fdc96c346c9c4` |
| `arm_a_lean_adelic/Lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `arm_a_lean_adelic/Lean/lakefile.toml` | `4893154fdb55c79c2b4bdf348c9bc0f3b3dd27daec385d077044a48a2f4bb630` |
| `arm_a_lean_adelic/Lean/lake-manifest.json` | `7d10413bd3389bb18f2805cd5b16e290390852d19977d0eb983c9c8b3c1b7974` |
| `arm_a_lean_adelic/Lean/WallBreakerA.lean` | `11c27435aef0a153b81fcf6ab3a2dc49bc54c60706b59a07d71595312db7cccb` |
| `arm_a_lean_adelic/Lean/VerifyAxioms.lean` | `85551a0071ee90e5fb016c46036e5854c47b8f8eeec0d3e5e27c7bb8d0b7a8e1` |
| `arm_a_lean_adelic/Lean/WallBreakerA/QuadSqrt2.lean` | `879199270386f0e5afce0d50cb9c4fce4ca15771e31f63e6bfc959fa74b6a6c9` |
| `arm_a_lean_adelic/Lean/WallBreakerA/W1aYDeltaFarkas.lean` | `cf5095c26d911ca7b8a30309c48800bb01664ffe5a2dbbf658b3d40e664210f4` |
| `arm_a_lean_adelic/Lean/WallBreakerA/W1bBruhatTits.lean` | `57ab1d4167ab83958fa27981cf80da88b70b2e4ca1ea338d9ca3e6696d5e51b7` |
| `arm_a_lean_adelic/Lean/WallBreakerA/W1cSlopeInjective.lean` | `83993a0bfe32774a0e8d22352abe029479f9af16ca7a30f1a2e8e65f9ed82e1c` |
| `arm_a_lean_adelic/Lean/WallBreakerA/W1cGaugeSharpness.lean` | `25a823c118abf697a23bfc8953e2fa5528d6decc829e09f3a5a6f7b226d1121e` |

## 2. Independent Router Local Execution Receipts

- **`3x -I` R4 Parity (`arm_a_verify.py --check`):**
  - `python3 -I -B`: **PASS** (`payload_sha256=85c9077c837ad782e137fff667ab88faffd4c4b809a5534af896ce3b64db0778`)
  - `python3 -I -O -B`: **PASS** (identical `payload_sha256`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` SHAs)
  - `python3 -I -B -W error`: **PASS** (identical SHAs, `0` warnings)
- **Isolated Live Lean 4.36.0 Build & `#print axioms` Check (fresh temporary copy; zero `.lake` artifacts in workspace):**
  - Toolchain: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
  - `lake build`: **PASS** (`Build completed successfully (14 jobs).`)
  - `lake-manifest.json`: `len(packages) == 0`
  - `lake env lean VerifyAxioms.lean`: **PASS** (`103` declarations printed: `58` zero-axiom, `6` `[propext]`, `39` `[propext, Quot.sound]`; **`0` `sorryAx`, `0` `Classical.choice`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`**)
- **Deterministic Static & Safety Scan (`aletheia audit-check`):**
  - Target: `arm_a_lean_adelic/` with `--safety-scan --include-host-hygiene --lean-audit --allow-project-import WallBreakerA`
  - Result: **PASS** (`files_scanned=13`, `lean_files_checked=7`, `lean_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `bare_assert_count=0`, `pycache_count=0`)
- **Router Source Spot-Check of Reported `[P1]` Defects:**
  - Confirmed `[P1-1]` (`W1cGaugeSharpness.lean:40`, `STAGE1_REPORT.md:86`), `[P1-2]` (`W1cGaugeSharpness.lean:89`, `STAGE1_REPORT.md:87`), and `[P1-3]` (`arm_a_verify.py:41, 1854`) directly against source files.

---

## 3. Blinded External Auditor Report (`muse / muse-wonder-full-1.0`)

VERDICT: CONDITIONAL

**Verdict & Severity Counts:** `P0: 0 | P1: 3 | P2: 4` — no false mathematics found; conditional on formal-scope overclaims and an unverified preregistration lock. Source-only audit (no execution per constraints): Lean kernel acceptance and live-build claims are audited via the verifier logic in [arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:442), not independently re-run.

## Enumerated Defects

**[P0] None.** No `sorry`/`axiom`/`opaque`/`unsafe`/`native_decide`/`set_option`/`elab` in any `.lean` file; no contradictory-hypothesis vacuity in the main slope/Farkas/Bruhat–Tits theorems; no false solver mathematics found.

**[P1-1] Clone-splitting “all-`r` DtN invariance” is only an `Int` rescaling identity in Lean.** [W1cGaugeSharpness.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1cGaugeSharpness.lean:40): `w1c_clone_splitting_gauge_invariance (m : Nat) (w interiorRes phi_b : Int) (heq : interiorRes = 0) : w * interiorRes = 0 ∧ cloneSum m (w * phi_b) = (Int.ofNat m * w) * phi_b`. No `r`, graph, potential, nonlinear current `c·|Δ|^{r-2}Δ`, or `Λ_r` occurs in the statement, yet the docstring (lines 32–39) claims preservation “for EVERY `r > 1` and EVERY boundary probe”, echoed in [STAGE1_REPORT.md](arm_a_lean_adelic/STAGE1_REPORT.md:86). The genuine conductance-linearity argument is mathematically true and graph instances are Newton-verified in Python, but Lean proves only `cloneSum m x = m*x`. Fix: rename/re-scope as “algebraic core”, credit Python for graph-level invariance, or formalize graphs/DtN in Lean.

**[P1-2] `(-1,0,+1)` cumulant theorem proves list arithmetic, not graph derivatives.** [W1cGaugeSharpness.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1cGaugeSharpness.lean:89) `w1c_sharpness_wall_cumulant_triple` is closed by `decide` (line 107) over `dyadicWeightSum/FirstMom/SecondMom` of three hardcoded lists. The lists do faithfully encode the Python twins (series `c=[2,8,8,8,8]` drops `[1/2,1/8×4]`; uniform `[4×4]`; parallel depths `2,8`), and Python verifies `∂_rC=-2ln2`, `κ₂/(ln2)²=(-1,0,+1)` on real graphs — but the moment→derivative formulas (different for series vs parallel, lines 99–105 comments) are nowhere proved in Lean. Fix: scope the report attribution (line 87) to “moment certificate; graph separation by Python solver”, or formalize `C(r)` derivatives.

**[P1-3] Preregistration SHA-256 is asserted, never verified.** [arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:41) hardcodes `PREREG_LOCK_SHA256` and inserts it at line 1854; `build_verdict` (lines 1829–1876) never reads [PREREG_Q127.md](PREREG_Q127.md:1). `--check` therefore passes under a mutated preregistration. Fix: `safe_read_bytes` the prereg file and `require(sha256 == PREREG_LOCK_SHA256)`.

**[P2-1] KG_A1 coverage is bypassable (current tree clean).** `extract_public_lean_decls` regex at [arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:408) misses `lemma`, `private/protected/noncomputable` decls, `instance`, `axiom`, `structure/inductive` (e.g. `ZSqrt2`, `CharZeroSqrt2Ring`), derived instances, and multi-line names; `strip_lean_comments` (line 351) mishandles char literals containing `"` and raw strings; lakefile checks (lines 472–475) are substring-only (`moreLeanArgs`/`require` unchecked); extra files under `Lean/` are hashed but never rejected (`scanned_rel`, line 449, unused). Mitigated today: all 103 `theorem/def/abbrev` match [VerifyAxioms.lean](arm_a_lean_adelic/Lean/VerifyAxioms.lean:11) 1-to-1 by manual count, and any *used* `sorry`/axiom surfaces via live `#print axioms` whitelist (lines 566–570). Fix: fail on any other declaration keyword, parse TOML strictly, require exact file set.

**[P2-2] Unconnected formal glue (mathematics verified by hand/Python).** `w1a_farkas_no_delta_cloak` in [W1aYDeltaFarkas.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1aYDeltaFarkas.lean:191) assumes rows 1,2,6 directly; no Lean lemma derives them from `deltaDesignRowsR3`/`yTargetVecR3` (lines 135–160), proves `I₁^Y(1,-1,0)=1`, or `R_Δ(3)=5/2`; `r=2` equivalence is over `Int` voltages only. Hand-check confirms exact agreement (Python rebuilds the same `9×3` system independently). Similarly slope/Bruhat–Tits real bridges (`ln` monotonicity, dual-flux power) are external to Lean. Fix: add connecting lemmas or explicit scope notes.

**[P2-3] Tautological/thin statements and doc overreach.** `w1b_critical_wall_trichotomy` in [W1bBruhatTits.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1bBruhatTits.lean:239) is bare `Nat` trichotomy by `omega` with no `a,v≥1` domain; `w1b_supercritical_divergence` docstring (line 328) claims `R⁽ᴸ⁾>L` absent from its statement; `w1b_bt_boundary_conditions` docstring `D/D=1` fails at `L=0` (`D=0`). Report prose `-H(p)∈[-lnL,0)` excludes the verified `L=1` value `0`, and “across all probes” rests on 3 sampled probes. Fix: add hypotheses/claims or correct prose.

**[P2-4] I/O and gate-scope hardening minors.** `safe_read_bytes` ([arm_a_verify.py](arm_a_lean_adelic/arm_a_verify.py:106)) follows ancestor symlinks and misses same-size same-inode mutation; `safe_write_atomic_utf8_lf` (line 143) fsyncs the file but not the parent directory after `os.replace`. `KG_A6` in [PREREG_Q127.md](PREREG_Q127.md:57) also requires `3x -I` parity/`audit-check`/handoff, which the script lists only as external gates (lines 1855–1861) while still setting `kill_gates.KG_A6=true`. Fix: `openat`-style ancestor checks, directory fsync, and gate naming that distinguishes in-script R5 from external items.

## Lean 4 Formalization Audit Table

| File | Faithfulness | Soundness notes |
|---|---|---|
| [QuadSqrt2.lean](arm_a_lean_adelic/Lean/WallBreakerA/QuadSqrt2.lean:1) | Faithful | Descent irrationality, `posReal` cases sound; `zsqrt2Ring` model proves `CharZeroSqrt2Ring` satisfiable |
| [W1aYDeltaFarkas.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1aYDeltaFarkas.lean:1) | Faithful, glue gap [P2-2] | Matrix/target/cert hand-verified exact; unused `_g23` strengthens result; no positivity needed |
| [W1bBruhatTits.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1bBruhatTits.lean:1) | Faithful dual form | `Nat` subtraction guarded by `k<L`; uniqueness real (monotonicity assumed, satisfiable); thin trichotomy [P2-3] |
| [W1cSlopeInjective.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1cSlopeInjective.lean:16) | Faithful | `slopeLt` exactly encodes `S_m<S_n` (cross-multiplied `A_m^{n-1}<A_n^{m-1}`); Bernoulli step + finite chain + case split complete for `d=2..7,≥8`; `decide` only on closed `Nat` goals |
| [W1cGaugeSharpness.lean](arm_a_lean_adelic/Lean/WallBreakerA/W1cGaugeSharpness.lean:1) | Overclaimed [P1-1][P1-2] | True arithmetic; no graph/DtN formalization |
| [VerifyAxioms.lean](arm_a_lean_adelic/Lean/VerifyAxioms.lean:1) + build files | Exact for stated scope | 103/103 `theorem/def/abbrev` in order; structures excluded per prereg wording; `packages:[]`, `[[lean_lib]]` only, toolchain `v4.36.0` confirmed |

## Verifier, Gate (KG_A1..A6), R5 & Parity Audit Table

| Check | Result | Evidence |
|---|---|---|
| KG_A1 live axioms | Pass logic, hardening [P2-1] | Isolated temp `lake build` + ordered axiom parsing; only `propext`/`Quot.sound` permitted, `sorryAx`/`choice`/`ofReduceBool`/`trustCompiler` banned |
| KG_A2 Y–Δ/Farkas | Pass | Bisection sweep signs, `r=3` gap `√2-1`, `yᵀb=10√2-14≈0.14213562`, LS residual `0.06465` all mutually consistent Lean↔Python↔JSON↔report |
| KG_A3 Bruhat–Tits | Pass | Exact Thomas (dual) + independent nonlinear Newton agree; rescue fractions and Euler tails (`669` primes) hand-plausible and cross-consistent |
| KG_A4 `<1e-40` | Pass — suspicion refuted | Richardson extrapolation in `estimate_slope_from_bisection_solver` cancels `O(h²)`, leaving `O(h⁴)=1e-72` at `h=1e-18`; reported max err `9.03e-75` coherent, gate `require(err<1e-40)` enforced |
| KG_A5 multilayer | Pass numerically | Variational first/second derivative formulas re-derived correct; Newton FD cross-checks, exact `Fraction` DtN equalities gate every family |
| KG_A6 R5 controls | Pass, all genuine | `d=2` cloaked, `r=2` blind with correct `r=2` dual `(0,2,1,…)`, unweighted `63/32≠1365/1024`, bad cert rejected — all through real solvers, zero synthetic self-throws |
| JSON / `--check` parity | Pass | Duplicate-key/NaN/`-0.0`/underflow rejection correct; `strict_json_eq` distinguishes `bool`/`int`; `--check` requires byte equality for both artifacts; `N0` throughout, no `<home-dir>` leaks, zero bare `assert` statements |

VERDICT: CONDITIONAL
