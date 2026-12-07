# Blinded Independent External Audit — Track S259 / EXP-Q127 Arm C (`arm_c_pisot_period/`) — Round 1

## Audit Provenance & Local Verification Receipt

- **Target:** `track-s259-wall-breaker-continuum/arm_c_pisot_period/` + `track-s259-wall-breaker-continuum/PREREG_Q127.md`
- **Audit Mode:** Blinded, read-only snapshot (`chmod -R a-w`), 100% clean neutral prompt (zero model/vendor/tier/harness/CLI names)
- **External CLI / Model:** `qwen` / `qwen4-max` (via `ext_worker_run.py --cli qwen --model qwen4-max --timeout 900`; served 100% by `qwen4-max`, zero fallbacks, `rc=0`, 14 turns / 29 assistant turns, `763.1s` API / `834.2s` wall)
- **Audit Verdict:** `CONDITIONAL` (**P0: 0 | P1: 1 | P2: 6**)

### Snapshot File SHA-256 Manifest (13 files, 10,755 lines)
| File | SHA-256 |
|---|---|
| `PREREG_Q127.md` | `0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6` |
| `arm_c_pisot_period/arm_c_verify.py` | `b7c066ad22fc2aafbf658710cf259d0e6c061ff1f02a5e4f60ab83c4a38b087a` |
| `arm_c_pisot_period/STAGE1_VERDICT.json` | `6c569cf868f80bde52fe255c58a45d67c2100e2299df0894154d8c319e98872a` |
| `arm_c_pisot_period/STAGE1_REPORT.md` | `199fb9be2ddfb886e265a02a214cbedeefd68e6db86eb45946ca3a05be4070d8` |
| `arm_c_pisot_period/Lean/lakefile.toml` | `cdfdc9e39acf38ae54567021d36e544a3f3a0abe82ecad3b9728de7900ff27cd` |
| `arm_c_pisot_period/Lean/lake-manifest.json` | `c6de79659af436799de0dd841864572f7cb404aae2ace14eaf09d4ef16c55361` |
| `arm_c_pisot_period/Lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `arm_c_pisot_period/Lean/TrigCReal.lean` | `049f243eecc9cdb21546723ba00f05cbfd973210ce71a834b37e94dfb1ef8eb5` |
| `arm_c_pisot_period/Lean/VerifyAxioms.lean` | `5bc5032eddfeccc80f40574fd8cdd3d0db1fcf73213d646cfe39c062459b412c` |
| `arm_c_pisot_period/Lean/TrigCReal/RatQ.lean` | `90dc7fead921178a0b87864f2cccff413428cd3e8efbd13cb36f80bbfd204fac` |
| `arm_c_pisot_period/Lean/TrigCReal/ConstructiveReal.lean` | `2d535df11e1ee8a2b84e7632e1eaa8894db25b46d34d84164981390f6e923ad6` |
| `arm_c_pisot_period/Lean/TrigCReal/TrigSeries.lean` | `ddf5987ec7eb1f7583cca6c9ac53e522ddffee8d6f3c5a987275e677da98c641` |
| `arm_c_pisot_period/Lean/TrigCReal/ChebyshevNiven.lean` | `ee8563bf55e549a8a5385cacae5500454c5423af0badae3027d1308fcbd06f9e` |

### Read-Only S250 Anchor Verification (4/4 Intact on Disk)
- `ContinuumCore/RatQ.lean`: `3f7b726235a34085acf7916bb00b2715b8a331c918228500d9eee1a4238b2143` (MATCH)
- `ContinuumCore/ConstructiveReal.lean`: `5ed4f097230370a342fd4b3f5e6176bc692176436af7e556849e5c9729a8fce0` (MATCH)
- `ContinuumCore/SinEnclosure.lean`: `a7b939b460aae9b0e70f2da211857143a2411c4caa3dea3c94258053648a078e` (MATCH)
- `VerifyAxioms.lean`: `2c647b35894df3292b5a2532742fc0f409a96e17bb3a1ef6d2f6ca11c2998195` (MATCH)

### Live Local Verification Receipt (Pre-Audit)
- **Live Lean 4.36.0 Build (isolated `/tmp` copy, zero `.lake` left in `expedition/`):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
  - `lake-manifest.json`: `packages = []` (zero external dependencies / zero Mathlib)
  - `lake build TrigCReal`: `Build completed successfully (12 jobs).`
  - `lake env lean VerifyAxioms.lean`: `RC=0`, `416/416` declarations audited: `28` zero-axiom, `5 [propext]`, `1 [Quot.sound]`, `382 [propext, Quot.sound]`; **`0` `sorryAx`, `0` `Classical.choice`, `0` `ofReduceBool`, `0` `trustCompiler`**, `0` errors, `0` warnings.
- **3x `-I` Parity (`arm_c_verify.py --check`):**
  - `python3 -I -B arm_c_verify.py --check`: `PASS` (`verdict_sha256=6c569cf8...`, `report_sha256=199fb9be...`)
  - `python3 -I -O -B arm_c_verify.py --check`: `PASS`
  - `python3 -I -B -W error arm_c_verify.py --check`: `PASS`
- **Workspace Hygiene:** `WEIGHTS=0`, `ELF=0`, `PYC=0`, `CRLF=0`, `BARE_ASSERTS=0`, zero `.lake`/`__pycache__` in tree.
- **`aletheia audit-check`:**
  - With `--safety-scan --include-host-hygiene --lean-audit --allow-project-import TrigCReal`: `status=PASS` (`files_scanned=12`, `lean_files_checked=6`, `lean_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `bare_assert_count=0`, `crlf_count=0`, `pycache_count=0`).
  - Without `--allow-project-import TrigCReal`: 8 `LEAN4_NON_INIT_IMPORT` findings solely for intra-project `TrigCReal.*` imports (`0` other findings).

---

## Independent Blinded Auditor Report (Verbatim)

All gates definitively reproduced from the real harness functions (read-only, no Lean build, no file writes). KG_C2 separation table and KG_C4 Stokes constants match the verdict/report exactly; the only verification-integrity defect is the confirmed tautological Euler control. I have 100% line coverage of all 13 files. Final report follows.

VERDICT: CONDITIONAL

## Executive Summary & Defect Counts

**P0: 0 | P1: 1 | P2: 6**

The package is mathematically sound at its core. I read **100% of all 13 files (10,755 lines)** in ≤450-line contiguous slices, ran a zero-trust keyword sweep, and **independently re-derived** every headline numeric result two ways: (i) from-scratch exact `Fraction`/`Decimal` re-implementations, and (ii) read-only import of the harness's pure functions (`python3 -B`, no `main()`, no bytecode writes, no `lake`/`lean` build per the audit constraint). All reproduced exactly:

- **Lean `TrigCReal`**: zero `sorry`/`admit`/`axiom`/`Classical.`/`native_decide`/`ofReduceBool`/`trustCompiler`/`unsafe`/`opaque`/`implemented_by`/`extern`/`partial`/`set_option`/`attribute`/`local instance`/`macro`/`elab`/`syntax` (the only 9 grep hits are header comments). `RatQ`/`CReal` are non-vacuous quotients (`ofInt_inj`, `ofRat_injective`); cos/sin series, addition, Pythagoras, Chebyshev multiple-angle, constructive trisection `piCReal`/`arccos*`, and the **unconditional** Niven theorems are genuine. Declaration coverage is **exactly 416/416** (import-confirmed: `expected == listed`, per-module 169/103/100/44).
- **KG_C2/C3/C4**: Garsia separations, Fricke–Vogt `I=4/1`, matched-`G₂=1/1` phason flip (Δ=1.410466e-3), mirror invariance (diff 0), Painlevé I `u₆₅` (268/110 digits), `S1_borel²·π=−3/5` (err 5.19e-20), `b₁=−1/8` (WKB-derived, Richardson err 8.6e-17), `d₂..₇>0`, Cole–Hopf 46-order exact match, Airy `1/(2π)` (err 7.05e-28) — all genuine, non-circular, reproduced.
- **SHAs**: `PREREG_Q127.md` = `0af035b6…` matches the lock; all 6 Lean source SHAs match `STAGE1_VERDICT.json`.

**Why not PASS:** one named, gate-contributing negative control is a **tautology on hardcoded data** (P1), plus six prose/hygiene/scope issues (P2). **Why not FAIL:** no P0; no flagship theorem is vacuous or axiom-smuggled, no kill gate is hardwired to pass, and the Stokes lock / Niven / Garsia / phason results are independently genuine.

---

## Enumerated Defects

### [P1] — 1 defect

**[P1-1] Tautological Euler "single Borel pole" negative control (feeds KG_C4 & KG_C6).**
- **File / lines:** `arm_c_pisot_period/arm_c_verify.py:1397–1404` (`euler_coeffs`, `euler_constant_ratio`), `:1414–1419` (`riccati_r5_ok`, `passed`), `:1465–1466` (verdict fields), `:1900` (report prose).
- **Mechanism:** `euler_coeffs[n] := Fraction((-1)**n * math.factorial(n))` hardcodes the *known* answer. The "verification" `((-1)**n * euler_coeffs[n]) / n! == 1` simplifies to `(-1)^{2n}·n!/n! = 1` — **identically true for every `n`, independent of any ODE**. The Euler equation `x²y' + y = x` is never solved or derived; the comment merely asserts `y_n = (-1)^n n!`. Thus `euler_constant_ratio` is always `True`, yet it is a conjunct of `riccati_r5_ok → KG_C4.passed` and of KG_C6's `R5_riccati_linearizable` control, and is reported as *"Euler linear ODE … confirms a single Abelian Borel pole (`True`)"*. This is precisely the R5-prohibited "trivial bypass of the real check." Relatedly, `linearized_higher_instanton_forcing_d_k_ge_2` is the literal string `"0/1 (exact linear truncation)"` (`:1465`) — the `d_{k≥2}=0` claim is *asserted*, not computed by running the multi-instanton recursion on the linearized equation.
- **Scope of impact:** Does **not** invalidate the Stokes lock or the genuine Airy–Riccati control (`cole_hopf_exact_match` over 46 orders + `airy_C_err=7.05e-28` are real and independently reproduced, and *imply* the single-pole/`d_{k≥2}=0` fact). The defect is that a named, gate-contributing "verification" computes nothing.
- **Minimal fix:** Derive `euler_coeffs` from the ODE recurrence and check the Borel-pole property against the *derived* sequence (or drop the Euler conjunct and its report claim, relying on the genuine Cole–Hopf match). Replace the `d_k≥2` string with an actual computation on the linearized equation, or explicitly label it an analytic consequence of the Cole–Hopf match rather than a computed check.

### [P2] — 6 defects

**[P2-1] Misleading Bruhat–Tits "opposite sign" contrast.** `arm_c_verify.py:1044–1046` (docstring) and `STAGE1_REPORT.md` §4.3 claim `d_r ln R_tree|₂ = +ln(p)/(p²−1) > 0` is *"opposite sign to finite-ladder quasicrystal `d_r ln G_r|₂ < 0`"*. Since `ln R = −ln G`, the ladder's `d_r ln R = +2.56 > 0` has the **same** sign as the tree; the "contrast" is an R-vs-G observable-choice artifact, not a genuine quasicrystal/tree distinction. The formula, FD check (err ~1e-26), and prime sum `0.539189 < −ζ'(2)/ζ(2) ≈ 0.56996` are correct; `bt_ok` is unaffected. **Fix:** compare like observables and reframe the genuine contrast as Type P (algebraic ladder) vs Type Π (transcendental prime sum); delete the "opposite sign" wording.

**[P2-2] Float contamination in Sturmian word construction.** `arm_c_verify.py:825–826` (`_sturmian_word`): `int(math.floor(float(Decimal)))` downcasts an 80-digit `Decimal` to `float` before flooring. I confirmed the words are correct for all tested `c_perp` via exact `Decimal` floor (no actual error), but this is a latent precision hazard inconsistent with the exact-`Q` purity claim. **Fix:** `Decimal.to_integral_value(rounding=ROUND_FLOOR)`.

**[P2-3] Garsia bound prose overgeneralization.** `STAGE1_REPORT.md` §3: *"every Pisot number satisfies `h ≥ prod_{j≥2}(1−|θ_j|)` for all N"*. This holds for `{0,1}` digit expansions (difference coefficients in `{−1,0,1}`); all three tested Pisot numbers have `floor(β)=1`, so the instances are correct, but the universal claim needs a digit-dependent factor for larger canonical alphabets. **Fix:** qualify "for `{0,1}` digits" or include the `M^{−(d−1)}` factor.

**[P2-4] Axiom-coverage scope nuance.** `VerifyAxioms.lean` covers the **416 explicit `theorem`/`def`/`abbrev`** declarations 1-to-1 (import-confirmed exact). Structure-generated projections/constructors (`PreRat.num/den/den_pos/mk`, `RatInterval.lo/hi/valid`, `RegReal.approx/regular`, `NestedTower.iv/nested/width_bound`, `TrisectBox` fields) and typeclass instances are not individually `#print axioms`-listed. They are definitionally trivial and transitively exercised by covered declarations — **no soundness risk** — and this matches the prereg's "theorem/def/abbrev" scope, but is narrower than "all public declarations." **Fix (optional):** state the scope explicitly or add structure projections.

**[P2-5] `--check` not self-contained in this snapshot.** `run_kg_c1` requires the S250 anchors (`../track-s250-continuum-core-option2/core/…`) and `scratch/WALL_BREAKER_SYNTHESIS_Q127.md`; `sha256sum` reports these **absent** here. `--check` therefore **fails closed** (correct), but the package cannot be re-derived end-to-end in isolation, and the verdict's S250 `matched: True` reflects the original environment (not re-verifiable here). Lean compilation/axiom-purity was not run per the audit constraint (assumed verified separately). **Fix:** bundle anchors or document the external dependency; fail-closed behavior itself is correct.

**[P2-6] KG_C6 scope naming narrower than prereg.** `STAGE1_VERDICT.json` KG_C6 encodes only the 4 R5 controls; prereg KG_C6 also lists "3× −I parity, `--check` exact rederivation, audit-check PASS, handoff," and there is no explicit `in_script_plus_external_cli` / "external review pending" marker. **Honesty is preserved** — nothing falsely claims external audit completion (this audit is that external step). **Fix:** add an explicit in-script-vs-pending-external scope field and evidence fields for the parity/audit-check/handoff items.

*Minor observations (not counted):* Salem `max|conj|` is asserted as exactly `1.0` (structurally true for `x⁴−x³−x²−x+1`) while Perron's is computed numerically — a rigor asymmetry, not an error; `mirror_pair_exact` is reported but not a conjunct of KG_C3 `passed` (truthfully `True`); M5/M6 neural ratios are board-reported inputs and "non-Pisot bulk" is trivially true for non-integer rationals (honestly labeled a cross-arm heuristic).

---

## (a) Lean 4 `TrigCReal` Formalization Audit

**Configuration:** `lakefile.toml` = `[[lean_lib]] TrigCReal` only (no `lean_exe`, no deps); `lake-manifest.json` `packages = []` ✓ (zero Mathlib); `lean-toolchain` = `leanprover/lean4:v4.36.0`; `TrigCReal.lean` imports the 4 modules only. Forbidden-construct sweep: **clean** (9 hits, all comments).

**Flagship definitions & theorems (1-line checks):**

| Symbol | File | Check |
|---|---|---|
| `PreRat.eqv` / `RatQ` | RatQ | Cross-multiplication equivalence; `Quot` with `mk_eq_mk_iff` both directions; `ofInt_inj` ⇒ **non-collapsed** ✓ |
| `RatQ` field/order | RatQ | All ring/field/linear-order axioms proved constructively (`omega`/`decide` on `Int`, decidable `by_cases`); `le_of_forall_add_invNat` Archimedean ✓ |
| `RegReal` / `CReal` | ConstructiveReal | Cauchy modulus `1/(m+1)+1/(n+1)`; `equiv` `≤2/(n+1)`; `ofRat_equiv_iff ↔ p=q`, `ofRat_injective` ⇒ **non-vacuous**; field ops via `boundNat` scaling; `le_antisymm→equiv` ✓ |
| `NestedTower.toCReal` | ConstructiveReal | Midpoint tower, `width ≤ 1/(k+1)`, `lo ≤ toCReal ≤ hi` ✓ |
| `cosTermQ`/`sinTermQ`/`trigSteps` | TrigSeries | mod-4 coefficients; explicit Cauchy modulus; tail `≤1/(k+1)` via geometric `expTerm` bound ✓ |
| `cosQ_add`/`sinQ_add` | TrigSeries | Full ε-proof, Cauchy-product coefficient identity (`expTerm_binomial` + 16-case `decide`) ✓ |
| `cosQ_sq_add_sinQ_sq` | TrigSeries | From `cosQ_add x (−x)` ⇒ `cos²+sin²=1` ✓ |
| `cosRegQ_lipschitz`/`sinRegQ_lipschitz` | TrigSeries | Global 3-Lipschitz, constructive ✓ |
| `cosCReal`/`sinCReal` | TrigSeries | `Quot.lift` via `cosRegC`/`sinRegC` (approx `6k+5`), `resp_equiv` proved ⇒ well-defined on quotient ✓ |
| `cosCReal_add`/`_sq_add_sinCReal_sq`/`_double` | TrigSeries | Addition, Pythagoras, double-angle on `CReal` ✓ |
| `cosQ_ge/le_partial_four_mul*` | TrigSeries | Alternating Maclaurin brackets on `[0,2]` (constructive IVT feed) ✓ |
| `cheb2Rat`/`cheb2`/`cheb2Int` | ChebyshevNiven | `T₀=2,T₁=u,T_{n+2}=uT_{n+1}−T_n`; homogenized `a·T_{n+1}−b²·T_n` ✓ |
| **`two_mul_cosCReal_nat_mul`** | ChebyshevNiven | `2·cosCReal(n·θ)=cheb2 n (2·cosCReal θ)`, induction from `cosCReal_add_add_sub` ✓ genuine multiple-angle |
| `cosQ_strict_decrease` | ChebyshevNiven | On `[3/4,8/5]`, `cos a−cos b ≥ (b−a)/6` via rational sin/cos brackets ✓ |
| `TrisectBox`/`trisectStep`/`trisectTower` | ChebyshevNiven | **Decidable** trisection (`if 2·target ≤ c1+c2`), width ×2/3, bracket invariants proved both branches; `NestedTower` ✓ no Choice/IVT axiom |
| `cosCReal_trisectTower` | ChebyshevNiven | Squeeze ⇒ `cosCReal(root)=target` ✓ |
| **`piHalf`/`piCReal`** | ChebyshevNiven | Root in `[3/2,8/5]` (⇒ `π∈[3,3.2]`, positive); `piCReal=piHalf+piHalf` ✓ |
| **`cosCReal_piHalf`/`cosCReal_pi`/`sinCReal_pi`/`cosCReal_two_pi`/`sinCReal_two_pi`** | ChebyshevNiven | `cos(π/2)=0`, `cos π=−1`, `sin π=0`, `cos 2π=1`, `sin 2π=0` ✓ |
| `cosCReal_two_nat/int_mul_pi` | ChebyshevNiven | `cos(2mπ)=1` ∀ `m:Int` (induction + negation) ✓ |
| **`arccosOneThird`/`cosCReal_arccosOneThird`** | ChebyshevNiven | Box `[1,5/4]`, `cos=1/3` ✓ (arccos(1/3)≈1.231∈[1,1.25]) |
| **`arccosThreeFifths`/`cosCReal_arccosThreeFifths`** | ChebyshevNiven | Box `[4/5,1]`, `cos=3/5` ✓ (≈0.927∈[0.8,1]) |
| `exists_prime_dvd`/`bezoutAux`/`prime_euclid_nat` | ChebyshevNiven | Constructive least-divisor-is-prime + explicit Bézout Euclid lemma ✓ no Mathlib |
| `not_dvd_cheb2Int`/`cheb2Rat_ne_ofInt` | ChebyshevNiven | `p∣b, p∤a ⇒ p∤T_{n+1}`; reduced denominator of `T_n(a/b)` is `b^n` ⇒ never integer (`b≥2,n≥1`) ✓ |
| **`niven_irrational_over_pi`** | ChebyshevNiven | Hypotheses `2≤b`, `gcd|a|b=1`, `2cosθ=a/b`; conclusion `∀ m:Int, q:Nat, 0<q → q·θ ≠ m·π`. **Correct quantifiers** (`q>0` excludes the trivial `q=0`; `m:Int` covers all signs); no smuggled irrationality hypothesis; proof via `cheb2(2q)(a/b)=2∈ℤ` contradiction ✓ **non-vacuous** |
| **`arccos_one_third_irrational_over_pi`** | ChebyshevNiven | `niven … 2 3` + `cos=1/3`; **zero-hypothesis unconditional** `arccos(1/3)/π∉ℚ` ✓ |
| **`arccos_three_fifths_irrational_over_pi`** | ChebyshevNiven | `niven … 6 5` + `cos=3/5`; **unconditional** `arccos(3/5)/π∉ℚ` ✓ |
| **`rational_angle_one_half_control`** | ChebyshevNiven | `cheb2Rat 3 1 = −2 ∧ cheb2Rat 6 1 = 2` by `decide` ✓ (positive control: integer `2cosθ=1` ⇒ finite Chebyshev order; note: stated as the Chebyshev finite-order fact, not a literal `cos(piCReal/3)=1/2` evaluation) |

**Full-file coverage receipt (100% of every file):**

| File | Lines | Slices read |
|---|---|---|
| PREREG_Q127.md | 99 | 1–99 |
| STAGE1_REPORT.md | 122 | 1–122 |
| STAGE1_VERDICT.json | 1015 | 1–450, 451–900, 901–1015 |
| arm_c_verify.py | 1996 | 1–450, 451–900, 901–1350, 1351–1800, 1801–1996 (+ targeted re-reads 220–279, 311–320, 825–838, 960–1123, 1390–1474) |
| lakefile.toml / lake-manifest.json / lean-toolchain / TrigCReal.lean | 7/6/1/21 | full |
| VerifyAxioms.lean | 436 | 1–436 |
| RatQ.lean | 1369 | 1–450, 451–900, 901–1350, 1351–1369 |
| ConstructiveReal.lean | 1196 | 1–450, 451–900 (+gap 876–905), 901–1196 |
| TrigSeries.lean | 2878 | 1–450, 451–900, 901–1350 (+gap 1326–1355), 1351–1800 (+gap 1761–1805), 1801–2100, 2101–2400, 2401–2700, 2701–2878 |
| ChebyshevNiven.lean | 1609 | 1–320, 321–640, 641–960, 961–1280, 1281–1609 |

**Coverage summary:** import of the real `_extract_public_lean_decls(LEAN_SRC_DIR)` returns **416** names, `== VerifyAxioms` list **exactly** (order-sensitive), per-module **RatQ 169 / ConstructiveReal 103 / TrigSeries 100 / ChebyshevNiven 44**. All `private` helpers correctly excluded. Axiom-purity (`{propext, Quot.sound}`, 28 zero-axiom) rests on the separately-assumed Lean compilation; by exhaustive source inspection every proof is constructive and uses no forbidden construct.

---

## (b) KG_C2 & KG_C3 Audit

**KG_C2 — Garsia separation (real `run_kg_c2()` reproduced, `passed=True`):** exact `int`/`Fraction` companion-matrix reduction dedups algebraically-equal digit tuples (no float in dedup); 80-digit `Decimal` evaluation. Minimal polynomials/companions verified: φ `x²−x−1`→`[1,1]`; τ₃ `x³−x²−x−1`→`[1,1,1]`; ρ `x³−x−1`→`[1,1,0]`; Salem `x⁴−x³−x²−x+1`→`[−1,1,1,1]`; Perron `x³−4x−1`→`[1,4,0]`. Reproduced table: φ `h=0.618034≥0.381966`; τ₃ `0.543689≥0.068984`; ρ `0.079596≥0.017204` (ratio 0.4302, honestly <1); Salem `0.024859` (ratio 0.1021, Garsia 0); Perron `0.006786` (maxconj 1.860806>1, ratio 0.0591); π `0.001363` (ratio 0.0096). `dist(β⁴⁸,ℤ)`: φ 9.3e-11, τ₃ 6.3e-7, ρ 1.68e-3 (<5e-3 ✓). `strict_gap_ratio = 0.079596/0.006786 = 11.73 > 10` ✓. Contrasts are **mathematically genuine** (uniform analytic Garsia lower bound for Pisot vs finite-N collapse for non-Pisot); see [P2-3] prose caveat and [P2-2]/Salem note.

**KG_C3 — Fricke–Vogt / phason / BT (reproduced):** `MA=[[E−vA,−1],[1,0]]`, `MB` likewise, `det=1`; Fibonacci matrix word; traces satisfy `t_{n+2}=t_{n+1}t_n−t_{n−1}` exactly; `I=x²+y²+z²−xyz−4` conserved at all 21 steps and equals the **derived** `(vA−vB)²` (fib `4/1`, generic `121/36`, periodic `0/1`) — non-tautological. Ladder: exact `Fraction` Kirchhoff solve, conductances normalized so `G₂=1/1` exactly (gate raises otherwise); envelope slope `Σ c·|dv|²·ln|dv|` (line 1009 uses `abs` ✓) cross-checked against from-scratch Newton FD at `r=2±1e-12` (err ~2.6e-24, kres ~1e-79). Reproduced slopes: fib `−2.565724086301414`, flipped `−2.564313620221552` (Δ=1.410466e-3 > 1e-4 ✓ interior AB→BA flip preserving multiset {0:5,1:8}), periodic `−2.471317002101661` (shift-invariant ⇒ Δ=0 ✓), mirror words `0110110101101`/`1011010110110` identical slope (diff 0 ✓). Sturmian/tribonacci/plastic words independently confirmed with exact floor. BT: `R=1/(1−p^{−r/(r−1)})`, `d_r ln R|₂=+ln(p)/(p²−1)` (sign derivation correct), FD err ~5.9e-26, prime sum over {2..29} = `0.53918899` (honestly "approaching" `−ζ'(2)/ζ(2)≈0.56996`). **Defect:** [P2-1] sign-contrast prose.

---

## (c) KG_C4 — Painlevé I & Airy–Riccati Audit

**Painlevé I (real `run_kg_c4()` reproduced, `passed=True`, N=65):** `u_n = (25(n−1)²−1)/48·u_{n−1} − ½Σ_{k=1}^{n−1}u_k u_{n−k}`, `u₀=1` — genuinely derived from `u²−u''/6=z` (I re-derived the recurrence from the ODE and matched `u₀..u₄ = 1, −1/48, −49/4608, −1225/55296, −4412401/42467328`; `u₆₅` 268/110 digits). **Zero hardcoded target constants in the estimator.** WKB `b_m` recursion independently gives `b₁=−1/8` (derived, not assumed); multi-instanton `d_k=Σd_j d_{k−j}/(2(k²−1))` gives `1, 1/6, 1/48, 1/432, 5/20736, 1/41472, 7/2985984` (all >0 ✓). Richardson/Neville in `1/n` (order 20) on `u_n·A^{2n−1/2}/Γ(2n−1/2)`, `A=8√3/5`: `C_est=−0.1181749722449286514423…`, rel_err **4.32e-20** vs `−3^{1/4}/(2π^{3/2})` (used **only** for error comparison, not baked in). `S1_borel²·π = (A/2)·S1_gikm²·π = −3/5` (err 5.19e-20); `S1_gikm²·π=−√3/4`; subleading `b₁` Richardson err 8.6e-17. The action `A` is a theoretical input cross-validated by the 1e-20 convergence (non-circular). **Airy–Riccati negative control:** direct Riccati recursion vs Cole–Hopf formal-division from the Airy linear ODE match **exactly in `Fraction` at all 46 orders**; Airy Stokes via the **same** Richardson extractor → `1/(2π)` err 7.05e-28. **Defect:** the Euler conjunct is tautological [P1-1] and `d_{k≥2}=0` is a hardcoded string; the genuine Cole–Hopf match nonetheless implies the linearizable/single-pole conclusion.

---

## (d) KG_C5 / KG_C6, R5 Controls, Novelty & 4-File Parity

**`--check` integrity:** re-runs all gates incl. live `lake build` + `lake env lean VerifyAxioms.lean` in a temp copy (fails closed via `RuntimeError` on non-zero rc / missing lake); strict JSON equality is **type-strict** (`type(a) is not type(b)` distinguishes `bool`/`int`), rejects NaN/Inf and duplicate keys, key-set exact (no `.get()` default masking; the one `.get(...,None)` in KG_C6 is paired with an explicit membership conjunct ⇒ fail-closed); canonical-byte SHA comparison of both JSON and report; `overall_status != "PASS"` raises before write. No bare `assert` (grep: only docstring/help text), no `shell=True`, no `/home/` literals (paths via `Path(__file__).resolve()`). **Caveat [P2-5]:** external S250/synthesis anchors absent here ⇒ `--check` fails closed in this snapshot (correct), not re-verifiable in isolation.

**R5 negative controls (all four):** `R5_periodic_crystal_phason_null` (real solver, Δ=0 ✓), `R5_non_pisot_collapse` (reuses genuine KG_C2 ✓), `R5_rational_angle_control` (real `cheb2Rat` denominators `3^n`/`5^n` for n=1..20 + `T₃(1)=−2,T₆(1)=2`, independently confirmed ✓), `R5_riccati_linearizable` (genuine Cole–Hopf/Airy **but contains the tautological Euler conjunct [P1-1]**). No self-throws / out-of-range bypasses; `_cheb2_rat`'s `n`-guard is boundary validation fed valid inputs.

**KG_C5:** `strict_gap_ratio=11.73>10` genuine; M5/M6 (1.451/1.263) are board-reported inputs classified via mean-tail-dist — honestly labeled cross-arm heuristic (non-integer rationals are trivially non-Pisot; not a deep spectral claim).

**KG_C6 / novelty honesty:** verdict/report claim only **in-script** Stage-1 PASS (6/6); **no false external-audit-completion claim** (this audit is the external step). Scope naming gap [P2-6]. Novelty is calibrated **N0** throughout: Niven's theorem, Garsia separation, Fricke–Vogt invariant, Painlevé I Stokes constant, Airy/Cole–Hopf are reproduced/formalized classical results — no inflated novelty or cross-domain smuggling detected.

**4-file exact parity:** `PREREG_Q127.md` SHA `0af035b6…` = lock = report = verdict ✓; 6 Lean source SHAs match verdict ✓; theorem count 416 (169/103/100/44) consistent across prereg/report/verdict/extractor ✓; thresholds (N≥40→65, `S1²π=−3/5`, `I=4/1`, `G₂=1/1`, gap>10, kill-gate numeric bounds) consistent ✓; every report table value matches the verdict and my independent rederivation ✓. The only prose-vs-math drifts are [P2-1] (BT sign) and [P2-3] (Garsia universality); the only verification-integrity drift is [P1-1] (Euler).

**Bottom line:** sound, genuinely verified mathematics with one real control-integrity defect (tautological Euler check) and six prose/hygiene/scope issues. Fix [P1-1] (and ideally [P2-1]/[P2-2]) before promotion; the flagship Lean theorems and the KG_C2/C3/C4 numeric locks require no correction.
