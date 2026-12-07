# Pioneer Brief — `@neon-trig-1` (`Track S260` / `EXP-Q128`, Arm 1: Universal Pure-`Init` `TrigCReal` Niven & Algebraic-Cosine Engine)

## 0. Mandatory Profile & Context Hygiene
- Load ONLY `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` before coding (never load `publish/aletheia-corpus/`).
- Keep context `<350K`: use `rg -n` + bounded `<=120L` slices, never `StartLine=None` on large files.
- **Disjoint Write Scope:** ONLY write inside `$HOME/Projects/expedition/track-s260-trigcreal-unconditional-upgrade/arm1_niven_engine/` (plus isolated Lean build staging in `/tmp/s260_arm1_build/`, cleaned before closeout). NEVER mutate any file in `S243`, `S244`, `S249`, `S250`, `S259`, `arm2_s243_s244_upgrade/`, or `arm3_s249_nonade_upgrade/`.
- **Zero Leaks / Zero Bloat:** Zero `/home/` literals anywhere; `WEIGHTS=0 / ELF=0 / .pyc=0 / CRLF=0 / .lake=0` inside `expedition/`; `PYTHONDONTWRITEBYTECODE=1`; CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## 1. Locked Read-Only Anchors
- Preregistration: `$HOME/Projects/expedition/track-s260-trigcreal-unconditional-upgrade/PREREG_Q128.md` (`sha256:7245a56504751509faf072ede9d0a05e3dc3f26168ab9fa6e1cf0c63dea0aedf`).
- Source Manifest (34 sealed `.lean` SHAs): `$HOME/Projects/expedition/track-s260-trigcreal-unconditional-upgrade/SOURCE_ANCHOR_MANIFEST.json` (`sha256:42967a52d68f819d8090f57747740a7943a60c5944f6dedeb3b8a92df3afb369`).
- Read-Only Base Engine (`S259` Arm C `TrigCReal`, 6 files, `416` audited decls, `Lean 4.36.0`): `$HOME/Projects/expedition/track-s259-wall-breaker-continuum/arm_c_pisot_period/Lean/` (`RatQ.lean`, `ConstructiveReal.lean`, `TrigSeries.lean`, `ChebyshevNiven.lean`).
  - Existing exports already proved there: `RatQ`, `RegReal`, `CReal`, `cosCReal`, `sinCReal`, `cosCReal_add`/`sinCReal_add`/`cosCReal_sub`/`cosCReal_double`/`cosCReal_sq_add_sinCReal_sq`, `cheb2`, `cheb2Rat`, `cheb2Int`, `two_mul_cosCReal_nat_mul`, `TrisectBox`/`cosCReal_trisectTower`, `piHalf`, `piCReal`, `cosCReal_piHalf`, `cosCReal_pi`, `cosCReal_two_int_mul_pi`, `niven_irrational_over_pi`, `arccosOneThird`, `arccosThreeFifths`.
  - **Gap to close:** `S259` only proved `cosQ_strict_decrease` on `[3/4, 8/5]`, covering only `1/3` and `3/5` — no universal `arccosRat(p,q)` over all `(-1, 1)`, no constructive `sqrtCReal` / algebraic ring embeddings, no quadratic-cosine criterion, and no constructive `piCReal` Archimedes bracket!

## 2. Exact Deliverables (`KG_1_1 .. KG_1_6`)
Build a clean pure-`Init` Lean `4.36.0` library inside `arm1_niven_engine/Lean/` (`lakefile.toml` with `[[lean_lib]] name = "TrigCReal"`, `0` `[[require]]`, `lake-manifest.json` `"packages": []`, `lean-toolchain` `leanprover/lean4:v4.36.0`, `0` Mathlib) extending `S259`'s `TrigCReal` with:

1. **Universal Constructive `arccosRat` & `arccosCReal` (`KG_1_2`):**
   - Extend constructive strict decrease of `cosCReal` across ALL of `[0, piCReal]` (e.g., on `[0, piHalf]` via positive `sin` / Taylor bounds on subintervals, and on `[piHalf, piCReal]` via `cosCReal (piCReal - x) = -cosCReal x`).
   - Construct `arccosRat (p : Int) (q : Nat) (hq : 0 < q) (hlo : -(q : Int) < p) (hhi : p < (q : Int)) : CReal` (plus endpoints `±1 ↦ 0, piCReal`) proving `0 ≤ θ ∧ θ ≤ piCReal ∧ cosCReal θ = CReal.ofRat (p / q)`.
   - Construct `arccosCReal` (constructive bisection/trisection on `[0, piCReal]` for any constructive real `x : CReal` with `-1 ≤ x ≤ 1`, or for any bracketed target `x` via nested rational intervals).
   - Prove **`cos_rat_irrational_over_pi`**: for **EVERY** rational `p/q ∈ (-1, 1) \ {0, 1/2, -1/2}`, `∀ (m : Int) (k : Nat), 0 < k → CReal.ofRat (RatQ.ofNat k) * arccosRat p q ... ≠ CReal.ofRat (RatQ.ofInt m) * piCReal` (AND general version for ANY `θ : CReal` with `cosCReal θ = CReal.ofRat (p/q)`!).
   - Prove **`cos_sq_rat_irrational_over_pi`**: for **EVERY** `θ : CReal` with `4 * cosCReal θ * cosCReal θ = CReal.ofRat (p/q)` (`q > 0`, `p/q ∉ {0, 1, 2, 3, 4}`), `θ` is irrational over `piCReal` (plus constructive angle existence whenever `0 < p < 4*q` via `sqrtCReal`).

2. **Constructive Algebraic Ring Embeddings, Bridge & Quadratic-Cosine Criterion (`KG_1_3`):**
   - Construct `sqrtCReal` (for `r : RatQ`, `0 ≤ r`, satisfying `0 ≤ sqrtCReal r ∧ sqrtCReal r * sqrtCReal r = CReal.ofRat r`), yielding `sqrt2CReal`, `sqrt3CReal`, `sqrt5CReal`, `phiCReal := (1 + sqrt5CReal) / 2`.
   - Prove constructive **injective** ring homomorphisms (ZERO `Classical.choice`!):
     - `embedZSqrt2 : (Int × Int) → CReal` (`a + b√2`), `embedZSqrt3 : (Int × Int) → CReal` (`a + b√3`),
     - `embedZPhi : (Int × Int) → CReal` (`a + bφ`), `embedZPhiSqrt2 : ((Int × Int) × (Int × Int)) → CReal` (`(a+bφ) + (c+dφ)√2`).
   - Prove the **Universal Chebyshev Ring-Bridge Theorems**: define `IsRealPiRational (θ : CReal) : Prop := ∃ (m : Int) (k : Nat), 0 < k ∧ CReal.ofRat (RatQ.ofNat k) * θ = CReal.ofRat (RatQ.ofInt m) * piCReal`. Prove that `IsRealPiRational θ` implies the exact algebraic `cheb2` / `chebHom` / `chebZPhi` / `chebZSqrt2` / `chebRecip` identities in `ℚ`, `ℤ[φ]`, `ℤ[√2]`, `ℤ[√3]`, and `ℤ[φ,√2]` — giving Arm 2 and Arm 3 one-line unconditional upgrades!
   - Prove **`quad_cos_irrational_over_pi`**: for `2 * cosCReal θ = (a + b√d) / q` (`d ∈ {2, 3, 5}` or general square-free `d > 1`), BOTH non-monic norm obstruction AND Galois-conjugate `|σ(2 cos θ)| > 2` imply `¬ IsRealPiRational θ` unconditionally!
   - Prove **`archimedes_piCReal_bracket`**: `CReal.ofRat (223 / 71) ≤ piCReal ∧ piCReal ≤ CReal.ofRat (22 / 7)` (discharging `S243/SteklovEnvelope.lean`'s external-to-pure-Init Archimedes caveat!).

3. **Domain-Valid R5 Exact Rational-Angle Controls on `CReal` (`KG_1_4`):**
   - Constructively prove on `CReal` (NOT just algebraic `cheb2Rat`!):
     - `cosCReal 0 = 1`, `cosCReal piCReal = -1`, `cosCReal (piCReal / 2) = 0`,
     - `cosCReal (piCReal / 3) = 1/2`, `cosCReal (2 * piCReal / 3) = -1/2`,
     - `cosCReal (piCReal / 4) = sqrt2CReal / 2`, `cosCReal (piCReal / 6) = sqrt3CReal / 2`,
     - `cosCReal (piCReal / 5) = phiCReal / 2`, `4 * (cosCReal (piCReal / 10))^2 = 2 + phiCReal`,
     - `4 * (cosCReal (piCReal / 8))^2 = 2 + sqrt2CReal`, `4 * (cosCReal (piCReal / 12))^2 = 2 + sqrt3CReal`.
   - Every rational control MUST be constructively witnessed as `IsRealPiRational` (zero false-positive irrationality).

4. **Live Isolated Verification & `--check` Rederivation (`KG_1_1`, `KG_1_5`, `KG_1_6`):**
   - `arm1_niven_engine/Lean/VerifyAxioms.lean`: one `#print axioms` line for EVERY public `theorem`, `def`, and `abbrev` in `TrigCReal` (`0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`/`ofReduceNat`, `0` `trustCompiler`, `0` Mathlib).
   - `arm1_niven_engine/arm1_verify.py` (supporting default run AND `--check` exact rederivation):
     - Verifies exact on-disk SHA-256 of `PREREG_Q128.md`, `SOURCE_ANCHOR_MANIFEST.json`, and all 12 read-only `S259`+`S250` `.lean` files.
     - Copies `arm1_niven_engine/Lean/` to `/tmp/s260_arm1_build/`, runs live `lake build` + `lake env lean VerifyAxioms.lean`, parses every `#print axioms` output strictly (fail-closed), deletes `/tmp/s260_arm1_build/` (verifying `0` `.lake/` inside `expedition/`).
     - Runs independent exact-`Fraction` / `Decimal(prec=80)` checks on sample rational & quadratic cosines + domain-valid R5 negative controls (out-of-domain `p/q ∈ {1, -1, 3/2, q=0}` rejected by real input validator; rational angles `{0, ±1/2, ±√2/2, ±√3/2, ±φ/2}` classified rational; tampered source SHA rejected).
     - Programmatically emits `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (with `--check` strict JSON equality & markdown rederivation).
   - Enforce R4 `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) AND run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` on `arm1_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `--lean-audit --allow-project-import TrigCReal` on `arm1_niven_engine/Lean/`.

## 3. Cross-Arm Board Handoffs & Closeout
- **Early API Handoff (CRITICAL — DO NOT WAIT FOR FINAL SEAL):** As soon as your core `TrigCReal` module structure & theorem signatures compile (`arccosRat`, `arccosCReal`, `cos_rat_irrational_over_pi`, `cos_sq_rat_irrational_over_pi`, `sqrtCReal`/`sqrt2CReal`/`sqrt3CReal`/`phiCReal`, `embedZPhi`/`embedZSqrt2`/`embedZPhiSqrt2`, `IsRealPiRational` ring-bridge theorems, `archimedes_piCReal_bracket`), post a concise (`<=8L`, `<=1500 B`) board message addressed to `@neon-trig-2` and `@neon-trig-3` listing exact module names, theorem signatures, and file paths so they import `arm1_niven_engine/Lean/` directly without duplicating any engine code.
- **Final Closeout:** Update `update_steps` to all `done`, then in the SAME final turn call `post_message` (`<=8L`, `<=1500 B`, `[done]`, exact paths + SHA-256s of `arm1_niven_engine/Lean/` modules, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `KG_1_1..KG_1_6` + live axiom counts + `audit-check` PASS) AND `swarm_wait` (never end with `tool_calls=[]`).
