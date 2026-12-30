# Ping-Pong Critique: META-08 Universal Pure-Init Lean Kernel

Adversarial review of `CoreCertKernel.lean` (664 lines, Lean 4.37.1, commit `6be762c4573d`), the report, and the four Python verifiers. Counts below were re-derived by running `audit_lean_corpus.py` on the exact bytes (SHA-256 `47071940…a7eaa89`), not copied from the report.

## 1. Non-Vacuity & Exactness Audit

**Mechanical sweep (re-run, not trusted):** 64 `theorem` declarations, 25 `def`, 5 `structure`, 4 private. Imports: `["Init"]` exactly. Zero matches for `sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|sorryAx` (grep RC=1, and the audit's `FORBIDDEN` regex agrees). Exactly one kernel decision site (`certifiedForm`, `decide +kernel`) and one predicate-valued `decide` (`gramCheck.check`). All 10 `Examples` applications are 2–7 lines including statements (R4 replay confirms: max is `retain` at 7), so the "<10 lines each" claim holds on the committed bytes.

**Engine-by-engine adversarial verdict:**

| # | Engine (theorems) | Vacuity verdict | Adversarial notes |
|---|---|---|---|
| 1 | `total`/`linear`/`scale`/`fubini`/`telescope`/`mono`/`nonneg` (11) | Non-vacuous; hypotheses trivially satisfiable | `mono`/`nonneg` take `∀ i ∈ s` (List membership), so duplicate indices multiply constraints. Semantics enforced and documented ("lists count occurrences"), but a caller passing a duplicated list gets a stronger hypothesis set than intended. Not unsound. |
| 2 | `ldl`/`sos`/`psd`/`cauchy` (4) | Non-vacuous; witness: diagonal `A` with `L i j = if i = j then 1 else 0`, `d k = A k k` | `ldl`'s `fac` hypothesis is the whole content; the theorem is a transport, not a finder. `cauchy` is proved by adjoining one cross term per induction step, no division by a norm, so it survives in any `OrderedRing`. `psd` accepts singular factorizations (zero pivots allowed); strict positivity would need a rank condition, correctly not claimed. |
| 3 | `conic`/`weakDuality`/`conicDuality`/`floorBound`/`residueBound`/`splitBound` (6) | Non-vacuous; witness for `weakDuality`: `A = 0, b = 0, c = 0, x = 0, y = 0`; witness for `splitBound`: the mod-3 bounds (10, 11, 9) → cap 10 | **F1 (real gap):** `conicDuality` hard-wires pairings `p q : X → X → Rat` while every other engine is generic over `R`. Generalization gap, not unsoundness. `residueBound` uses `Int.ediv` (floor), and the R4 replay exhausts residues for moduli 1–9 with endpoints −18..18, so the negative-endpoint claim is checked, not asserted. |
| 4 | `Box` interval arithmetic (11) | Non-vacuous; `mul_sound` corner hull is exact for interval multiplication | **F2 (watch):** a hand-built `⟨hi, lo⟩` with `hi < lo` is memberless, so every `*_sound` theorem is vacuously safe there (membership hypothesis unproducible). Sound, but a `valid : lo ≤ hi` guard field would make the invariant explicit. `inv`/`div` correctly demand `away`. |
| 5 | `Poly` Chebyshev/Fejér (9) | Non-vacuous; `fejer` witness: any `q`, `x = 0` | **F3 (scope, honestly reported):** only the supplied-factor direction of Fejér–Riesz is proved (`corr = A² + (1−x²)B² ≥ 0`); the existence direction is not claimed. `phase` works at `y = 0` because the pair stores `A, B` in `A + i y B` unconditionally. `horner_spec` offset identity checked by induction. |
| 6 | `Metric` radii/contraction/Banach (6) | Non-vacuous; `margins` witness `Y=1/8, Z=1/4, W=1/8, r=1` gives `p=−1/2`, `q=1/2` (matches R4 `radii → "1/2"`); the report's rejected witness `Y=1/8, Z=0, W=3/4` correctly fails `q < 1` | **F4 (real gap):** `banach` rests on a custom `CompleteBall` (offset Cauchy with factor 2) plus an explicit Archimedean hypothesis; neither is discharged for any concrete space in the file. The engine is hypothesis-complete but instance-empty today. `decay` uses `Classical.byContradiction`, consistent with the `Classical.choice` dependency in `checks.json`. |
| 7 | `reindex`/`orbitZero`/`orthogonal` (3) | Non-vacuous; witness: `s = [0,1,2,3]`, `T` = rotation, `f i = (−1)^i`, `a = −1` | `orbitZero`'s `eig` and `orthogonal`'s `nz` quantify over the whole type `I`, not just `s`. Stronger than needed, satisfiable for characters, and it is what makes the one-line `oddOrbit` application work. |
| 8 | `VerifiedCertificate`/`reflect`/`gramCheck` + `squareGap`/`countOnes`/`shiftSum` (5) | Non-vacuous; accepted witness `⟨2,−1,2,−1/2,3/2⟩`, rejected pivot `1/2` (negative control lives in `recheck.py`'s `Dependencies.lean`, not just in prose) | `reflect` reports zero axiom dependencies; the other 14 inspected declarations report only `propext, Classical.choice, Quot.sound` (checks.json). The Boolean checker may reject valid inputs (incompleteness is declared in the doc comment), which is the right trust direction. |

**Applications (10):** all non-vacuous. `clockCap` and `wiener` are one-identity witnesses (`squareGap`); thin but honest — they exercise the engine rather than prove new mathematics. `certifiedForm` is the only closed-word computational claim and it carries a rejected-mutation control. `traceBound` correctly routes through `cauchy` with the constant vector rather than re-proving Cauchy–Schwarz.

**Counting honesty:** "8 engines / 64 theorems" is presentational. The 64 include the 10 examples, 4 private helpers, and 4 `@[simp]` equation lemmas (`empty`, `cons`, `T_zero`, `T_one`). The reusable interface count of 8 matches the report's own table. No inflation found, but the PR text should say "64 declarations of which 54 are library theorems" if we want zero pushback.

**Verifier audit:** `run_r4.py` re-derives everything from the 13 pinned sources (digests checked before and during), rejects 39 mutations with explicit exception checks (no bare `assert`, no float literals, no `eval`/`exec` — enforced by its own AST scan under `-I -O` where `assert` would vanish), and `verify_package` re-runs the replay under three flag sets comparing bytes to `R4.txt`. `recheck.py` pins the compiler commit, rebuilds in a `TemporaryDirectory`, and kills children above 925,000 KiB sampled RSS. One soft spot: the RSS monitor samples `/proc`, so it cannot enforce an allocator-level cap; the report says this itself. Agreed, and it is the correct disclosure.

## 2. Corpus Audit & Missing Engine Hunt

**The two corrected assumptions from the 528-theorem corpus audit** (both confirmed in `compatibility.py` and `checks.json`):

1. **FastMatMulCert:** the assumption "one `decide +kernel` can digest the full 2,025-equation coefficient table" was wrong (stopped at 928,248 KiB). Correction: a private three-case eliminator plus splitting the first three quantifiers gives 27 decisions of 75 coefficients each, passing at 501,652 KiB with all public statements byte-identical after header masking.
2. **SubspaceCoveringBounds:** the assumption "39 diagnostics = 39 defects" was wrong. All 39 cascade from one parse error (`:= by omega;` binding the outer tactic inside the inner proof); parenthesizing fixes all of them. Diagnostic count is not defect count.

(A third, smaller correction: the 20 `if_pos`/`if_neg` deprecations across four files were assumed to need semantic repair; they are a mechanical rename to `ite_eq_left`/`ite_eq_right` plus one `Int.natCast_nonneg`.)

**Coverage matrix across the wave:**

| Family | Already covered by the 8 engines | Gap |
|---|---|---|
| META-05 PDE / information inequalities | PDE side: `margins`, `newton`, `krawczyk`, `pdeTest`; quadratic information bounds: `cauchy`, `psd`, `weakDuality` | Entropy/log-concavity side: `Init` has no `Real.log`, so no information inequality with a logarithm can even be stated. Needs a tangent-certificate engine (signature below) that certifies convexity claims from supplied rational witnesses. |
| META-07 cyclotomic / Ramanujan | Character-sum side: `orbitZero`, `orthogonal`, `oddOrbit`, `reindex`; correlation side: `Poly.corr_norm`, `fejer`, `cosineLower` | Polynomial-identity side: there is no convolution primitive anywhere in the file, so `xⁿ−1 = ∏_{d∣n} Φ_d(x)` and Ramanujan-sum recurrences cannot be stated. Needs engine 9. |
| CLOUD-U16 mod-3 Farkas duals | Fully covered: `weakDuality` + `conic` + `splitBound` residue tightening; R4 replays moduli 1–9 exhaustively | None. This family is the poster child for the existing engines. |
| Door 71/76 circuit-level qLDPC distance | Partially: `FaultTolerantCircuit` proves binary propagation, symplectic preservation and order transfer | Distance transfer needs walk enumeration with multiplicity; nothing in the 8 engines counts walks. Needs engine 10. |
| constantterm / gln jet filtrations | Not covered | Jet filtrations are truncated-series arguments; they need the convolution primitive (engine 9) plus a graded-piece decomposition on top. Engine 9 is the prerequisite. |

**Highest-ROI missing engines, with exact proposed signatures** (proposals, not yet compiled; all stay inside `Init` + the typeclass pattern the file already uses):

**Engine 9 (highest ROI): coefficient-list convolution over `Int`.** Unlocks META-07's polynomial side, constantterm/gln jet filtrations, and gives FastMatMulCert-style coefficient transport a reusable home.

```lean
namespace Conv

/-- Sparse polynomial addition on coefficient lists, lowest degree first. -/
def add : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

/-- Convolution: `conv p q` has coefficient `Σ_{i+j=k} p_i q_j` at position `k`. -/
def conv : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => add (q.map (fun b => a * b)) (0 :: conv p q)

theorem conv_comm (p q : List Int) : conv p q = conv q p

theorem conv_assoc (p q r : List Int) : conv (conv p q) r = conv p (conv q r)

/-- `[1]` is the unit; `[-1,0,…,0,1]` (n zeros) is xⁿ − 1. -/
theorem conv_one (p : List Int) : conv [1] p = p

/-- Cyclotomic factorization: xⁿ − 1 is the convolution product of Φ_d over d ∣ n.
Needs a divisor enumeration over `List.range (n+1)` filtered by `∣`, plus exact
division `divExact` with a `conv (divExact p q) q = p` soundness theorem. -/
theorem xpow_sub_one_factor (n : Nat) (hn : 0 < n) :
    xpowSubOne n = ((List.range (n + 1)).filter (fun d => d ∣ n ∧ 0 < d)).foldr
      (fun d acc => conv (cyclotomic d) acc) [1]
```

**Engine 10: walk enumeration with multiplicity.** Unlocks Door 71/76 circuit-level distance and Moore-style bounds; pairs with `total` for the counting side.

```lean
namespace Walk
variable {I : Type}

/-- Walks of length n from `a`, as a list counted with multiplicity. -/
def from (adj : I → List I) (a : I) : Nat → List I
  | 0 => [a]
  | n + 1 => (from adj a n).bind adj

theorem from_length (adj : I → List I) (a : I) (d : Nat)
    (deg : ∀ i, (adj i).length = d) (n : Nat) :
    (from adj a n).length = d ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [from, List.length_bind, ih]; simp [deg]

/-- Moore-style bound: distinct vertices within n steps of `a` are at most
the walk count, when every vertex has degree at most d. -/
theorem reachable_card_le [DecidableEq I] (adj : I → List I) (a : I) (d n : Nat)
    (deg : ∀ i, (adj i).length ≤ d) :
    (((List.range (n + 1)).bind (from adj a)).dedup).length ≤
      (List.range (n + 1)).foldr (fun k acc => d ^ k + acc) 0
```

**Engine 9-alt (cheapest, for META-05 information inequalities): tangent-certificate Jensen.** Provable from `mono` + `linear` + `scale` alone, no logarithms needed; certifies any convexity claim whose supporting-line witnesses are supplied as rationals.

```lean
/-- If `φ` lies above its tangent line at the weighted mean `m` for every
weighted point, the weighted Jensen gap is nonnegative. -/
theorem tangentJensen {R I : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R] (s : List I) (w x : I → R) (φ : R → R)
    (m t : R) (hw : ∀ i ∈ s, 0 ≤ w i)
    (mean : total s (fun i => w i * x i) = m * total s w)
    (tangent : ∀ i ∈ s, φ m + t * (x i - m) ≤ φ (x i)) :
    total s w * φ m ≤ total s (fun i => w i * φ (x i)) := by
  calc
    total s w * φ m = total s (fun i => w i * (φ m + t * (x i - m))) := by
      rw [total s (fun i => w i * (φ m + t * (x i - m))), linear, scale, scale, mean]; grind
    _ ≤ total s (fun i => w i * φ (x i)) :=
      mono s fun i hi => OrderedRing.mul_le_mul_of_nonneg_left (tangent i hi) (hw i hi)
```

**Ranking:** engine 9 (convolution) first, because two named wave families (META-07 polynomial side, constantterm/gln) are blocked on it and it composes with the existing `total`/`fubini` transport story; engine 10 (walks) second, blocked family is Door 71/76 distance; `tangentJensen` third, cheap but only pays out once someone supplies tangent witnesses for a concrete information inequality.

## Verdict

Ship it. The kernel is non-vacuous on every engine, the escape-hatch sweep is clean on the exact bytes, the negative controls are real (39 rejected mutations, one rejected Gram pivot, one rejected radii witness), and the report's trust-boundary section discloses the right gaps (custom `CompleteBall`, supplied-factor-only Fejér, sampled-RSS monitor). The two genuine engineering gaps are F1 (`conicDuality` locked to `Rat`) and F4 (`banach` instance-empty); neither blocks shipping, both are one-afternoon fixes. The highest-ROI next engine is coefficient-list convolution.
