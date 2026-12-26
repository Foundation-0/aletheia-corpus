# LPI-282A: How the cleanup compresses Alpöge's original proofs, and how far it can be inverted

## 0. Method and limits

**What I read:**
- The two definition notes: `definition/alpoge.md` and `definition/PEELING_AND_FRONTIERS.md` ("PEEL" below).
- Both dissection notes under `expedition/scratch/portal_lsernau_abc_lean/`: `ENGINE_DISSECTION_AND_SOP27.md` ("DIS") and `ALPOGE_REMARK_AND_CONVERGENCES.md` ("REM").
- From the deobfuscated original release: `main/Guides/AbcInequalityRelative.md` ("REL-G") and `manifest.json`. The guide translates the original modules line by line, citing the `P.Mxxxxx` modules and `w…` identifiers.
- From the original RH tree: `README.md`, `meta.json`, and two of the six mirrored Lean files, `…BesselModels__AtFormAdm.lean` and `…JacobiDiagonalBounds__ModelLoc.lean`.
- From the cleaned tree (`…/scratch_r1/abc-lean`, "ABC"): `README.md`, the first 459 of 568 lines of `ATTRIBUTION.md`, `src/New/Vojta/Abc/AuxiliaryPolynomial.lean`, `src/New/Vojta/Abc/SlopeTwo.lean`, `src/Definitions/Size/Tower.lean`, and the statement of `abc` in `src/Theorems/Abc.lean`.

**What limits the conclusions:**
- **No textual diff.** Shell access was disabled in this session, so I could not run `diff`, count lines, or build anything. Every comparison below is between named symbols, constants and proof shapes in files I opened.
- **The "original" is the public release, not the drafts.** Alpöge's note calls the release "suboptimal externalizable Lean", and REM records that he would not post the "250,000+ pages" of machine output. So the functor 𝒞 measured here is release → cleaned. I do not see discovery → release.
- **RH is not a cleanup.** The cleaned RH proof uses a different route from the original RH tree (see 1a-D). The diff therefore cannot show how the RH proof was discovered.
- **Correctness is not assessed.** I take the files at face value. ABC `README.md` ("Limits") says no person has read the proof in full, and the definitions in `src/Definitions` are hand-built.

---

## 1. The forward cleanup 𝒞: release → `lsernau/abc-lean`

### 1(a) Genuine mathematical compressions

**A. Homogeneous integral pairs become one affine coordinate with charts.**

| | Release (REL-G, project-02, slope two) | Cleaned |
|---|---|---|
| Where the point lives | A pair `a, b ∈ 𝓞_F` with `x(a+b) = a`. `BoundedIntegralRepresentation x θ a b` (`v696127`, `P.M34108 13–17`) bounds `logHouse a`, `logHouse b` and `logHouse (a+b)` by `θ`. | One Witt variable `x`, read through charts `x = c + U^k w` at the punctures 0, 1, ∞ (`Abc.Chart`). |
| Auxiliary object | A Frobenius-twisted Wronskian of the pair, `wittForm B A x y = B(x₀,y₀)·(x₀^p y₁ − y₀^p x₁) + x₀^p y₀^p A(x₀,y₀)` (`P.M80082 14–18`). | A polynomial in `x₀, x₁` that has the poles of `x·(dx)²` (`SlopeTwo.exists_imitatesDifferential`). |
| How poles are controlled | The pair stays integral throughout. | Chart by chart, with Leibniz-rule bounds `isIsobaricWithPole_of_pow_mul` and `isIsobaricWithPole_zpow_mul`. |

Over a function field, `W(a,b) = ab′ − a′b = (a+b)²·d(a/(a+b))`. So, at least as a heuristic, the release's form is the homogenized `dx`, and the cleanup dehomogenizes it. Whether the Witt carry term changes this exactly is open; Test T1 checks it.

**B. The auxiliary witness no longer grows with the precision parameter r.**

In the release's slope-two proof, the auxiliary object depends on `r`:
- It must match every `f ∈ RelationIndex3 r`, which is indexed over `Fin 3 × Bool × Fin(r²) × Fin(r³+1)`.
- It is used through the power `P ^ power2 r`, with `power2 r = 10⁵ r`.
- It has size `representationSize r = (10⁵ r·8(r+1)³ + 1)⁶`. The relevant code is `w041309`, `P.M34108 65–73`, and the step `ev (P^{10⁵u}) = 0` in `P.M33494`.

In the cleaned proof, `SlopeTwo.exists_cubic` gives one fixed cubic. It has double zeros at 0 and 1 and level at most `2p`, and it comes from a count with slack 3: `6p+3` unknowns against `2·3p` conditions. The parameter `r` now appears only in `formBounds` (charts with `|k| ≤ r`) and in the error term `96·h/r`.

The effect on the published constant, with the same `r = 4096(t+1)` in both:

| | Constant term |
|---|---|
| Release (part B₂ in REL-G) | `2^{(4096(t+1))^{864}} · L_F^{2^{60}}` |
| Cleaned (`abc_inequality_slope_two`) | `2^{(4096(t+1))^9} · (1+log d)^{2^{22}}` |

The release's 864 has a traceable origin (`P.M59490`):
- `k = representationSize u ≤ 2^{24y+264}`, with `y = ⌊log₂(t+1)⌋`.
- The step `projective_growth_imported_below` then multiplies the level by 36.
- 864 = 36·24.

The cleaned 9 comes from `threshold_le`: `2^48·(2r)·r²·25 ≤ r⁹` once `r ≥ 2⁹`.

**C. A sharper monomial count for slope one; the shape stays the same.**

| | Release (project-02) | Cleaned |
|---|---|---|
| Parameters | `certificateDepth 3 l = 4^{⌊(l+8)/2⌋} − 1`, `l = 1488(t+2)` | `exists_isAuxiliary_two_pow` with `m = 2^l`, `D = 512(l+3)`, `M = D + 2900`, `l ≈ 6t` |
| How existence is proved | Certificate machinery | A Gibbs-weighted count, `mul_meanDeficit_add_lt` (convexity of `meanDeficit`, `tailBound ≤ 1/2³`) |
| Coefficient on the discriminant term | `B_t = 2^{2^{13}(t+2)}` | `2^{18t+40}` |
| Additive constant | `C_t = 2^{2^{2^{16}(t+2)}}` | `2^{2^{12t+89}}` |

In both versions the Witt depth is exponential in the level, so the tower shape is unchanged. What changed is the slope per unit of `t`: about 1488 in the release against about 6.

**D. RH is transplanted onto the abc engine, not cleaned up.**

The original RH tree is automorphic. Its namespaces include `CompanionTheory.AutomorphicTheory.LocalBesselUniqueness`, `PI.BesselPeriodGGP.fdegH` and `PI.UnitaryGroupMassFormula.CapelliEig`. REM §1.2–1.3 adds the announcement's iterated theta lifts, "each mimicking multiplicity", with chain length about √X.

The cleaned tree proves RH as a corollary of the same engine as abc:
- `exists_castelnuovoSeveri`, then `hasOneSidedPrimeBound`, then `RiemannHypothesis.of_hasOneSidedPrimeBound` (DIS §2).
- The shared root is `AdelicModel.nonempty`, which has exactly two call sites (PEEL Stage 1; AGENTS brief).

PEEL Stage 3 records the swap: archimedean Poisson self-duality and Rallis seesaw duality give way to Strassen duality, Hahn–Banach and CAT(0) pairings. This is compression by unification: two separately discovered proofs are quotiented onto one core.

**What the cleanup did *not* compress** (as far as the ℚ case goes, the essential core was already in the release):
- **The rational abc constant.** The cleaned `Theorems.abc` uses `exp(2^{2^{12n+89}})`. Since `e^y ≤ 2^{2y}`, this is at most `2^{2^{2^{12n+89}+1}} ≤ tower 3 (12n+90)`, which is the constant REM §3 records for release statement #1. This assumes the release's `tower` follows the same convention as `Growth.tower` in `Definitions/Size/Tower.lean`; I did not verify that.
- **`New.Seed`.** Its 33 files (planar tensor networks, Pratt Shellsort, Cantor diagonalization) are still in the cleaned tree.
- **The level-weighted Gibbs count.** PEEL Direction 2 argues that the triple exponential is intrinsic to it.
- **Ultralimit and `k!` discretization scaffolding** (PEEL Stage 1).

### 1(b) Pure formalization housekeeping

- **Renaming obfuscated identifiers.** Examples: `w465302` became `contradiction_of_height_gap`, and `w152924` became `tangent_height_le_of_single_row` (REL-G identifier dictionary). Module IDs `P.Mxxxxx` became readable paths.
- **One environment instead of two projects.** The release proves part A of `Statements.AbcInequalityRelative` in project-13 and parts B₂∧B₁ in project-02. The two projects never share a Lean environment, and ten module names mean different modules in each (REL-G header). The cleaned version is one tree on one Mathlib pin.
- **Adapter wrappers.** `Eq.mpr`/`rfl` adapters (`Statements.AbcInequalityRelativeProvedA/B`) became direct statements in `src/Theorems`.
- **Tower bookkeeping.** The `ImportedBelow` calculus (`.add`, `.mul`, `.pow`, `.mono`, `below_absorb_offset`; `P.M26213`, `P.M26741`) became closed-form `threshold_le` lemmas closed by `nlinarith`/`grw`. This is partly a consequence of B.
- **Checker-compatibility edits.** These are the 12 edits listed in REM §2: the `_gen` lemmas over arbitrary residue types, the impredicative re-encoding of reflexive inductives, and splitting proofs to fit step budgets.
- **Hypothesis-record proof style.** In the release, `smooth_admissible_form_one_side` opens with an `intro` of about 30 binders under `set_option maxHeartbeats 3200000` (`AtFormAdm.lean`). The cleaned version replaces this with structures such as `FormBounds`. The style itself has a discovery role; see §2.
- **Trimmed statements.** README "Limits": "repetitions, weaker constants and side clauses are left out."

---

## 2. The inverse 𝒞⁻¹: rebuilding the space where discovery happened

### Scaffolding that matters during discovery but disappears from the clean proof

1. **Homogeneous integral lifts** (inverse of A). In `(a, b) ∈ 𝓞_F²` with bounded house, every intermediate quantity is an algebraic integer. Liouville's principle ("a nonzero integer has norm ≥ 1") then applies globally, with no case split. In charts, the same integrality survives only as per-chart pole orders (`IsAuxiliary`, `poleOrder D D M`). You can only write those down once you already know which orders the argument needs.
2. **Witnesses that grow with the precision parameter** (inverse of B). When the needed feature set is unknown, letting the witness scale with `r` (index sets of size `poly(r)`, the power `P^{10⁵r}`) makes existence follow from a dimension count. The count has slack that grows with `r`, so it survives sloppy constants. The cleaned cubic exists with slack exactly 3.
3. **Surrogates for differentiation.** The remark's timeline (REM §1.3) shows a sequence of devices for multiplicity:
   - Stepanov determinant (10/6);
   - `D_p ≡ 0` on a CM curve (10/9);
   - iterated theta lifts winning multiplicity m (11/15);
   - in abc, Witt second coordinates, whose cross-term `(xy)₁ = x₀^p y₁ + y₀^p x₁` gives a twisted Leibniz rule (DIS §(c)).

   Only one surrogate survives in each branch of the clean proof. One discovery-time object survives intact: the Bost slope inequality, listed as remark item 13 on 10/6. It appears in the cleaned core as `presentation_deg_add_deg_le` (PEEL Stage 2).
4. **Detours through complexity theory.** In `New.Seed`, existence of a non-tree tensor functional is proved by diagonalizing against planar-circuit vertex reduction. This detour has *not* been quotiented out, so it is either essential or simply not yet compressed.
5. **Proofs as contracts.** The release structures steps as theorems that take named hypotheses, each discharged upstream. Examples are `SmallTangentRelationExists` and `ExtensionReductionStatement` (REL-G, "Upstream results used here"). Each interface becomes an independent, checkable subgoal.

### Why searching the unfolded space is easier

- **Slack makes each step verifiable on its own.** Counting arguments whose slack grows linearly in a parameter tolerate crude constants. Each step can then be closed by local tactics (`omega`, `nlinarith`, `decide`) without optimizing the whole argument. That is exactly what the release's constants look like: `10⁵r`, `1488(t+2)`, `2⁶⁰`, and REM R5's `rankLePow` towers, which crash external checkers. The compressed proof has O(1) slack at each step, so every step is fragile.
- **Fiber volume.** Let `C: X → Y` be the quotient map and `S ⊂ Y` the set of valid cores. Searching in X hits S with probability `μ(C⁻¹S)/μ(X)`, instead of `μ(S)/μ(Y)` when searching in Y. Unfolding helps exactly when fibers over S grow faster than the whole space. Parametrized witnesses and homogeneous lifts are cases where they plausibly do. This is a testable criterion; see T1 and T3.
- **Integrality is visible.** Positivity and integrality cores ("height ≥ 0", "norm of a nonzero integer ≥ 1", the product formula) are stated globally in unfolded coordinates and only locally after compression.
- **Divided search.** Contract-style decomposition lets a human and AI agents attack the interfaces separately and in parallel. Inlining, which the cleanup does, destroys that.
- **Imported existence machinery.** Detours bring in ready-made tools (diagonalization, multiplicity from automorphic lifts) where no native construction is known. Stage 4 of PEEL calls this "Obstruction D".

---

## 3. Five reusable proof-discovery operators

**Op1. Homogenize to integralize** (inverse of dehomogenizing into charts)
- **Form.** Given `x ∈ ℙ¹(F)`, choose `(a, b) ∈ 𝓞_F²` with `x = a/(a+b)` and `log house ≤ h(x) + c_F`. Restate a chart-wise pole condition on `Φ(x, dx)` as the integrality and nonvanishing of a bihomogeneous form `Ψ(a, b, δa, δb)` with `Ψ = (a+b)^{2D}·Φ`. Then apply `|N(Ψ)| ≥ 1`.
- **Obstruction relieved.** Pole bookkeeping at three punctures (0, 1, ∞, related by `S₃`) is replaced by one global integrality check.
- **Test T1.** Over `𝔽_p`, `p ≤ 31`, Witt length 2:
  1. Compute the dimension of the space of bihomogeneous `Ψ` of bidegree ≤ 3 meeting the release-style conditions.
  2. Compute the same for the affine-chart problem of `exists_cubic`, whose slack is 3.
  3. *Helpful* if the homogeneous slack grows with `p`. *Decorative* if it is O(1).
  4. Also check exactly, mod `p²`, the discrepancy between `x₁·c₀^{2p}` and `a₀^p b₁ − b₀^p a₁`, where `c = a + b`.

**Op2. Derivation surrogate with twisted Leibniz rule**
- **Form.** Find a ring map `R → W₂(R/p)` whose coordinate `δ` satisfies `δ(xy) = x^p δy + y^p δx`, plus a carry term of bounded level. Run the Mason/Stepanov auxiliary-polynomial argument with `δ` in place of `d/dx`. The cost is the excess `j/D` over the true-derivative case.
- **Obstruction relieved.** ℤ has no derivation, so there is no natural notion of multiplicity.
- **Test T2.** The PEEL item "true rank for m = 1 and m = 2" (scripts in math0#301) already gives one result: `m = 2` never beats `m = 1` for `p = 5, D ≤ 6` or `p = 7, D ≤ 4`, and at `m = 1`, `j/D → √6 − 2`. Extend the computation to `p ≤ 17`, `m = 3`.
  - If extra Witt coordinates never lower `M_min` at small parameters, the depth is decorative at that scale, and only the asymptotic `1+ε` claim justifies it.
  - If they do lower it, the surrogate's extra orders are doing real work.

**Op3. Amplify, then normalize**
- **Form.** Replace "`P` is admissible" by "`P^N ∈ span(admissible expansions)`" (release: `P ^ power2 r`). Replace an inequality `f(x) ≤ g(x) + O(1)` by `f(kx)/k` and pass to an ultralimit (PEEL Stage 1: `k!` rescaling, `hyperfilter ℕ`).
- **Obstruction relieved.** Additive errors and borderline counts are turned into exact statements that hold with slack.
- **Test T3.** In the T2 linear systems (`p ≤ 11`, `D ≤ 8`), allow `P^N` with `N ∈ {2, 3}` to satisfy the conditions.
  - *Kill:* the minimal `j/D` never drops below the direct case. Then the release's power was proof engineering, which matches its removal in `exists_cubic`.
  - *Sanity check:* the tensor-power trick must recover constant 1 in Cauchy–Schwarz from a lossy constant `C`.

**Op4. Decouple the witness from the precision parameter**
- **Form.** Given a family `S_ε: h ≤ (σ + ε)·R + T(ε)` proved through a witness `W_r` with `r ~ 1/ε`, look for a fixed witness `W*` that attains slope `σ` *exactly*. Then `ε` enters only through an `O(1/r)` error, and `log log T(ε)` has a smaller polynomial degree in `1/ε`. In the artifacts the degree drops from 864 to 9.
- **When it applies.** Only when the target slope is reached by a fixed witness at `ε = 0`. Slope two qualifies: `(D, j) = (2, 1)`. Slope one does not: `m = 2^l` must grow.
- **Test T4.** Chebyshev bounds on `π(x)`:
  - A target constant `≤ log 2` is reached by the fixed witness `binom(2n, n)`, so decoupling should succeed there.
  - For constants approaching 1, the factorial-ratio witness must grow (Diamond–Erdős), so decoupling should fail.
  - A proposed decoupled proof in the second regime falsifies the criterion.

**Op5. Diagonal existence oracle** (still present in the cleaned proof)
- **Form.** To get an object with property Π: show that "Π fails for every candidate" implies a uniform compression scheme for a circuit or model class, then refute that scheme by diagonalization. In the code: `hasNonTreeFunctional` via `exists_not_reducesVertices` (`src/New/Seed/Main.lean:85–89`, quoted in DIS).
- **Obstruction relieved.** No explicit functional over `𝓞_K` is known whose four-point wire metric fails to be a tree metric.
- **Test T5** (PEEL Direction 1 kill gate). A first step is a calculation of mine, not something in the files. For quantum functionals `F^θ` over ℂ, the value on an `m×m` EPR tensor between legs `p` and `q` is `m^{θ_p+θ_q}`. So `d(p,q) = θ_p + θ_q`, a star-tree metric, and all three pair sums are equal. The standard explicit points therefore fail, which is consistent with the detour being needed. The remaining work is to check support functionals and spectral points over ℤ on small tensors with 4 legs. One explicit violator would make all 33 Seed files decorative.

---

## 4. Boundaries and the null hypothesis: which differences should *not* be inverted

1. **Constants.** Values such as `10⁵r`, `1488(t+2)`, `2⁶⁰`, `864`, `2³⁵`, `2900` and `512` are slack and rounding. PEEL Direction 2 shows that tuning numerals moves only the innermost exponent and never removes a tower level, and that `75` is a floor for the Gibbs-count certificates. Invert the *principle* (buy slack in order to verify locally), not the numbers.
2. **Two-project duplication and colliding module names** are organizational artifacts of the release.
3. **Obfuscated names** are an artifact of releasing anonymously.
4. **Checker edits and `ImportedBelow` bookkeeping** are formalization overhead.
5. **The rational constant is the same before and after**, assuming the tower convention noted in 1(a). This is strong evidence against "cleanup removes the discovery scaffolding" for the ℚ case: the quantitative core was already in the release.
6. **The RH theta-lift route may be a worse path, not scaffolding.** Alpöge himself mentions "the overcomplication of the GRH Lean" (`alpoge.md`), and REM A4 records "I may have baked lots of strange suboptimal choices into the argument". The automorphic tree is an alternative proof; the diff alone cannot show it was required. The announcement's historical claim that Riemann was the last step before "the right definition" cannot be checked from code.
7. **The cleaned proof still carries slack.** `FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add` charges `96·D·h/r`, but its proof uses only `(48(D+j)+2)·h/r` (PEEL Direction 2, item 3). So the target of 𝒞 is not minimal, and "maximally compressed" is too strong a word for it.
8. **Survivorship.** The analysis sees release → cleaned. True discovery traces (the 250k+ pages) were not available, so every 𝒞⁻¹ statement above is a hypothesis to be falsified by T1–T5, not an observation.
9. **An unresolved inventory discrepancy.** REM R4 counts 289 `sorry` and 7 `admit` tokens in the abc-lean inventory, while the README says sorries occur only in `Challenge.lean`. I did not attribute these per file.
