import Ising.Shared.HighField.Operator.Weighted

/-!
# The AOO operator construction (isotropic case): definitions

All definitions of the "AOO" construction of the high-field scalar of the isotropic 3D Ising
model as the scalar of a fixed point of an explicit operator on a Banach space of
translation-invariant layer interactions (`AOO-v2`, specialised to `K₁ = K₂ = K₃ = K`).

Conventions: the layers are the `(111)`-planes, a layer is `AooL2 = ℤ × ℤ`, the three
predecessor offsets are `d₁ = 0`, `d₂ = e₁`, `d₃ = e₂` (`aooDir`); `w = e^{-2K}`,
`v = w² = e^{-4K}`, and the field activity is `z = e^{-2h}`.

* `AooAlg`, `AooMix`: the incoming algebra `𝒜` (series in occupancy monomials `n_B`, product
  `n_A n_B = n_{A ∪ B}`, norm `Σ_B (1 + 2|B|) |f_B|`) and the mixed outgoing/incoming algebra;
  both are instances of the weighted `ℓ¹` union algebra `AooWl1`;
* `AooX`: the interaction space, translation-invariant coefficient families indexed by ROOTED
  finite sets `A ∋ 0` with the norm `Σ_{A ∋ 0} |u_A|` (this is `Σ_{[A]} |A| |u_A|` of the
  source, without orbit representatives);
* `aooDop`: the orbit-sum operator `𝒟`; `aooAlpha`: the activities `α_i`; `aooHRow`, `aooRow`:
  the conditional increment `H_i` and the row `F_i = Y / (1 + Y)`, `Y = α_i e^{H_i}`;
* `aooMoments`: the moment family `Γ_A`, defined as the limit of the iterates of the moment
  recursion started from zero (`aooMomentIter`, `aooMomentLim`, stated for an abstract
  recursion);
* `aooOmega`, `aooNu`, `aooSource`, `aooR`, `aooC`: the one-forms `ω`, `ν`, the source term, the
  operator `R` and the scalar `c` (radial primitives);
* `aooUStar`: the fixed point, defined as the limit of the iterates of `R` started from `0`;
* the finite layer torus `AooTL L = (ℤ/L)²`: `aooAlphaL`, `aooZL`, `aooNormL`, `aooPotOf`,
  `aooLogZL`, `aooRL`, `aooCL`, `aooUStarL`, and the transfer matrix `aooTransfer`.
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- The layer lattice `ℤ²`. -/
abbrev AooL2 : Type := ℤ × ℤ

/-- The three predecessor offsets `d₁ = 0`, `d₂ = e₁`, `d₃ = e₂`. -/
def aooDir : Fin 3 → AooL2 := ![(0, 0), (1, 0), (0, 1)]

/-- The translate `A + x` of a finite subset of the layer. -/
def aooShiftSet (x : AooL2) (A : Finset AooL2) : Finset AooL2 := A.image (· + x)

/-! ### [S1] Union algebras -/

/-- The incoming algebra `𝒜`: families `f : Finset ℤ² → ℂ` with
`‖f‖ = Σ_B (1 + 2|B|) |f_B| < ∞`, product `n_A n_B = n_{A ∪ B}`. The coefficient of `f` at `B`
is `f.1 B`. -/
abbrev AooAlg : Type := AooWl1 (Finset AooL2)

/-- The occupancy monomial `n_B`. -/
def aooMono (B : Finset AooL2) : AooAlg := aooWl1Single B

/-- The constant term of an incoming series: its value at the empty incoming configuration. -/
def aooAtZero (f : AooAlg) : ℂ := f.1 ∅

/-- The cardinality moment `d(f) = Σ_B |B| |f_B|`. -/
def aooDmom (f : AooAlg) : ℝ := ∑' B, (B.card : ℝ) * ‖f.1 B‖

/-- The mixed (outgoing ⊗ incoming) algebra: families `F : Finset ℤ² × Finset ℤ² → ℂ`, indexed
by an outgoing set `C` and an incoming set `B`, with `‖F‖ = Σ_{C,B} (1 + 2|B|) |F_{C,B}|`. -/
abbrev AooMix : Type := AooWl1 (Finset AooL2 × Finset AooL2)

/-- Incoming series as outgoing-constant mixed series (a ring homomorphism). -/
def aooMixOfAlg : AooAlg →+* AooMix := aooWl1Inr

/-- The outgoing coefficient `F_C ∈ 𝒜` of a mixed series. -/
def aooSlice (F : AooMix) (C : Finset AooL2) : AooAlg := aooWl1Slice F C

/-! ### [S1] Interaction space -/

/-- Rooted finite sets: finite subsets of the layer containing the origin. -/
abbrev AooRooted : Type := {A : Finset AooL2 // (0 : AooL2) ∈ A}

/-- The translation-invariant families in `ℓ¹` over the rooted sets: `u B = u A` whenever the
rooted set `B` is a translate of the rooted set `A`. -/
def aooXsub : Submodule ℂ (lp (fun _ : AooRooted ↦ ℂ) 1) where
  carrier := {u | ∀ (A B : AooRooted) (x : AooL2), B.1 = aooShiftSet x A.1 → u B = u A}
  add_mem' := by
    intro u v hu hv A B x h
    rw [lp.coeFn_add, Pi.add_apply, Pi.add_apply, hu A B x h, hv A B x h]
  zero_mem' := by
    intro A B x _
    rfl
  smul_mem' := by
    intro r u hu A B x h
    rw [lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, hu A B x h]

/-- The interaction space `X`: translation-invariant coefficient families `u` indexed by rooted
sets, with the norm `‖u‖ = Σ_{A ∋ 0} |u_A|`. -/
abbrev AooX : Type := ↥aooXsub

/-- The translate by `-x` of a finite set containing `x` contains the origin. -/
theorem aooShiftSet_neg_mem {A : Finset AooL2} {x : AooL2} (hx : x ∈ A) :
    (0 : AooL2) ∈ aooShiftSet (-x) A :=
  Finset.mem_image.2 ⟨x, hx, add_neg_cancel x⟩

/-- The coefficient `u_A` of an arbitrary finite set `A`: translate `A` to a rooted set (the
value is `0` for `A = ∅`). -/
def aooCoef (u : AooX) (A : Finset AooL2) : ℂ :=
  if h : A.Nonempty then (u : lp (fun _ : AooRooted ↦ ℂ) 1)
      ⟨aooShiftSet (-h.choose) A, aooShiftSet_neg_mem h.choose_spec⟩ else 0

open scoped Classical in
/-- The orbit-sum operator `𝒟`: `(𝒟 g)(A) = Σ_x g(A + x)` for rooted `A` (the constant term of
`g` is not seen). It is defined as the element of `X` with these coefficients, which exists for
every `g` (`aooDop_apply`). -/
def aooDop (g : AooAlg) : AooX :=
  if h : ∃ u : AooX, ∀ A : AooRooted,
      (u : lp (fun _ : AooRooted ↦ ℂ) 1) A = ∑' x : AooL2, g.1 (aooShiftSet x A.1)
  then h.choose else 0

/-! ### [S2] Activities and conditional rows -/

/-- The activity `α_i(n) = z ∏_j [v + (1 - v) n_{i + d_j}]`, `v = w²`, an incoming series. -/
def aooAlpha (w : ℝ) (z : ℂ) (i : AooL2) : AooAlg :=
  z • ∏ j : Fin 3, (((w ^ 2 : ℝ) : ℂ) • (1 : AooAlg) +
    ((1 - w ^ 2 : ℝ) : ℂ) • aooMono {i + aooDir j})

/-- Coefficients of the conditional increment `H_i(u; ξ) = Σ_{A ∋ i} u_A ξ_{A \ {i}}`: the
coefficient at the outgoing set `C ∌ i` and the empty incoming set is `u_{C ∪ {i}}`. -/
def aooHRowFun (u : AooX) (i : AooL2) : AooFun (Finset AooL2 × Finset AooL2) :=
  fun p ↦ if p.2 = ∅ ∧ i ∉ p.1 then aooCoef u (insert i p.1) else 0

open scoped Classical in
/-- The conditional increment `H_i(u; ξ) = Σ_{A ∋ i} u_A ξ_{A \ {i}}` as a mixed series
(outgoing, with scalar coefficients); see `aooHRow_apply`. -/
def aooHRow (u : AooX) (i : AooL2) : AooMix :=
  if h : Summable fun p ↦ AooIndex.wt p * ‖aooHRowFun u i p‖ then ⟨aooHRowFun u i, h⟩ else 0

/-- The mixed series `Y_i = α_i e^{H_i}`. -/
def aooRowY (w : ℝ) (z : ℂ) (u : AooX) (i : AooL2) : AooMix :=
  aooMixOfAlg (aooAlpha w z i) * NormedSpace.exp (aooHRow u i)

/-- The row `F_i = Y / (1 + Y)`, `Y = α_i e^{H_i}`. -/
def aooRow (w : ℝ) (z : ℂ) (u : AooX) (i : AooL2) : AooMix :=
  aooRowY w z u i * Ring.inverse (1 + aooRowY w z u i)

/-! ### [S3] All-source moments -/

/-- The iterates of an abstract moment recursion
`Γ_a = Σ_c S a c * Γ'_{nxt a c}`, where `Γ'_{none} = 1`, started from `Γ = 0`:
`aooMomentIter S nxt m a` is the component `a` after `m` updates. -/
def aooMomentIter {ν γ 𝔸 : Type*} [NormedRing 𝔸] (S : ν → γ → 𝔸) (nxt : ν → γ → Option ν) :
    ℕ → ν → 𝔸
  | 0 => fun _ ↦ 0
  | m + 1 => fun a ↦ ∑' c : γ, S a c * (nxt a c).elim 1 (aooMomentIter S nxt m)

/-- The limit of the iterates of an abstract moment recursion (its bounded solution when the
rows `S a` have `ℓ¹` norm at most `ρ < 1`). -/
def aooMomentLim {ν γ 𝔸 : Type*} [NormedRing 𝔸] (S : ν → γ → 𝔸) (nxt : ν → γ → Option ν)
    (a : ν) : 𝔸 :=
  limUnder atTop fun m : ℕ ↦ aooMomentIter S nxt m a

/-- Nonempty finite subsets of the layer (the outgoing sources of the moments). -/
abbrev AooNE : Type := {A : Finset AooL2 // A.Nonempty}

/-- The translation-covariant pivot of a nonempty finite set: its lexicographic minimum. -/
def aooPivot (A : AooNE) : AooL2 := ofLex ((A.1.image toLex).min' (A.2.image _))

/-- The rows of the moment recursion: the outgoing coefficients `F_{i(A), C}` of the row at the
pivot of `A`. -/
def aooMomentRow (w : ℝ) (z : ℂ) (u : AooX) (A : AooNE) (C : Finset AooL2) : AooAlg :=
  aooSlice (aooRow w z u (aooPivot A)) C

/-- The successor source `(A \ {i(A)}) ∪ C` of the moment recursion (`none` if it is empty). -/
def aooMomentNext (A : AooNE) (C : Finset AooL2) : Option AooNE :=
  if h : ((A.1.erase (aooPivot A)) ∪ C).Nonempty then some ⟨_, h⟩ else none

/-- The moment family `Γ_A(u; n)`: the limit of the iterates, started from zero, of the
recursion `Γ_A = Σ_C F_{i(A), C} Γ_{(A \ {i(A)}) ∪ C}`, `Γ_∅ = 1`. -/
def aooMoments (w : ℝ) (z : ℂ) (u : AooX) : AooNE → AooAlg :=
  aooMomentLim (aooMomentRow w z u) aooMomentNext

/-! ### [S4] The operator `R` and the scalar `c` -/

/-- A rooted set as a nonempty set. -/
def aooRootedNE (A : AooRooted) : AooNE := ⟨A.1, ⟨0, A.2⟩⟩

/-- The one-form `ω_u(v) = Σ_{A ∋ 0} v_A / |A| · 𝒟[Γ_A(u)]` (the source's sum over orbits). -/
def aooOmega (w : ℝ) (z : ℂ) (u v : AooX) : AooX :=
  ∑' A : AooRooted, ((v : lp (fun _ : AooRooted ↦ ℂ) 1) A / (A.1.card : ℂ)) •
    aooDop (aooMoments w z u (aooRootedNE A))

/-- The one-form `ν_u(v) = Σ_{A ∋ 0} v_A / |A| · Γ_A(u; 0)`. -/
def aooNu (w : ℝ) (z : ℂ) (u v : AooX) : ℂ :=
  ∑' A : AooRooted, ((v : lp (fun _ : AooRooted ↦ ℂ) 1) A / (A.1.card : ℂ)) *
    aooAtZero (aooMoments w z u (aooRootedNE A))

/-- The source term `𝒟[log(1 + α₀)]`, with the power series of `log(1 + ·)` in `𝒜`
(`‖α₀‖ ≤ 7|z| < 1`). -/
def aooSource (w : ℝ) (z : ℂ) : AooX :=
  aooDop (∑' r : ℕ, ((-1 : ℂ) ^ r / (r + 1)) • aooAlpha w z 0 ^ (r + 1))

/-- The operator `R(u) = 𝒟[log(1 + α₀)] + ∫₀¹ ω_{tu}(u) dt` (value `0` off the ball
`‖u‖ < 1/3`). -/
def aooR (w : ℝ) (z : ℂ) (u : AooX) : AooX :=
  if ‖u‖ < 1 / 3 then aooSource w z + ∫ t in (0 : ℝ)..1, aooOmega w z ((t : ℂ) • u) u else 0

/-- The scalar `c(u) = log(1 + q) + ∫₀¹ ν_{tu}(u) dt`, `q = z w⁶` (value `0` off the ball
`‖u‖ < 1/3`). -/
def aooC (w : ℝ) (z : ℂ) (u : AooX) : ℂ :=
  if ‖u‖ < 1 / 3 then Complex.log (1 + z * ((w ^ 6 : ℝ) : ℂ)) +
    ∫ t in (0 : ℝ)..1, aooNu w z ((t : ℂ) • u) u else 0

/-! ### [S5] Fixed point -/

/-- The fixed point `u_*(w, z)` of `R`: the limit of the iterates `R^n(0)`. -/
def aooUStar (w : ℝ) (z : ℂ) : AooX := limUnder atTop fun n : ℕ ↦ (aooR w z)^[n] 0

/-! ### [S6] Finite layer torus `(ℤ/L)²` -/

/-- The layer torus `(ℤ/L)²`. -/
abbrev AooTL (L : ℕ) : Type := ZMod L × ZMod L

/-- The finite activity `α_i(n)` at an incoming configuration `n` (the set of occupied
sites). -/
def aooAlphaL (L : ℕ) (w : ℝ) (z : ℂ) (i : AooTL L) (n : Finset (AooTL L)) : ℂ :=
  z * ∏ j : Fin 3,
    if i + (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L)) ∈ n then 1 else ((w ^ 2 : ℝ) : ℂ)

/-- The layer partition function `Z_L(U; n) = Σ_ξ e^{U(ξ)} ∏_{i ∈ ξ} α_i(n)`. -/
def aooZL (L : ℕ) [NeZero L] (w : ℝ) (z : ℂ) (U : Finset (AooTL L) → ℂ)
    (n : Finset (AooTL L)) : ℂ :=
  ∑ ξ : Finset (AooTL L), Complex.exp (U ξ) * ∏ i ∈ ξ, aooAlphaL L w z i n

/-- The source's norm `‖·‖_L = N⁻¹ Σ_A |A| |U_A|`, `N = L²`, of a translation-invariant
normalised potential given by its Möbius coefficients `Uh`. -/
def aooNormL (L : ℕ) [NeZero L] (Uh : Finset (AooTL L) → ℂ) : ℝ :=
  (∑ A : Finset (AooTL L), (A.card : ℝ) * ‖Uh A‖) / (L ^ 2 : ℝ)

/-- The potential `U(ξ) = Σ_{A ⊆ ξ} Uh A` with Möbius coefficients `Uh`. -/
def aooPotOf (L : ℕ) [NeZero L] (Uh : Finset (AooTL L) → ℂ) (ξ : Finset (AooTL L)) : ℂ :=
  ∑ A ∈ ξ.powerset, Uh A

/-- The logarithm of `Z_L(U; n)` on the branch continued radially in the potential from
`U = 0`: `Σ_i log(1 + α_i(n)) + ∫₀¹ (d/dt) Z_L(tU; n) / Z_L(tU; n) dt` (at `U = 0`,
`Z_L(0; n) = ∏_i (1 + α_i(n))`, with the principal logarithms of `1 + α_i(n)`,
`|α_i(n)| ≤ |z| < 1`). It is a logarithm of `Z_L(U; n)` as soon as `Z_L(tU; n)` does not vanish
for `t ∈ [0, 1]`. This is the finite analogue of the radial primitives defining `aooR` and
`aooC`. -/
def aooLogZL (L : ℕ) [NeZero L] (w : ℝ) (z : ℂ) (U : Finset (AooTL L) → ℂ)
    (n : Finset (AooTL L)) : ℂ :=
  ∑ i : AooTL L, Complex.log (1 + aooAlphaL L w z i n) +
    ∫ t in (0 : ℝ)..1,
      (∑ ξ : Finset (AooTL L), U ξ * (Complex.exp ((t : ℂ) * U ξ) *
        ∏ i ∈ ξ, aooAlphaL L w z i n)) / aooZL L w z (fun ξ ↦ (t : ℂ) * U ξ) n

/-- The finite map `R_L` on Möbius-coefficient vectors: `R_L(Uh)` is the Möbius coefficient
vector of the potential `n ↦ log Z_L(U; n) - log Z_L(U; ∅)`, `U = aooPotOf L Uh`, with the
radial branch `aooLogZL` of the logarithm. -/
def aooRL (L : ℕ) [NeZero L] (w : ℝ) (z : ℂ) (Uh : Finset (AooTL L) → ℂ) :
    Finset (AooTL L) → ℂ :=
  fun A ↦ ∑ B ∈ A.powerset, (-1 : ℂ) ^ (A.card - B.card) *
    (aooLogZL L w z (aooPotOf L Uh) B - aooLogZL L w z (aooPotOf L Uh) ∅)

/-- The finite scalar `c_L(Uh) = N⁻¹ log Z_L(U; ∅)`, `N = L²`, `U = aooPotOf L Uh`. -/
def aooCL (L : ℕ) [NeZero L] (w : ℝ) (z : ℂ) (Uh : Finset (AooTL L) → ℂ) : ℂ :=
  aooLogZL L w z (aooPotOf L Uh) ∅ / (L ^ 2 : ℂ)

/-- The finite fixed point `U_{*,L}`: the limit of the iterates `R_L^k(0)`. -/
def aooUStarL (L : ℕ) [NeZero L] (w : ℝ) (z : ℂ) : Finset (AooTL L) → ℂ :=
  limUnder atTop fun k : ℕ ↦ (aooRL L w z)^[k] 0

/-! ### [S7] Transfer matrix -/

/-- The spin `σ_i = 1 - 2 n_i` of an occupancy configuration `n` (the set of down spins). -/
def aooSpinOf {α : Type*} [DecidableEq α] (n : Finset α) (i : α) : ℝ := if i ∈ n then -1 else 1

/-- The layer transfer matrix
`T(σ, τ) = exp{Σ_i τ_i (K σ_i + K σ_{i+e₁} + K σ_{i+e₂}) + h Σ_i τ_i}` (isotropic), indexed by
the occupancy configurations of the incoming (`σ`) and outgoing (`τ`) layers. -/
def aooTransfer (L : ℕ) [NeZero L] (K h : ℝ) :
    Matrix (Finset (AooTL L)) (Finset (AooTL L)) ℝ :=
  fun n m ↦ Real.exp (∑ i : AooTL L, aooSpinOf m i *
    (∑ j : Fin 3, K * aooSpinOf n (i + (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L))) + h))

end

end Ising3D
