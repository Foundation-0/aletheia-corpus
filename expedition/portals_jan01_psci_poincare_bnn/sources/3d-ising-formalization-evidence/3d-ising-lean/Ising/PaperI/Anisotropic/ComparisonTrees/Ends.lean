import Ising.PaperI.Anisotropic.Transfer.Ends

/-!
# The Schur-complement comparison in the variable `λ` (audit entry ENp2, two-term form)

`manuscript/ising_obstructions_combined.tex`, l.687-704 (proof of Lemma `aniso:ends`), on the
isolated tree: `X` is a set of `2r` sites, `F` an all-odd spanning tree of `X` and `(𝒜, 𝒜⁻¹, W')`
a resonant normal form of `(X, F)`. The notation is that of `CombQAEnds.lean`: `λ = 1 + s` with
`s` the variable of `BondSeries⟦s⟧`, `L = λ I - T` (`T` in the variables `c`), `L' = 𝒜 L 𝒜⁻¹`,
`P` the two end states `∅, X`, `B`, `B'` the Schur complements of `L`, `L'`, and
`M₁ = 𝒜_PP - 𝒜_PQ L_QQ⁻¹ L_QP`, `M₂ = 𝒜_PP - L'_PQ (L'_QQ)⁻¹ 𝒜_QP`, so that `B' M₁ = M₂ B`.

The manuscript (l.698-701): in degree `m = 2r - 1`, the difference between `B'_{X,∅}` and
`B_{X,∅}` consists of regular multiples of `λ - 1` and `λ - q^r`, both of which vanish at
`(1, ζ)`. In the variable `s` one has `λ - 1 = s` and `λ - q^r = s + (1 - q^r)`.

* `combQ2A_ends_schur_diff_explicit`: for `|μ| = m`, as power series in `s`,
  `[c^μ] (B'_{X,∅} - B_{X,∅}) = [c^μ] (M₂)_{X,∅} · (λ - 1) - [c^μ] (M₁)_{X,∅} · (λ - q^r)`.
* `combQ2A_ends_regS_M2`: the entries of `M₂` are regular at `(λ, q) = (1, ζ)` (the analogue
  of `combQA_end_regS_M1`).
* `combQ2A_ends_schur_diff_lambda`: hence the difference is `ρ₁ (λ - 1) + ρ₂ (λ - q^r)` with
  `ρ₁`, `ρ₂` power series in `s` all of whose coefficients are regular at `ζ`.
* `combQ2A_ends_vanish`: `λ - 1` and `λ - q^r` vanish at `(1, ζ)`.
* `combQ2A_ends_exists`: for the normal form produced by `combQA_resonant_normal_form_T` (whose
  conjugating matrix is local, `combAN_Loc`), the degree properties of `M₁`, `M₂`, the two-term
  comparison and the transition formula hold, with no hypothesis on the conjugating matrix.

Method. Every `s`-coefficient of `B'_{X,∅}`, `(M₁)_{X,∅}`, `(M₂)_{X,∅}`, `B_{X,∅}` vanishes below
bond-degree `m` (`combQA_end_gr_offdiag`); hence the series in `s` of the `c^μ`-coefficients of
a product is the corresponding series of the off-diagonal factor times the other factor at zero
activity (`combQ2A_ends_mk_mul_left`). At zero activity `M₁`, `M₂` are `I`, and `B`, `B'` are
`diag(λ - q^{k(S)})` (`combQ2A_ends_map_schur`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The series in `s` of the `c^μ`-coefficients -/

/-- The series in `s` of the `c^μ`-coefficients is additive. -/
theorem combQ2A_ends_mk_add (μ : Bond →₀ ℕ) (f g : PowerSeries BondSeries) :
    PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n (f + g))) =
      PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n f)) +
        PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n g)) := by
  ext n
  rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_add,
    map_add]

/-- If every `s`-coefficient of `f` has no term of bond-degree below `|μ|`, then the series in
`s` of the `c^μ`-coefficients of `f g` is that of `f` times `g` at zero activity. -/
theorem combQ2A_ends_mk_mul_left {f g : PowerSeries BondSeries} {μ : Bond →₀ ℕ}
    (hf : ∀ (n : ℕ) (ν : Bond →₀ ℕ), ν.degree < μ.degree →
      MvPowerSeries.coeff ν (PowerSeries.coeff n f) = 0) :
    PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n (f * g))) =
      PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n f)) *
        PowerSeries.map MvPowerSeries.constantCoeff g := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [combQA_end_coeff_mul_of_lt_left (hf p.1), PowerSeries.coeff_mk, PowerSeries.coeff_map]

/-- If every `s`-coefficient of `g` has no term of bond-degree below `|μ|`, then the series in
`s` of the `c^μ`-coefficients of `f g` is `f` at zero activity times that of `g`. -/
theorem combQ2A_ends_mk_mul_right {f g : PowerSeries BondSeries} {μ : Bond →₀ ℕ}
    (hg : ∀ (n : ℕ) (ν : Bond →₀ ℕ), ν.degree < μ.degree →
      MvPowerSeries.coeff ν (PowerSeries.coeff n g) = 0) :
    PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n (f * g))) =
      PowerSeries.map MvPowerSeries.constantCoeff f *
        PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n g)) := by
  rw [mul_comm f, combQ2A_ends_mk_mul_left hg, mul_comm]

/-! ### The Schur complements and `M₁`, `M₂` at zero activity -/

/-- The entries of `L = λ I - T` at zero activity, for `T` equal to `D` at zero activity: the
diagonal matrix `diag(λ - q^{k(S)})`, as power series in `s = λ - 1`. -/
theorem combQ2A_ends_map_resolventL {Ω : Finset Site} {T : combA_Mat Ω}
    (hT0 : combQA_end_ConstD T) (S' S : combA_State Ω) :
    PowerSeries.map MvPowerSeries.constantCoeff (combQA_resolventL T S' S) =
      if S' = S then 1 + PowerSeries.X -
        PowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2))
      else 0 := by
  simp only [combQA_resolventL, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, smul_eq_mul, map_sub, map_mul, map_add, map_one, PowerSeries.map_X,
    PowerSeries.map_C]
  rw [hT0]
  split_ifs
  · simp
  · simp

/-- At zero activity the Schur complement of `L = λ I - T` on the end states, for `T` equal to
`D` at zero activity, is the diagonal matrix `diag(λ - q^{k(S)})`, as power series in
`s = λ - 1`. -/
theorem combQ2A_ends_map_schur {Ω : Finset Site} {T : combA_Mat Ω} (hT0 : combQA_end_ConstD T)
    (Xs : combA_State Ω) (i j : {S // combQA_endsP Ω Xs S}) :
    PowerSeries.map MvPowerSeries.constantCoeff
        (combQA_schur (combQA_endsP Ω Xs) (combQA_resolventL T) i j) =
      if i = j then 1 + PowerSeries.X - PowerSeries.C
        ((RatFunc.X : RatFunc ℚ) ^ (((i : combA_State Ω) : Finset Site).card / 2))
      else 0 := by
  set φ : PowerSeries BondSeries →+* PowerSeries (RatFunc ℚ) :=
    PowerSeries.map (MvPowerSeries.constantCoeff (σ := Bond) (R := RatFunc ℚ)) with hφ
  have h1 := combQA_end_map_schur φ (combQA_endsP Ω Xs) _ (combQA_end_isUnit_det hT0 Xs)
  have hPQ : ((combQA_resolventL T).map φ).toBlock (combQA_endsP Ω Xs)
      (fun S ↦ ¬ combQA_endsP Ω Xs S) = 0 := by
    ext S' S : 1
    have hne : (S' : combA_State Ω) ≠ S := fun h ↦ S.2 (h ▸ S'.2)
    rw [Matrix.toBlock_apply, Matrix.map_apply, Matrix.zero_apply, hφ,
      combQ2A_ends_map_resolventL hT0]
    simp only [hne, ↓reduceIte]
  have h3 : combQA_schur (combQA_endsP Ω Xs) ((combQA_resolventL T).map φ) =
      ((combQA_resolventL T).map φ).toBlock (combQA_endsP Ω Xs) (combQA_endsP Ω Xs) := by
    unfold combQA_schur
    rw [hPQ, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  rw [h3] at h1
  have h2 := congrFun (congrFun h1 i) j
  rw [Matrix.map_apply, Matrix.toBlock_apply, Matrix.map_apply, hφ,
    combQ2A_ends_map_resolventL hT0] at h2
  rw [h2]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
  · have hne : (i : combA_State Ω) ≠ j := fun h ↦ hij (Subtype.ext h)
    simp only [hij, hne, ↓reduceIte]

/-- The diagonal entries of `M₁` and `M₂` are `1` at zero activity, as power series in `s`. -/
theorem combQ2A_ends_map_M_diag {Ω : Finset Site} (𝔅 : Finset Bond) {A B : combA_Mat Ω}
    (hAB : A * B = 1) (hBA : B * A = 1)
    (hc : ∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0)
    (Xs : combA_State Ω)
    (M : Matrix {S // combQA_endsP Ω Xs S} {S // combQA_endsP Ω Xs S} (PowerSeries BondSeries))
    (hM : M = combQA_schurM1 (combQA_endsP Ω Xs) (A.map PowerSeries.C)
        (combQA_resolventL (combQA_Tc Ω 𝔅)) ∨
      M = combQA_schurM2 (combQA_endsP Ω Xs) (A.map PowerSeries.C) (combQA_conjL 𝔅 A B))
    (i : {S // combQA_endsP Ω Xs S}) :
    PowerSeries.map MvPowerSeries.constantCoeff (M i i) = 1 := by
  ext n
  rw [PowerSeries.coeff_map, combQA_end_M_const 𝔅 hAB hBA hc Xs M hM i i n,
    PowerSeries.coeff_one]
  simp

section Tree

variable {ζ : ℂ} {r : ℕ} {X : Finset Site} {F : Finset Bond} {A B W : combA_Mat X}

/-- The entries of `M₂ = 𝒜_PP - L'_PQ (L'_QQ)⁻¹ 𝒜_QP` are regular at `(λ, q) = (1, ζ)` when
`𝒜 = I + O(c)` is regular at `ζ` with inverse `𝒜⁻¹`: the matrix `L' = λ I - 𝒜 T 𝒜⁻¹` has
regular coefficients and equals `λ I - D` at zero activity, so `(L'_QQ)⁻¹` is regular. -/
theorem combQ2A_ends_regS_M2 (hζ : IsPrimitiveRoot ζ r) (hX : X.card = 2 * r)
    (Xs : combA_State X) (hXs : (Xs : Finset Site) = X) (hAB : A * B = 1) (hBA : B * A = 1)
    (hc : ∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0)
    (hA : ∀ S' S, seriesRegAt ζ (A S' S)) (i j : {S // combQA_endsP X Xs S}) :
    combQA_RegS ζ (combQA_schurM2 (combQA_endsP X Xs) (A.map PowerSeries.C)
      (combQA_conjL F A B) i j) := by
  have hT := combQA_Tc_hyp ζ X F
  have hB := (combAN_inv_const_reg hBA hc hA).2
  have hT' : ∀ S' S, seriesRegAt ζ ((A * combQA_Tc X F * B) S' S) :=
    combAN_reg_mul (combAN_reg_mul hA hT.2) hB
  have hT'0 : combQA_end_ConstD (A * combQA_Tc X F * B) := combQA_end_constD_conj hBA hc hT.1
  rw [combQA_end_conjL_eq F hAB]
  obtain ⟨-, hinv, -⟩ := combQA_schur_regular hζ hX Xs hXs _ hT'0 hT'
  have hA' : ∀ S' S, (A.map (PowerSeries.C : BondSeries →+* PowerSeries BondSeries)) S' S ∈
      (combQA_reg_incl ζ).range := by
    intro S' S
    rw [← combQA_end_regS_iff]
    intro n μ
    rw [Matrix.map_apply, PowerSeries.coeff_C]
    split_ifs
    · exact hA S' S μ
    · rw [map_zero]
      exact Subring.zero_mem _
  have hL : ∀ S' S, combQA_resolventL (A * combQA_Tc X F * B) S' S ∈
      (combQA_reg_incl ζ).range := by
    intro S' S
    rw [← combQA_reg_map_liftL _ hT']
    exact ⟨_, rfl⟩
  rw [combQA_end_regS_iff]
  unfold combQA_schurM2
  rw [Matrix.sub_apply, Matrix.mul_apply]
  refine Subring.sub_mem _ (hA' _ _) (Subring.sum_mem _ fun k _ ↦
    Subring.mul_mem _ ?_ (hA' _ _))
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun l _ ↦
    Subring.mul_mem _ (hL _ _) ((combQA_end_regS_iff _).mp (hinv l k))

/-- **ENp2** (l.698-701), explicit form: in degree `m = 2r - 1` (for every `r ≥ 1`), as power
series in `s = λ - 1`,
`[c^μ] (B'_{X,∅} - B_{X,∅}) = [c^μ] (M₂)_{X,∅} · (λ - 1) - [c^μ] (M₁)_{X,∅} · (λ - q^r)`,
where `λ - 1 = s` and `λ - q^r = s + (1 - q^r)`. -/
theorem combQ2A_ends_schur_diff_explicit (hr : 1 ≤ r) (hX : X.card = 2 * r)
    (Xs : combA_State X) (hXs : (Xs : Finset Site) = X) (hF : IsOddSpanTree F X)
    (hW : combA_IsNormalForm ζ r X F A B W) (hloc : combAN_Loc F A) (μ : Bond →₀ ℕ)
    (hμ : μ.degree = 2 * r - 1) :
    PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n
          (combQA_schur (combQA_endsP X Xs) (combQA_conjL F A B)
            (combQA_endX X Xs) (combQA_endVac X Xs)))) -
        PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n
          (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tc X F))
            (combQA_endX X Xs) (combQA_endVac X Xs)))) =
      PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n
          (combQA_schurM2 (combQA_endsP X Xs) (A.map PowerSeries.C) (combQA_conjL F A B)
            (combQA_endX X Xs) (combQA_endVac X Xs)))) * PowerSeries.X -
        PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n
          (combQA_schurM1 (combQA_endsP X Xs) (A.map PowerSeries.C)
            (combQA_resolventL (combQA_Tc X F)) (combQA_endX X Xs) (combQA_endVac X Xs)))) *
          (PowerSeries.X + PowerSeries.C (1 - (RatFunc.X : RatFunc ℚ) ^ r)) := by
  classical
  obtain ⟨-, -, hint⟩ := combQA_ends_intertwine F hW.1 hW.2.1 hW.2.2.1 Xs
  obtain ⟨hGB, hGB', -, -⟩ := combQA_end_gr_ends F hW.1 hW.2.1 hW.2.2.1 hloc Xs
  have hM1 := combQA_ends_M_degree hX Xs hXs hF hW hloc _ (Or.inl rfl)
  have hM2 := combQA_ends_M_degree hX Xs hXs hF hW hloc _ (Or.inr rfl)
  have hXv := combQA_end_ne_vac hr hX Xs hXs
  have hne : combQA_endVac X Xs ≠ combQA_endX X Xs :=
    fun h ↦ hXv (congrArg Subtype.val h).symm
  have hk : (Xs : Finset Site).card / 2 = r := by rw [hXs, hX]; omega
  have hT : combQA_end_ConstD (combQA_Tc X F) := (combQA_Tc_hyp 1 X F).1
  have hT1 := combQA_end_constD_conj hW.2.1 hW.2.2.1 hT
  -- the `(X, ∅)` entry of `B' M₁ = M₂ B`
  have hsum : ∀ f : {S // combQA_endsP X Xs S} → PowerSeries BondSeries,
      ∑ k, f k = f (combQA_endVac X Xs) + f (combQA_endX X Xs) := by
    intro f
    refine Finset.sum_eq_add _ _ hne (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)
    rcases k.2 with h | h
    · exact absurd (Subtype.ext h) hk.1
    · exact absurd (Subtype.ext h) hk.2
  have e := congrFun (congrFun hint (combQA_endX X Xs)) (combQA_endVac X Xs)
  rw [Matrix.mul_apply, Matrix.mul_apply, hsum, hsum] at e
  have e2 := congrArg (fun y ↦ PowerSeries.mk fun n ↦
    MvPowerSeries.coeff μ (PowerSeries.coeff n y)) e
  simp only [combQ2A_ends_mk_add] at e2
  -- the off-diagonal factors vanish below degree `m`
  have v1 : ∀ (n : ℕ) (ν : Bond →₀ ℕ), ν.degree < μ.degree → MvPowerSeries.coeff ν
      (PowerSeries.coeff n (combQA_schur (combQA_endsP X Xs) (combQA_conjL F A B)
        (combQA_endX X Xs) (combQA_endVac X Xs))) = 0 := fun n ν hν ↦
    combQA_end_gr_offdiag hX Xs hXs hF hGB' hne.symm n (by omega)
  have v2 : ∀ (n : ℕ) (ν : Bond →₀ ℕ), ν.degree < μ.degree → MvPowerSeries.coeff ν
      (PowerSeries.coeff n (combQA_schurM1 (combQA_endsP X Xs) (A.map PowerSeries.C)
        (combQA_resolventL (combQA_Tc X F)) (combQA_endX X Xs) (combQA_endVac X Xs))) = 0 :=
    fun n ν hν ↦ hM1.2.1 _ _ n ν hne.symm (by omega)
  have v3 : ∀ (n : ℕ) (ν : Bond →₀ ℕ), ν.degree < μ.degree → MvPowerSeries.coeff ν
      (PowerSeries.coeff n (combQA_schurM2 (combQA_endsP X Xs) (A.map PowerSeries.C)
        (combQA_conjL F A B) (combQA_endX X Xs) (combQA_endVac X Xs))) = 0 :=
    fun n ν hν ↦ hM2.2.1 _ _ n ν hne.symm (by omega)
  have v4 : ∀ (n : ℕ) (ν : Bond →₀ ℕ), ν.degree < μ.degree → MvPowerSeries.coeff ν
      (PowerSeries.coeff n (combQA_schur (combQA_endsP X Xs)
        (combQA_resolventL (combQA_Tc X F)) (combQA_endX X Xs) (combQA_endVac X Xs))) = 0 :=
    fun n ν hν ↦ combQA_end_gr_offdiag hX Xs hXs hF hGB hne.symm n (by omega)
  -- the diagonal factors at zero activity
  have c1 := combQ2A_ends_map_M_diag F hW.1 hW.2.1 hW.2.2.1 Xs _ (Or.inl rfl)
    (combQA_endVac X Xs)
  have c4 := combQ2A_ends_map_M_diag F hW.1 hW.2.1 hW.2.2.1 Xs _ (Or.inr rfl)
    (combQA_endX X Xs)
  have c2 : PowerSeries.map MvPowerSeries.constantCoeff
      (combQA_schur (combQA_endsP X Xs) (combQA_conjL F A B) (combQA_endX X Xs)
        (combQA_endX X Xs)) =
      PowerSeries.X + PowerSeries.C (1 - (RatFunc.X : RatFunc ℚ) ^ r) := by
    have hk' : (((combQA_endX X Xs : {S // combQA_endsP X Xs S}) : combA_State X) :
        Finset Site).card / 2 = r := hk
    rw [combQA_end_conjL_eq F hW.1, combQ2A_ends_map_schur hT1]
    simp only [↓reduceIte]
    rw [hk', map_sub, map_one]
    ring
  have c3 : PowerSeries.map MvPowerSeries.constantCoeff
      (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tc X F))
        (combQA_endVac X Xs) (combQA_endVac X Xs)) = PowerSeries.X := by
    rw [combQ2A_ends_map_schur hT]
    simp [combQA_endVac, combA_vac]
  rw [combQ2A_ends_mk_mul_left v1, combQ2A_ends_mk_mul_right v2, combQ2A_ends_mk_mul_left v3,
    combQ2A_ends_mk_mul_right v4, c1, c2, c3, c4] at e2
  linear_combination e2

/-- **ENp2** (l.698-701): in degree `m = 2r - 1`, the difference between `B'_{X,∅}` and
`B_{X,∅}`, as a power series in `s = λ - 1`, consists of regular multiples of `λ - 1` and
`λ - q^r`: it is `ρ₁ (λ - 1) + ρ₂ (λ - q^r)` with `ρ₁`, `ρ₂` power series in `s` all of whose
coefficients are regular at `ζ`. Here `λ - 1 = PowerSeries.X` and
`λ - q^r = PowerSeries.X + PowerSeries.C (1 - q^r)`. One may take `ρ₁ = [c^μ] (M₂)_{X,∅}` and
`ρ₂ = -[c^μ] (M₁)_{X,∅}` (`combQ2A_ends_schur_diff_explicit`). -/
theorem combQ2A_ends_schur_diff_lambda (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    (hX : X.card = 2 * r) (Xs : combA_State X) (hXs : (Xs : Finset Site) = X)
    (hF : IsOddSpanTree F X) (hW : combA_IsNormalForm ζ r X F A B W)
    (hloc : combAN_Loc F A) (μ : Bond →₀ ℕ) (hμ : μ.degree = 2 * r - 1) :
    ∃ ρ₁ ρ₂ : PowerSeries (RatFunc ℚ),
      (∀ n, PowerSeries.coeff n ρ₁ ∈ regAt ζ) ∧
      (∀ n, PowerSeries.coeff n ρ₂ ∈ regAt ζ) ∧
      PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n
          (combQA_schur (combQA_endsP X Xs) (combQA_conjL F A B)
            (combQA_endX X Xs) (combQA_endVac X Xs)))) -
        PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n
          (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tc X F))
            (combQA_endX X Xs) (combQA_endVac X Xs)))) =
        ρ₁ * PowerSeries.X +
          ρ₂ * (PowerSeries.X + PowerSeries.C (1 - (RatFunc.X : RatFunc ℚ) ^ r)) := by
  refine ⟨PowerSeries.mk fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n
      (combQA_schurM2 (combQA_endsP X Xs) (A.map PowerSeries.C) (combQA_conjL F A B)
        (combQA_endX X Xs) (combQA_endVac X Xs))),
    -PowerSeries.mk fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n
      (combQA_schurM1 (combQA_endsP X Xs) (A.map PowerSeries.C)
        (combQA_resolventL (combQA_Tc X F)) (combQA_endX X Xs) (combQA_endVac X Xs))),
    fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · rw [PowerSeries.coeff_mk]
    exact combQ2A_ends_regS_M2 hζ hX Xs hXs hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1 _ _ n μ
  · rw [map_neg, PowerSeries.coeff_mk]
    exact Subring.neg_mem _
      (combQA_end_regS_M1 hζ hX Xs hXs hW.2.2.2.1 (combQA_endX X Xs) (combQA_endVac X Xs) n μ)
  · rw [combQ2A_ends_schur_diff_explicit (by omega) hX Xs hXs hF hW hloc μ hμ]
    ring

end Tree

/-- **ENp2** (l.700-701): `λ - 1` and `λ - q^r` vanish at `(λ, q) = (1, ζ)`. With `λ = 1 + s`,
the constant coefficients in `s` of `λ - 1 = s` and of `λ - q^r = s + (1 - q^r)` are `0` and
`1 - q^r`; the latter is regular at a primitive `r`-th root of unity `ζ`, with value `0`. -/
theorem combQ2A_ends_vanish {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) :
    PowerSeries.constantCoeff (PowerSeries.X : PowerSeries (RatFunc ℚ)) = 0 ∧
      PowerSeries.constantCoeff
          (PowerSeries.X + PowerSeries.C (1 - (RatFunc.X : RatFunc ℚ) ^ r)) =
        1 - (RatFunc.X : RatFunc ℚ) ^ r ∧
      1 - (RatFunc.X : RatFunc ℚ) ^ r ∈ regAt ζ ∧
      ratEval ζ (1 - (RatFunc.X : RatFunc ℚ) ^ r) = 0 := by
  refine ⟨PowerSeries.constantCoeff_X, ?_, one_sub_X_pow_mem_regAt ζ r,
    ratEval_one_sub_X_pow_self hζ⟩
  rw [map_add, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_add]

/-- **ENp2** (l.687-704) without a hypothesis on the conjugating matrix. On an all-odd spanning
tree `F` of a set `X` of `2r` sites (`r ≥ 2`, `ζ` a primitive `r`-th root of unity) there is a
resonant normal form `(𝒜, 𝒜⁻¹, W')` of `(X, F)` (the one of `combQA_resonant_normal_form_T`)
such that: `M₁` and `M₂` reduce to `I` at zero activity, their off-diagonal entries have degree
at least `m = 2r - 1` and their diagonal entries have no term of degree one; for every `|μ| = m`
the difference `[c^μ] (B'_{X,∅} - B_{X,∅})` is `ρ₁ (λ - 1) + ρ₂ (λ - q^r)` with `ρ₁`, `ρ₂`
regular in every power of `s = λ - 1`; and the transition coefficient of the normal form at `ζ`
is `-[c^F] B_{X,∅}` at `(1, ζ)`, also equal to `-[w^F] B_{X,∅}` for the transfer matrix in the
variables `w`. -/
theorem combQ2A_ends_exists {ζ : ℂ} {r : ℕ} {X : Finset Site} {F : Finset Bond} (hr : 2 ≤ r)
    (hζ : IsPrimitiveRoot ζ r) (hX : X.card = 2 * r) (Xs : combA_State X)
    (hXs : (Xs : Finset Site) = X) (hF : IsOddSpanTree F X) :
    ∃ A B W : combA_Mat X, combA_IsNormalForm ζ r X F A B W ∧
      ((∀ i j n, MvPowerSeries.constantCoeff (PowerSeries.coeff n
          (combQA_schurM1 (combQA_endsP X Xs) (A.map PowerSeries.C)
            (combQA_resolventL (combQA_Tc X F)) i j)) = if i = j ∧ n = 0 then 1 else 0) ∧
        (∀ i j n (μ : Bond →₀ ℕ), i ≠ j → μ.degree < 2 * r - 1 →
          MvPowerSeries.coeff μ (PowerSeries.coeff n
            (combQA_schurM1 (combQA_endsP X Xs) (A.map PowerSeries.C)
              (combQA_resolventL (combQA_Tc X F)) i j)) = 0) ∧
        ∀ i n (μ : Bond →₀ ℕ), μ.degree = 1 →
          MvPowerSeries.coeff μ (PowerSeries.coeff n
            (combQA_schurM1 (combQA_endsP X Xs) (A.map PowerSeries.C)
              (combQA_resolventL (combQA_Tc X F)) i i)) = 0) ∧
      ((∀ i j n, MvPowerSeries.constantCoeff (PowerSeries.coeff n
          (combQA_schurM2 (combQA_endsP X Xs) (A.map PowerSeries.C)
            (combQA_conjL F A B) i j)) = if i = j ∧ n = 0 then 1 else 0) ∧
        (∀ i j n (μ : Bond →₀ ℕ), i ≠ j → μ.degree < 2 * r - 1 →
          MvPowerSeries.coeff μ (PowerSeries.coeff n
            (combQA_schurM2 (combQA_endsP X Xs) (A.map PowerSeries.C)
              (combQA_conjL F A B) i j)) = 0) ∧
        ∀ i n (μ : Bond →₀ ℕ), μ.degree = 1 →
          MvPowerSeries.coeff μ (PowerSeries.coeff n
            (combQA_schurM2 (combQA_endsP X Xs) (A.map PowerSeries.C)
              (combQA_conjL F A B) i i)) = 0) ∧
      (∀ μ : Bond →₀ ℕ, μ.degree = 2 * r - 1 →
        ∃ ρ₁ ρ₂ : PowerSeries (RatFunc ℚ),
          (∀ n, PowerSeries.coeff n ρ₁ ∈ regAt ζ) ∧
          (∀ n, PowerSeries.coeff n ρ₂ ∈ regAt ζ) ∧
          PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n
              (combQA_schur (combQA_endsP X Xs) (combQA_conjL F A B)
                (combQA_endX X Xs) (combQA_endVac X Xs)))) -
            PowerSeries.mk (fun n ↦ MvPowerSeries.coeff μ (PowerSeries.coeff n
              (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tc X F))
                (combQA_endX X Xs) (combQA_endVac X Xs)))) =
            ρ₁ * PowerSeries.X +
              ρ₂ * (PowerSeries.X + PowerSeries.C (1 - (RatFunc.X : RatFunc ℚ) ^ r))) ∧
      ratEval ζ (MvPowerSeries.coeff (bondExp F) (W Xs (combA_vac X))) =
          -ratEval ζ (MvPowerSeries.coeff (bondExp F) (PowerSeries.constantCoeff
            (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tc X F))
              (combQA_endX X Xs) (combQA_endVac X Xs)))) ∧
        ratEval ζ (MvPowerSeries.coeff (bondExp F) (W Xs (combA_vac X))) =
          -ratEval ζ (MvPowerSeries.coeff (bondExp F) (PowerSeries.constantCoeff
            (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tw X F))
              (combQA_endX X Xs) (combQA_endVac X Xs)))) := by
  obtain ⟨A, B, W, hW, hloc, -⟩ :=
    combQA_resonant_normal_form_T hr hζ X F (subset_bonds_of_isOddSpanTree hF)
  exact ⟨A, B, W, hW, combQA_ends_M_degree hX Xs hXs hF hW hloc _ (Or.inl rfl),
    combQA_ends_M_degree hX Xs hXs hF hW hloc _ (Or.inr rfl),
    fun μ hμ ↦ combQ2A_ends_schur_diff_lambda hr hζ hX Xs hXs hF hW hloc μ hμ,
    combQA_ends_transition hr hζ hX Xs hXs hF hW hloc⟩

end Ising3D
