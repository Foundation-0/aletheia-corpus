import Ising.Shared.Arithmetic.MeromorphicFunctions.Series
import Ising.Shared.Theta.CharacteristicTwo.Final
import Ising.Shared.Theta.CharacteristicTwo.Field
import Ising.Shared.Theta.Series.Field
import Ising.Shared.Theta.Growth.Degree
import Ising.Shared.Theta.Growth.Jets

/-!
# Two isotropic statements of the combined manuscript in their literal form

* `comb_partition_span_not_finite` (Theorem `thm:nonhol`, dimension form): the `ℂ(z)`-span of
  the derivatives of the normalised unit `G`, and of every `𝒵` with `𝒵² (1 - z²)³ = 4 G²`, is
  infinite-dimensional. A finite-dimensional span makes the series D-finite
  (`combS_isDFinite_of_span_finite`: more derivatives than the dimension are linearly dependent
  over `ℂ(z)`; clearing denominators gives an operator with polynomial coefficients), which
  `modTwo_ising_not_isDFinite_closed` excludes.
* `comb_jetBar_field_eq` (Proposition `prop:actual`, equation `eq:ising-finite-level`): the
  reduced Hasse jets `ā_j(G)`, `j < 4N`, `N = 2ⁿ`, generate the level-`n` theta field, of degree
  `N` over `F₂(z)`. Since `Ḡ = 𝔍⁴`, the jets are `ā_{4k} = a_k(𝔍)⁴` and `0` in the other orders
  (`modTwo_jetBar_eq_unconditional`), so they generate the Frobenius twist of the jet field of
  `𝔍`; the jet field of `𝔍` is the theta field (`artIndep_jetField_eq`), whose Frobenius twist
  is the theta field again, both having degree `2ⁿ` (`thetaTower_finrank_ge4`,
  `artIndep_tower_finrank`).
-/

open scoped PowerSeries Polynomial LaurentSeries

namespace Ising3D

noncomputable section

/-! ## The dimension form of the non-holonomicity theorem -/

/-- The field `ℂ⸨z⸩` of Laurent series as an algebra over `ℂ(z)` (Mathlib's scoped
`RatFunc.liftAlgebra`, specialised as in `hasseObsLaurentAlgebra`). -/
instance comb_laurentAlgebraC : Algebra (RatFunc ℂ) (LaurentSeries ℂ) :=
  RatFunc.liftAlgebra ℂ (LaurentSeries ℂ)

/-- The Laurent expansion of `p • f` (`p ∈ ℂ[z]`, `f ∈ ℂ⟦z⟧`) is the image of `p` in `ℂ(z)`
acting on the Laurent expansion of `f`. -/
theorem combS_coe_polySmul (p : ℂ[X]) (f : ℂ⟦X⟧) :
    ((p • f : ℂ⟦X⟧) : LaurentSeries ℂ) =
      algebraMap ℂ[X] (RatFunc ℂ) p • ((f : ℂ⟦X⟧) : LaurentSeries ℂ) := by
  rw [algebraMap_smul, Algebra.smul_def, Algebra.smul_def, map_mul]
  rfl

/-- If the `ℂ(z)`-span of the Laurent expansions of the derivatives `f^{(j)}`, `j ≥ 0`, is
finite-dimensional, then `f` is D-finite: some `d + 1` of the derivatives are linearly dependent
over `ℂ(z)`, and clearing the denominators of the relation gives a nonzero differential operator
with polynomial coefficients annihilating `f`. -/
theorem combS_isDFinite_of_span_finite (f : ℂ⟦X⟧)
    (h : Module.Finite (RatFunc ℂ) (Submodule.span (RatFunc ℂ)
      (Set.range fun j : ℕ ↦ ((iterDeriv j f : ℂ⟦X⟧) : LaurentSeries ℂ)))) :
    IsDFinite f := by
  classical
  set V := Submodule.span (RatFunc ℂ)
    (Set.range fun j : ℕ ↦ ((iterDeriv j f : ℂ⟦X⟧) : LaurentSeries ℂ)) with hV
  set d := Module.finrank (RatFunc ℂ) V with hd
  let v : Fin (d + 1) → V := fun j ↦ ⟨_, Submodule.subset_span ⟨(j : ℕ), rfl⟩⟩
  have hnli : ¬ LinearIndependent (RatFunc ℂ) v := by
    intro hli
    have hc := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hc
    omega
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnli
  have hrel : ∑ i, g i • ((iterDeriv i f : ℂ⟦X⟧) : LaurentSeries ℂ) = 0 := by
    have h1 := congrArg Subtype.val hg
    rw [Submodule.coe_sum, Submodule.coe_zero] at h1
    exact h1
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℂ[X]) g
  have hb' : ∀ i, ∃ q : ℂ[X], algebraMap ℂ[X] (RatFunc ℂ) q = (b : ℂ[X]) • g i :=
    fun i ↦ RingHom.mem_rangeS.mp (hb i)
  choose p hp using hb'
  have hb0 : (b : ℂ[X]) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hp0 : p i₀ ≠ 0 := by
    intro h0
    have h1 := hp i₀
    rw [h0, map_zero, Algebra.smul_def, eq_comm, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact hb0 ((map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mp h1)
    · exact hi₀ h1
  have hrelp : ∑ i, p i • iterDeriv i f = 0 := by
    refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ) ?_
    rw [map_sum, map_zero]
    have h1 : ∀ i, ((p i • iterDeriv i f : ℂ⟦X⟧) : LaurentSeries ℂ) =
        (b : ℂ[X]) • (g i • ((iterDeriv i f : ℂ⟦X⟧) : LaurentSeries ℂ)) := fun i ↦ by
      rw [combS_coe_polySmul, hp, smul_assoc]
    simp only [h1]
    rw [← Finset.smul_sum, hrel, smul_zero]
  let p' : ℕ → ℂ[X] := fun n ↦ if hn : n < d + 1 then p ⟨n, hn⟩ else 0
  have hsupp : ∀ n, p' n ≠ 0 → n ∈ Finset.range (d + 1) := by
    intro n hn
    rw [Finset.mem_range]
    by_contra hlt
    exact hn (by simp only [p', hlt, ↓reduceDIte])
  refine ⟨Finsupp.onFinset (Finset.range (d + 1)) p' hsupp, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun a : ℕ →₀ ℂ[X] ↦ a i₀) h0
    simp only [Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply, p', i₀.2,
      ↓reduceDIte] at h1
    exact hp0 h1
  · rw [Finsupp.onFinset_sum hsupp fun n ↦ zero_smul ℂ[X] (iterDeriv n f),
      ← Fin.sum_univ_eq_sum_range (fun n ↦ p' n • iterDeriv n f)]
    rw [← hrelp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [p', i.2, ↓reduceDIte]

/-- **C1 (Theorem `thm:nonhol`, dimension form).** The `ℂ(z)`-span of the derivatives of the
normalised unit `G`, and of every `𝒵` with `𝒵² (1 - z²)³ = 4 G²`, is infinite-dimensional. -/
theorem comb_partition_span_not_finite :
    ¬ Module.Finite (RatFunc ℂ) (Submodule.span (RatFunc ℂ)
        (Set.range fun j : ℕ ↦ ((iterDeriv j artMerG : ℂ⟦X⟧) : LaurentSeries ℂ))) ∧
    ∀ Zs : ℂ⟦X⟧, Zs ^ 2 * (1 - PowerSeries.X ^ 2) ^ 3 = 4 * artMerG ^ 2 →
      ¬ Module.Finite (RatFunc ℂ) (Submodule.span (RatFunc ℂ)
        (Set.range fun j : ℕ ↦ ((iterDeriv j Zs : ℂ⟦X⟧) : LaurentSeries ℂ))) := by
  obtain ⟨E, -, hE, -, hG, hZ⟩ := modTwo_ising_not_isDFinite_closed
  rw [← artMer_G_eq E hE] at hG hZ
  exact ⟨fun h ↦ hG (combS_isDFinite_of_span_finite _ h),
    fun Zs hZs h ↦ hZ Zs hZs (combS_isDFinite_of_span_finite _ h)⟩

/-! ## The exact degree of the field of reduced jets -/

/-- The Frobenius twist of the level-`n` theta field is the theta field itself: the fourth
powers of the theta ratios generate a subfield of degree at least `2ⁿ` of a field of degree
`2ⁿ`. -/
theorem combS_thetaTowerField4_eq (n : ℕ) :
    thetaTowerField4 modTwoS n = thetaTowerField modTwoS n := by
  have := thetaTower_finiteDimensional n
  refine IntermediateField.eq_of_le_of_finrank_le (thetaTower_field4_le modTwoS n) ?_
  rw [artIndep_tower_finrank]
  exact thetaTower_finrank_ge4 n

/-- The fourth powers of the first `2ⁿ` normalised jets of `𝔍` generate the level-`n` theta
field. -/
theorem combS_jetField4_eq (n : ℕ) :
    modTwoJetField4 modTwoJz (2 ^ n) = thetaTowerField modTwoS n := by
  have hJ := artIndep_jetField_eq n
  rw [modTwoJetField] at hJ
  refine le_antisymm ?_ ?_
  · rw [modTwoJetField4, IntermediateField.adjoin_le_iff, ← combS_thetaTowerField4_eq n]
    rintro _ ⟨k, hk, rfl⟩
    have hmem : modTwoJet modTwoJz k ∈ thetaTowerField modTwoS n := by
      rw [← hJ]
      exact IntermediateField.subset_adjoin _ _ ⟨k, hk, rfl⟩
    exact modTwo_frobenius_adjoin _ _ hmem
  · rw [← combS_thetaTowerField4_eq n, thetaTowerField4, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, hu, rfl⟩
    have hmem : u ∈ IntermediateField.adjoin (RatFunc (ZMod 2))
        (modTwoJet modTwoJz '' Set.Iio (2 ^ n)) := by
      rw [hJ]
      exact IntermediateField.subset_adjoin _ _ hu
    have h4 := modTwo_frobenius_adjoin _ _ hmem
    rw [Set.image_image] at h4
    exact h4

/-- The reduced Hasse jets `ā_j(G)`, `j < 4N`, generate the field generated by the fourth powers
of the first `N` normalised jets of `𝔍` (`Ḡ = 𝔍⁴`: `ā_{4k} = a_k(𝔍)⁴`, the other jets vanish). -/
theorem combS_jetBar_adjoin_eq (E : ℤ⟦X⟧) (hE1 : PowerSeries.constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = PowerSeries.map (Int.castRingHom ℚ) E)
    (N : ℕ) :
    IntermediateField.adjoin (RatFunc (ZMod 2))
        (hasseObsJetBar 2 (PowerSeries.expand 2 two_ne_zero E) '' Set.Iio (4 * N)) =
      modTwoJetField4 modTwoJz N := by
  have hjet := modTwo_jetBar_eq_unconditional E hE1 hE
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, hj, rfl⟩
    rw [hjet j]
    split_ifs with h4
    · refine IntermediateField.subset_adjoin _ _ ⟨j / 4, ?_, rfl⟩
      rw [Set.mem_Iio] at hj ⊢
      omega
    · exact zero_mem _
  · rw [modTwoJetField4, IntermediateField.adjoin_le_iff]
    rintro _ ⟨k, hk, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨4 * k, ?_, ?_⟩
    · rw [Set.mem_Iio] at hk ⊢
      omega
    · rw [hjet]
      simp only [dvd_mul_right 4 k, ↓reduceIte, Nat.mul_div_cancel_left k (by norm_num : 0 < 4)]

/-- **C2 (Proposition `prop:actual`, equation `eq:ising-finite-level`; equation
`eq:intro-derivative-fields`).** The reduced Hasse jets `ā_j(G)`, `j < 4N`, `N = 2ⁿ`, generate
exactly the level-`n` theta field over `F₂(z)`, which has degree `N`. -/
theorem comb_jetBar_field_eq (E : ℤ⟦X⟧) (hE1 : PowerSeries.constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = PowerSeries.map (Int.castRingHom ℚ) E)
    (n : ℕ) :
    IntermediateField.adjoin (RatFunc (ZMod 2))
        (hasseObsJetBar 2 (PowerSeries.expand 2 two_ne_zero E) '' Set.Iio (4 * 2 ^ n)) =
      thetaTowerField modTwoS n ∧
    Module.finrank (RatFunc (ZMod 2)) (IntermediateField.adjoin (RatFunc (ZMod 2))
        (hasseObsJetBar 2 (PowerSeries.expand 2 two_ne_zero E) '' Set.Iio (4 * 2 ^ n))) =
      2 ^ n := by
  have heq : IntermediateField.adjoin (RatFunc (ZMod 2))
      (hasseObsJetBar 2 (PowerSeries.expand 2 two_ne_zero E) '' Set.Iio (4 * 2 ^ n)) =
      thetaTowerField modTwoS n := by
    rw [combS_jetBar_adjoin_eq E hE1 hE, combS_jetField4_eq]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact artIndep_tower_finrank n

end

end Ising3D
