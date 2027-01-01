import Ising.Shared.Theta.Galois.Limit
import Ising.Shared.Theta.Growth.Jets
import Ising.Shared.Theta.CharacteristicTwo.Final

/-!
# The Galois group of the reduced jet field is `ℤ₂` (Krull topology)

Equation `eq:procyclic` of Proposition `prop:actual` of the combined manuscript.

* `combG_jetBarField_eq`: the field generated over `F₂(z)` by all reduced Hasse jets `ā_j(G)` of
  the Ising unit is `L_∞ = ⋃_n L_n`. The jets are `ā_{4i} = a_i(𝔍)⁴` and `ā_j = 0` for `4 ∤ j`
  (`modTwo_jetBar_eq_unconditional`); `F₂(z)(a_i(𝔍) : i < 2ⁿ) = L_n` (`artIndep_jetField_eq`), and
  passing to fourth powers does not change the field generated, as `L_n/F₂(z)` is separable
  (`IntermediateField.adjoin_eq_adjoin_pow_expChar_pow_of_isSeparable`).
* `combG_PhiHom_continuous`: `ℤ₂ → Gal(L_∞/F₂(z))` is continuous for the Krull topology: a finite
  subextension `E` of `L_∞` lies in some `L_N`, and `2^N ℤ₂` acts trivially on `L_N`.
* `combG_Linf_procyclic`: a continuous bijective homomorphism from the compact group `ℤ₂` to the
  Hausdorff group `Gal(L_∞/F₂(z))` (`krullTopology_t2`) is an isomorphism of topological groups.
-/

open PowerSeries Topology

namespace Ising3D

/-- `L_∞` is algebraic over `F₂(z)` (every element lies in a finite `L_n`). -/
instance combG_Linf_isIntegral : Algebra.IsIntegral (RatFunc (ZMod 2)) combG_Linf := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := combG_mem_Linf.mp x.2
  have := thetaTower_finiteDimensional n
  have h : IsIntegral (RatFunc (ZMod 2)) (⟨x, hn⟩ : thetaTowerField modTwoS n) :=
    IsIntegral.of_finite _ _
  exact h.map (IntermediateField.inclusion (combG_le_Linf n))

/-- A finite-dimensional subextension of `L_∞/F₂(z)` lies in some `L_N`. -/
theorem combG_finite_le (E : IntermediateField (RatFunc (ZMod 2)) combG_Linf)
    [FiniteDimensional (RatFunc (ZMod 2)) E] :
    ∃ N, ∀ y : E, ((y : combG_Linf) : LaurentSeries (ZMod 2)) ∈ thetaTowerField modTwoS N := by
  classical
  let b := Module.finBasis (RatFunc (ZMod 2)) E
  choose m hm using fun i ↦ combG_mem_Linf.mp ((b i : combG_Linf)).2
  refine ⟨Finset.univ.sup m, fun y ↦ ?_⟩
  let g : E →ₗ[RatFunc (ZMod 2)] LaurentSeries (ZMod 2) :=
    (combG_Linf.val.comp E.val).toLinearMap
  have hy : g y = ∑ i, (b.repr y i) • g (b i) := by
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]
    simp only [map_smul]
  show g y ∈ _
  rw [hy]
  exact sum_mem fun i _ ↦ IntermediateField.smul_mem _
    (thetaTower_mono modTwoS (Finset.le_sup (Finset.mem_univ i)) (hm i))

/-- **Continuity** of `ℤ₂ → Gal(L_∞/F₂(z))` for the Krull topology. -/
theorem combG_PhiHom_continuous : Continuous combG_PhiHom := by
  refine continuous_of_continuousAt_one combG_PhiHom ?_
  rw [ContinuousAt, map_one]
  intro s hs
  rw [krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, hE, hEs⟩ := hs
  obtain ⟨N, hN⟩ := combG_finite_le E
  have hball : Metric.closedBall (0 : ℤ_[2]) ((2 : ℝ) ^ (-(N : ℤ))) ∈ 𝓝 (0 : ℤ_[2]) :=
    Metric.closedBall_mem_nhds _ (by positivity)
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (hball : _ ∈ 𝓝 (1 : Multiplicative ℤ_[2])) fun a ha ↦ ?_
  apply hEs
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have hyN := hN ⟨y, hy⟩
  have h0 : PadicInt.toZModPow N (Multiplicative.toAdd a) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    have ha' : dist (Multiplicative.toAdd a) 0 ≤ (2 : ℝ) ^ (-(N : ℤ)) := ha
    rwa [dist_zero_right] at ha'
  apply Subtype.ext
  rw [show y = ⟨(y : LaurentSeries (ZMod 2)), combG_le_Linf N hyN⟩ from rfl,
    combG_PhiHom_apply _ N hyN, combG_lev, h0, combG_tauZ_zero, combG_ext_one_aut]

/-- **`Gal(L_∞/F₂(z)) ≅ ℤ₂`** as topological groups (Krull topology). -/
theorem combG_Linf_procyclic :
    Nonempty ((combG_Linf ≃ₐ[RatFunc (ZMod 2)] combG_Linf) ≃ₜ* Multiplicative ℤ_[2]) := by
  have : T2Space (combG_Linf ≃ₐ[RatFunc (ZMod 2)] combG_Linf) := krullTopology_t2
  have : CompactSpace (Multiplicative ℤ_[2]) := inferInstanceAs (CompactSpace ℤ_[2])
  let e : Multiplicative ℤ_[2] ≃* (combG_Linf ≃ₐ[RatFunc (ZMod 2)] combG_Linf) :=
    MulEquiv.ofBijective combG_PhiHom ⟨combG_PhiHom_injective, combG_PhiHom_surjective⟩
  have hc : Continuous e := combG_PhiHom_continuous
  let h := hc.homeoOfEquivCompactToT2 (f := e.toEquiv)
  exact ⟨({ toMulEquiv := e, continuous_toFun := hc, continuous_invFun := h.symm.continuous } :
    Multiplicative ℤ_[2] ≃ₜ* (combG_Linf ≃ₐ[RatFunc (ZMod 2)] combG_Linf)).symm⟩

/-! ## The field of all reduced jets -/

/-- The jets `a_i(𝔍)` lie in `L_∞`. -/
theorem combG_jet_mem_Linf (i : ℕ) : modTwoJet modTwoJz i ∈ combG_Linf := by
  refine combG_le_Linf i ?_
  rw [← artIndep_jetField_eq i]
  exact IntermediateField.subset_adjoin _ _ ⟨i, Set.mem_Iio.mpr (Nat.lt_two_pow_self), rfl⟩

/-- **The field of all reduced Hasse jets of `G` is `L_∞`** (equation `eq:ising-finite-level` at all
levels): the jets `ā_{4i} = a_i(𝔍)⁴` generate the same field as the `a_i(𝔍)`, by separability. -/
theorem combG_jetBarField_eq (E : ℤ⟦X⟧) (hE1 : PowerSeries.constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = PowerSeries.map (Int.castRingHom ℚ) E) :
    IntermediateField.adjoin (RatFunc (ZMod 2))
        (Set.range (hasseObsJetBar 2 (PowerSeries.expand 2 two_ne_zero E))) = combG_Linf := by
  have hj := modTwo_jetBar_eq_unconditional E hE1 hE
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rw [hj j]
    split_ifs
    · exact pow_mem (combG_jet_mem_Linf (j / 4)) 4
    · exact zero_mem _
  · refine iSup_le fun n ↦ ?_
    have hchar : CharP (RatFunc (ZMod 2)) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
    have : ExpChar (RatFunc (ZMod 2)) 2 := ExpChar.prime Nat.prime_two
    have hfield := artIndep_jetField_eq n
    rw [modTwoJetField] at hfield
    have hsep : Algebra.IsSeparable (RatFunc (ZMod 2)) (IntermediateField.adjoin
        (RatFunc (ZMod 2)) (modTwoJet modTwoJz '' Set.Iio (2 ^ n))) := by
      rw [hfield]
      exact (combG_tower_galois_cyclic n).1.to_isSeparable
    rw [← hfield, IntermediateField.adjoin_eq_adjoin_pow_expChar_pow_of_isSeparable
      (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) _ 2 2, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨4 * i, ?_⟩
    rw [hj]
    simp only [dvd_mul_right 4 i, ↓reduceIte, Nat.mul_div_cancel_left i (by norm_num : 0 < 4)]
    norm_num

end Ising3D
