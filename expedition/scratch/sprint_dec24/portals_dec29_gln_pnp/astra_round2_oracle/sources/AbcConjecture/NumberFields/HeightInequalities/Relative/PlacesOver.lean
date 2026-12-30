import AbcConjecture.NumberFields.RelativeDiscriminant.Symbols

noncomputable section
namespace AbcNumberFields.Relative
open NumberField IsDedekindDomain Module

namespace PlacesOver

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (K) in
def primeBelow (w : FinitePlace L) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.maximalIdeal.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot

variable (K) in
def placeBelow (w : FinitePlace L) : FinitePlace K := FinitePlace.mk (primeBelow K w)

variable (K) in
def localDeg (w : FinitePlace L) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)

instance liesOver_primeBelow (w : FinitePlace L) :
    w.maximalIdeal.asIdeal.LiesOver (primeBelow K w).asIdeal := ⟨rfl⟩

theorem localDeg_pos (w : FinitePlace L) : 0 < localDeg K w :=
  Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))

theorem apply_algebraMap_eq (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) = placeBelow K w x ^ localDeg K w := by
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (primeBelow K w) w.maximalIdeal x
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    ← FinitePlace.mk_apply, ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem placeBelow_eq_iff (w : FinitePlace L) (v : FinitePlace K) :
    placeBelow K w = v ↔ w.maximalIdeal.asIdeal.under (𝓞 K) = v.maximalIdeal.asIdeal := by
  constructor
  · rintro rfl
    rw [placeBelow, FinitePlace.maximalIdeal_mk]
    rfl
  · intro h
    rw [← FinitePlace.mk_maximalIdeal v]
    unfold placeBelow
    congr 1
    ext1
    exact h

theorem bijOn_primesOver (v : FinitePlace K) :
    Set.BijOn (fun w : FinitePlace L => w.maximalIdeal.asIdeal) {w | placeBelow K w = v}
      (IsDedekindDomain.primesOverFinset v.maximalIdeal.asIdeal (𝓞 L) : Set (Ideal (𝓞 L))) := by
  have hp0 : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  have : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  refine ⟨fun w hw => ?_, fun w₁ _ w₂ _ h => ?_, fun P hP => ?_⟩
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨w.maximalIdeal.isPrime, ⟨((placeBelow_eq_iff w v).1 hw).symm⟩⟩
  · exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    refine ⟨FinitePlace.mk ⟨P, hPp, hP0⟩, ?_, ?_⟩
    · change placeBelow K _ = v
      rw [placeBelow_eq_iff, FinitePlace.maximalIdeal_mk]
      exact hPl.over.symm
    · simp only [FinitePlace.maximalIdeal_mk]

theorem finite_placeBelow_eq (v : FinitePlace K) : {w : FinitePlace L | placeBelow K w = v}.Finite :=
  Set.Finite.of_finite_image ((Finset.finite_toSet _).subset (bijOn_primesOver v).mapsTo.image_subset)
    (bijOn_primesOver v).injOn

theorem sum_localDeg_fibre (v : FinitePlace K) :
    ∑ w ∈ (finite_placeBelow_eq (L := L) v).toFinset, localDeg K w = finrank K L := by
  set p := v.maximalIdeal.asIdeal with hp
  have hp0 : p ≠ ⊥ := v.maximalIdeal.ne_bot
  have : p.IsMaximal := v.maximalIdeal.isMaximal
  have hsum : ∑ P ∈ IsDedekindDomain.primesOverFinset p (𝓞 L),
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) = finrank K L := by
    rw [Finset.sum_subtype _ (fun P => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 L)),
      Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  rw [← finsum_mem_eq_finite_toFinset_sum,
    finsum_mem_eq_of_bijOn (f := localDeg K) (g := fun P : Ideal (𝓞 L) => P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K)) _
      (bijOn_primesOver v) (fun _ _ => rfl), finsum_mem_coe_finset, hsum]

omit [NumberField K] [NumberField L] in
theorem comap_eq_iff_liesOver (w : InfinitePlace L) (v : InfinitePlace K) :
    w.comap (algebraMap K L) = v ↔ w.LiesOver v := by
  constructor
  · rintro rfl
    exact ⟨by ext; rfl⟩
  · intro h
    exact InfinitePlace.LiesOver.comap_eq w v

theorem finsum_mem_const_eq {α : Type} [Finite α] (s : Set α) (c : ℝ) : ∑ᶠ w ∈ s, c = s.ncard * c := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ s.toFinite, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card s s.toFinite]

theorem sum_mult_fibre (v : InfinitePlace K) :
    ∑ᶠ (w : InfinitePlace L) (_ : w.comap (algebraMap K L) = v), (w.mult : ℝ) = finrank K L * v.mult := by
  have hs : {w : InfinitePlace L | w.comap (algebraMap K L) = v} =
      InfinitePlace.ramifiedPlacesOver L v ∪ InfinitePlace.unramifiedPlacesOver L v := by
    rw [InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver]
    ext w
    exact comap_eq_iff_liesOver w v
  have hram : ∀ w ∈ InfinitePlace.ramifiedPlacesOver L v, (w.mult : ℝ) = 2 := by
    intro w hw
    rw [InfinitePlace.IsComplex.mult_eq_two (InfinitePlace.isRamified_iff.1 hw.2).1]
    norm_num
  have hunr : ∀ w ∈ InfinitePlace.unramifiedPlacesOver L v, (w.mult : ℝ) = v.mult := by
    intro w hw
    have := hw.1
    rw [← hw.2.eq, InfinitePlace.LiesOver.comap_eq w v]
  have key := InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank L v
  change ∑ᶠ w ∈ {w : InfinitePlace L | w.comap (algebraMap K L) = v}, (w.mult : ℝ) = _
  rw [hs, finsum_mem_union (InfinitePlace.disjoint_ramifiedPlacesOver_unramifiedPlacesOver L v)
      (Set.toFinite _) (Set.toFinite _), finsum_mem_congr rfl hram, finsum_mem_congr rfl hunr,
    finsum_mem_const_eq, finsum_mem_const_eq]
  rcases v.isReal_or_isComplex with hv | hv
  · have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard +
        2 * (InfinitePlace.ramifiedPlacesOver L v).ncard := by
      rw [← key]; push_cast; ring
    rw [hv.mult_eq_one, hk]
    push_cast
    ring
  · have h0 : InfinitePlace.ramifiedPlacesOver L v = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      have := hw.1
      exact InfinitePlace.not_isReal_iff_isComplex.2 hv
        (InfinitePlace.IsRamified.liesOver_isReal_under w v hw.2)
    have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard := by
      rw [← key, h0]; simp
    rw [h0, hv.mult_eq_two, hk]
    simp

theorem sum_mult_comap (f : InfinitePlace K → ℝ) :
    ∑ W : InfinitePlace L, (W.mult : ℝ) * f (W.comap (algebraMap K L)) =
      finrank K L * ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun W : InfinitePlace L => W.comap (algebraMap K L)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : ∀ W ∈ Finset.univ.filter (fun W : InfinitePlace L => W.comap (algebraMap K L) = w),
      (W.mult : ℝ) * f (W.comap (algebraMap K L)) = W.mult * f w := fun W hW => by
    rw [(Finset.mem_filter.mp hW).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul,
    ← finsum_cond_eq_sum_of_cond_iff (fun W : InfinitePlace L => (W.mult : ℝ))
      (p := fun W => W.comap (algebraMap K L) = w) (fun _ => by simp), sum_mult_fibre]
  ring

end PlacesOver

open PlacesOver in
theorem placesOver : PlacesOver := by
  intro K L _ _ _ _ ι
  let _ : Algebra K L := ι.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L) q, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
  have htower : finrank ℚ K * finrank K L = finrank ℚ L := finrank_mul_finrank ℚ K L
  refine ⟨⟨placeBelow K, localDeg K, fun W => ⟨localDeg_pos W, apply_algebraMap_eq W⟩, fun w => ?_⟩, fun f => ?_⟩
  · classical
    refine ⟨(finite_placeBelow_eq (L := L) w).toFinset, fun W => Set.Finite.mem_toFinset _, ?_⟩
    rw [sum_localDeg_fibre, htower]
  · change (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, (W.mult : ℝ) * f (W.comap (algebraMap K L)) = _
    rw [sum_mult_comap, ← mul_assoc, ← Nat.cast_mul, htower]

end AbcNumberFields.Relative
