/- Reading edition
Studies minimal nonzero flat subspaces and countability of rational comparisons, then
combines many auxiliary inputs to prove the kernel bound statement for a scheme.
-/

import P.PureShimura.E.ExtendedGaloisImageStatements
import P.PureShimura.F.FieldGrowthTransferAssembly
import P.PureShimura.I.IntegralSubalgebraEmbedding
import P.PureShimura.C.CongruenceReductionAndTraceArguments
import P.PureShimura.P.PowersAlgebraicNumbersAndAssemblies

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Top.KernelBound
open Module Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.CoordinateAgreement

theorem hMapEq12 (fib : RelativeScaledBasisBound) (frameworkInput : F.SpecialPointCountabilityAndDensity) (pd : ProductDatumExists) (lp : productCompat) (productCompatibility_holds : ProductCompatibility3) (sp : BoundedSymplecticDiagonalization) (ignoreExtra : positiveRepresentationTraceBounds) (S : Scheme2) : E.FieldOfDefinitionTransfer S := by
  intro D D' α h
  have l : D'.partner 0 ≤ ⊥ := sInf_le ⟨(PrimeFiltrationFamily.bot_compatible (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  obtain ⟨c, hc⟩ := FieldGrowthTransfer.hDegreeLe2 (z := 0) fib frameworkInput pd lp productCompatibility_holds sp ignoreExtra (S.C D) (S.C D') h.1 ⟨by rw [ad_zero, Matrix.zero_mul],
    shift_derivation_eq_bot_iff.2 (l.trans bot_le)⟩ fun y hy => by rw [add_zero]; exact h.2 y hy
  refine ⟨c + 1, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, thirdCoeff, -, s, s0, hSBound⟩ := hc y k η a b
  rw [add_zero] at thirdCoeff hSBound
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), thirdCoeff, by positivity, s, s0, fun i => ⟨(hSBound i).1, (hSBound i).2.1,
    fun σ => ((hSBound i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩

variable {D D₁ : Datum2} {U : RationalSubspace D.n} {y : Vec2 D.n ℝ}
theorem eq_bot_of_ad_kills (t : D.IsMinimalLie U y) (k : ∀ w ∈ project2 U, ad D.L ℝ y *ᵥ w = 0) : U = ⊥ :=
  le_bot_iff.1 (t.2 ⊥ (PrimeFiltrationFamily.bot_compatible t.1.1).2.1 fun w hw => by
    have := ad_sq_on_pp_eq_neg t.1.1 hw.2
    rw [k w hw.1, mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _)

theorem eq_bot_or_eq_of_minimal (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (sp : BoundedSymplecticDiagonalization) (h : Minimal (fun V => D.IsMinimalLie V y ∧ V ≠ ⊥) U) {V : RationalSubspace D.n}
    (le : V ≤ U) (id : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : V = ⊥ ∨ V = U := by
  have t := h.1.1
  have ir := bracket_mem_of_generators (L := D.L) (W := project2 V) fun x a v b => cast_mem_realSpan (id x a v b)
  have n : D.TorsionMatrixCompatibility V y := ⟨t.1.1, fun x a => id x (le a), fun v b => by
    obtain ⟨a, a1, a2⟩ := (overflow_le_bucket_capacity D U y t.1).2.2.1
    have := mem_realSpan_centralizer_iff.1 a2 _ (cast_mem_realSpan (le b))
    rw [ad_mul_vec_antisymm, neg_eq_zero, ad_sub, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (cast_mem_realSpan b)⟩
  obtain ⟨V₀, a1, a2, a3⟩ := (minLie D V y).1 n
  by_cases e : V₀ = ⊥
  swap
  · exact .inr (le.antisymm ((h.2 ⟨a2, e⟩ (a1.trans le)).trans a1))
  subst e
  have m := ((energyBounds D V y n).2.1 ⊥ a2.1 a3.ge).1
  have z : project2 V ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 (by
    have := finrank_inf_pp_eq_two_mul a2.1
    rw [show project2 (⊥ : RationalSubspace D.n) ⊓ D.pp y = ⊥ from le_bot_iff.1 fun w a => negStep.eq_zero_of_mem_reduce_bot a.1, finrank_bot] at this
    rw [finrank_inf_pp_eq_two_mul n]
    omega)
  have k : ∀ v ∈ project2 V, ad D.L ℝ y *ᵥ v = 0 := fun v a => z.le ⟨ad_mulVec_mem_of_generators n.2.2 v a, v, rfl⟩
  have c : U ≤ D.lieCenter V := t.2 _ (overflow_le_bucket_capacity D V y n).2.2.2.1.2.1 fun w a => mem_realSpan_centralizer_iff.2 fun v b => by
    have j := base_scale_input (L := D.L) y v (ad D.L ℝ y *ᵥ w)
    rw [ad_sq_on_pp_eq_neg t.1.1 a.2, k v b, ad_zero, zero_mulVec, zero_add, ad_mul_vec_antisymm v, mulVec_neg, k _ (ir _ (ad_mulVec_mem_of_generators t.1.2.2 w a.1) v b),
      mulVec_neg, neg_inj] at j
    exact j.symm
  refine .inl (le_bot_iff.1 fun v a => ?_)
  have := eq_zero_of_mem_and_center sp t.1 ((minLie D U y).2 t).2.1 (cast_mem_realSpan (le a)) (cast_mem_realSpan (mem_centralizer_iff2.2 fun x b => by
    rw [ad_mul_vec_antisymm, mem_centralizer_iff2.1 (c b) v a, neg_zero]))
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun this i)

theorem countable_exists_fullRank_uniformPowerComparison : {x | ∃ β : weights5 D.n D₁.n ℚ, β.rank = D₁.n ∧ UniformPowerComparison D₁ D ⊤ β x y}.Countable := by
  have : Countable (weights5 D.n D₁.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D₁.n → ℚ))
  rw [Set.setOf_exists]
  refine Set.countable_iUnion fun β => Set.Subsingleton.countable fun x a x' b => ?_
  have r := β.mulVecLin.finrank_range_add_finrank_ker
  rw [show finrank ℚ (LinearMap.range β.mulVecLin) = _ from a.1, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at r
  refine sub_eq_zero.1 (eq_zero_of_ad_eq_zero D₁.mem (ext_iff_mulVec.2 fun v => (ad_mulVec_mem_of_generators (W := ⊥) (fun z _ => ?_) v mem_realSpan_top).trans
    (zero_mulVec v).symm))
  rw [ad_sub, sub_mulVec, Submodule.mem_bot, sub_eq_zero]
  exact injective_realCast_of_ker r ((a.2.2.2 z trivial).2.symm.trans (b.2.2.2 z trivial).2)

theorem mul_eq_smul_one_of_reverse (hCombined3 : IntegralScalingHeightBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (m0 : FrobeniusNorm) (k : K) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (productCompatibility_holds : ProductCompatibility3) {T₁ : GaloisCorrespondence2 D₁} {T : GaloisCorrespondence2 D} (p : Pair T₁ T)
    {φ : weights5 D.n D₁.n ℤ} {y₁ σ u u₁} (progression2 : UniformPowerComparison D₁ D ⊤ (queryKey φ) y₁ y) (m₁ : T₁.GaloisCompatibleData σ y₁ y₁ u₁) (m : T.GaloisCompatibleData σ y y u) (N : ℕ)
    (hN : 0 < N) : sameValueAt N (u N * φ) (φ * u₁ N) := fun i j => by
  obtain ⟨E, e, P, hP, hE, co⟩ := p
  obtain ⟨G, inducedMap⟩ := (productCompatibility_holds D₁ D E e hP).1 ⊤ (queryKey φ)
  obtain ⟨b, b1, b2⟩ := integer_steps_of_galois_flat hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag co ((hE σ _ _ fun N => shiftedVertexProduct e (u₁ N) (u N)).2 ⟨_, _, _, _, _, _, m₁, m, rfl, rfl,
    fun _ _ => congr_refl2⟩) ((((productCompatibility_holds D₁ D E e hP).2.2 _ _ G inducedMap).2.2 _ _).2 progression2) N hN (prob e (Pi.single j 1) (φ *ᵥ Pi.single j 1))
    ((inducedMap _).2 ⟨matrixCentralizer (Pi.single j 1), trivial, by
      rw [← int_cast_mulVec_rat]
      exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [prob, matrixCentralizer]⟩)
  obtain ⟨x, -, hx⟩ := (inducedMap _).1 b1
  obtain rfl : matrixCentralizer (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [prob])
  have c : b (e (.inr i)) = (φ *ᵥ fun i => b (e (.inl i))) i := Int.cast_injective (α := ℚ) ((congrFun hx _).trans (by
    rw [← int_cast_mulVec_rat]; simp [prob, matrixCentralizer]))
  have d1 : (N : ℤ) ∣ (u N * φ) i j - b (e (.inr i)) := by
    simpa [shiftedVertexProduct, prob, mulVec, dotProduct, ← e.sum_comp, mul_apply, Pi.single_apply] using b2 (e (.inr i))
  have d2 : ∀ l, (N : ℤ) ∣ u₁ N l j - b (e (.inl l)) := fun l => by
    simpa [shiftedVertexProduct, prob, mulVec, dotProduct, ← e.sum_comp, Pi.single_apply] using b2 (e (.inl l))
  have d3 := dvd_sub d1 (Finset.dvd_sum (s := .univ) fun l _ => (d2 l).mul_left (φ i l))
  simp only [mul_sub, Finset.sum_sub_distrib, c, mulVec, dotProduct, sub_sub_sub_cancel_right] at d3
  exact d3

theorem kernel_bound_of_inputs (idealUnit : Siegel2.F.GaloisTransitivity) (hCombined3 : IntegralScalingHeightBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (sp : BoundedSymplecticDiagonalization) (m0 : FrobeniusNorm) (k : K) (hIgnore : MatrixTransportAxioms)
    (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (pc : hasSizeBound) (productCompatibility_holds : ProductCompatibility3) (inducedMap : PairedLeafTransport) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (S : Scheme2) : E.MinimalStratumDescent S := by
  intro D U y h
  have t := h.1.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := exists_sub_domain_embedding overflow_le_bucket_capacity sp t.1 ((minLie D U y).2 t).2.1
  have iq := ker_ratCast_eq_bot inj
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hAdCompat : ∀ x x', queryKey φ *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (queryKey φ *ᵥ x) *ᵥ queryKey φ *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, lieHom_cast hom, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ y *ᵥ realMatrix (queryKey φ) *ᵥ v = realMatrix (queryKey φ) *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [ad_sub, Matrix.sub_mul, sub_eq_zero, ← lieHom_cast hom] at z
    rw [realCast_intToRat, mulVec_mulVec, z, mulVec_mulVec]
  have hMapInj := Submodule.map_injective_of_injective (LinearMap.ker_eq_bot.1 iq)
  have hLa := eq_map_of_mem_iff la
  have progression2 : UniformPowerComparison D₁ D ⊤ (queryKey φ) D₁.y₀ y := by
    refine ⟨⟨⟨x0, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => hAdCompat x x', by
      rw [← realMatrix_mulVec_cast, e]⟩⟩
    refine (hMapInj ((hLa.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (Submodule.map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, hAdCompat x x'⟩
    · obtain ⟨c, d⟩ := c
      rw [hLa, map_real_span_mem] at c
      obtain ⟨v, -, rfl⟩ := c
      rw [← neg_mem_iff, ← ad_sq_on_pp_eq_neg t.1.1 d, mulVecLin_apply, e, e, map_real_span_mem]
      exact ⟨_, b ⟨mem_realSpan_top, _, rfl⟩, rfl⟩
  refine ⟨D₁, φ, ⟨fun a => h.1.2 (eq_bot_of_ad_kills t fun w c => ?_), fun V a => ?_⟩, ⟨(LinearMap.finrank_range_of_inj
    (f := φ.mulVecLin) inj).trans (finrank_fin_fun ℤ), hom⟩, la, z, fun k₀ hk => ?_⟩
  · rw [hLa, map_real_span_mem] at c
    obtain ⟨v, -, rfl⟩ := c
    rw [mulVecLin_apply, e, a, ad_zero, zero_mulVec, mulVec_zero]
  · refine (eq_bot_or_eq_of_minimal overflow_le_bucket_capacity energyBounds minLie sp h (V := V.map (queryKey φ).mulVecLin) ((Submodule.map_mono le_top).trans hLa.ge) ?_).imp
      (fun b => hMapInj (b.trans (Submodule.map_bot _).symm)) fun b => hMapInj (b.trans hLa)
    rintro x c _ ⟨v, d, rfl⟩
    obtain ⟨x, -, rfl⟩ := hLa.le c
    exact ⟨_, a x v d, hAdCompat x v⟩
  generalize S.C D₁ = C₁, S.C D = C at hk ⊢
  have hζ := (C₁.base 3 three_pos dvd_rfl).2
  have hkMid := hk.2.1
  have al : ∀ i j, IsAlgebraic ℚ (C₁.θ 3 D₁.y₀ i / C₁.θ 3 D₁.y₀ j) := fun i j => mem_algebraicNumbers_iff.1 (mem_of_isAlgebraic2 ((idealUnit _ countable_algebraic_numbers2).2.1 _
      (((countable_exists_fullRank_uniformPowerComparison (y := y)).image fun x => C₁.θ 3 x i / C₁.θ 3 x j).mono (by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (zilber_pink_of_orthogonal_to_both D C k₀ y hk).2.1 σ fun a b => s a (mem_algebraicNumbers_iff.2
      (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨a, b⟩ : k₀))))
    obtain ⟨a1, a2⟩ := C₁.ex 3 σ three_pos dvd_rfl (s _ (mem_algebraicNumbers_iff.2 hζ))
    obtain ⟨x, u₁, m₁, c⟩ := a1 _ x0
    obtain ⟨U', β, b1, -, b2, ⟨d, A, B, d0, hACondition, hBCondition, hRelation⟩, -⟩ := inducedMap D₁ D (correspondenceOfDatum C₁) (correspondenceOfDatum C) σ ⊤ _ _ x u₁ y y u (pc _ _ _ _) progression2 m₁ m
    obtain rfl := Submodule.eq_top_of_finrank_eq (b2.trans (finrank_top ℚ _))
    obtain ⟨_, w₁, -⟩ := (m0 D₁ (correspondenceOfDatum C₁) σ _ x u₁ m₁).1
    obtain ⟨_, w, -⟩ := (m0 D (correspondenceOfDatum C) σ y y u m).1
    refine ⟨x, ⟨β, ((hIgnore D₁ D _ _ _ _ _ w₁ w).1 β ⟨d, A, B, d0, hACondition, hBCondition, fun N p i j => ?_⟩).1.trans
      ((LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 iq)).trans (finrank_fin_fun ℚ)), b1⟩,
      (ratio_eq_of_proportional2 (a2 _ _ _ m₁ c).2.2 i j).trans (map_div₀ σ _ _).symm⟩
    have := hRelation N p (Pi.single j 1) trivial i
    rwa [mulVec_single_one] at this))))
  let s : Set ℂ := insert (C₁.ζ 3) (Set.range fun p : _ × _ => C₁.θ 3 D₁.y₀ p.1 / C₁.θ 3 D₁.y₀ p.2)
  have : Finite s := ((Set.finite_range _).insert _).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := s) (by
    rintro _ (rfl | ⟨p, rfl⟩)
    exacts [hζ.isIntegral, (al _ _).isIntegral])
  have b : ∀ x ∈ s, x ∈ k₀ ⊔ IntermediateField.adjoin ℚ s := fun x a =>
    le_sup_right (a := k₀) (IntermediateField.subset_adjoin ℚ s a)
  exact ⟨k₀ ⊔ IntermediateField.adjoin ℚ s, le_sup_left, ⟨x0, inferInstance, b _ (.inl rfl), fun i j => b _ (.inr ⟨(i, j), rfl⟩)⟩,
    fun σ u u₁ _ m m₁ => mul_eq_smul_one_of_reverse hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag productCompatibility_holds (pc _ _ C₁ C) progression2 m₁ m⟩

end PureShimura2.Top.KernelBound
