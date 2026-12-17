/- Reading edition
Uses valuation subrings, residue maps and minimal polynomial degree bounds to transfer
general type from specialized parameters back to the original field extension.
-/

import P.AdditionalResults.U.UniformBoundsDeductionPipeline
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.V.ValuationSpecializationOfPoints
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.GeneralTypeSpecializationAndCovers.Y
open MvPolynomial Set IntermediateField GT UniformBounds2

theorem lift' {k L S ι : Type} [Field k] [Field L] [Field S] [Algebra k L] [Algebra k S] (x : ι → L) (top : adjoin k (range x) = ⊤) (w : ι → S)
    (h : ∀ P : MvPolynomial ι k, aeval w P = 0 ↔ aeval x P = 0) : ∃ g : L →ₐ[k] S, ∀ m, g (x m) = w m := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let f : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (range x) := (aeval x).codRestrict _ fun P => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  have hf : Function.Surjective f := fun ⟨a, m⟩ => by
    rw [Algebra.adjoin_range_eq_range_aeval] at m
    obtain ⟨P, rfl⟩ := m
    exact ⟨P, rfl⟩
  have ap := AlgHom.liftOfSurjective_apply f hf (aeval w) fun P m => (h P).2 (congrArg Subtype.val m)
  have inj : Function.Injective (AlgHom.liftOfSurjective f hf (aeval w) fun P m => (h P).2 (congrArg Subtype.val m)) :=
    (injective_iff_map_eq_zero _).2 fun a z => by
      obtain ⟨P, rfl⟩ := hf a
      exact Subtype.ext ((h P).1 (ap P ▸ z))
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let j : adjoin k (range x) →ₐ[k] S := IsFractionRing.liftAlgHom inj
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have hj : ∀ m, j ⟨x m, subset_adjoin k _ ⟨m, rfl⟩⟩ = w m := fun m => by
    have e : (⟨x m, subset_adjoin k _ ⟨m, rfl⟩⟩ : adjoin k (range x)) = algebraMap (Algebra.adjoin k (range x)) _ (f (X m)) := Subtype.ext (aeval_X x m).symm
    rw [e, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact (ap _).trans (aeval_X _ _)
  exact ⟨j.comp ((IntermediateField.equivOfEq top.symm).toAlgHom.comp IntermediateField.topEquiv.symm.toAlgHom), fun m => hj m⟩

theorem hgIntegrable {L : Type} [Field L] {O : ValuationSubring L} (f : Polynomial L) (n : ℕ) (hn : f.natDegree ≤ n) (hc : ∀ i, f.coeff i ∈ O) (h1 : O.valuation (f.coeff n) = 1) {z : L}
    (hz : f.eval z = 0) : z ∈ O := by
  by_contra nz
  have z0 : z ≠ 0 := fun e => nz (e ▸ O.zero_mem)
  have v : O.valuation z⁻¹ < 1 := by
    rw [map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 z0))]
    exact not_le.1 fun l => nz ((O.valuation_le_one_iff _).1 l)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hn), Finset.sum_range_succ] at hz
  have e : f.coeff n = -∑ i ∈ Finset.range n, f.coeff i * z⁻¹ ^ (n - i) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    have := congrArg (· * z⁻¹ ^ n) hz
    simp only [zero_mul, add_mul, Finset.sum_mul] at this
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ z0, one_pow, mul_one] at this
    rw [← this]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
    have l := (Finset.mem_range.1 hi).le
    rw [mul_assoc, ← Nat.sub_add_cancel l, pow_add z⁻¹, Nat.add_sub_cancel, mul_left_comm (z ^ i), mul_comm (z ^ i), ← mul_pow, inv_mul_cancel₀ z0, one_pow, mul_one]
  refine (lt_irrefl (1 : O.ValueGroup)) ?_
  rw [e, Valuation.map_neg] at h1
  refine h1.symm.trans_lt (Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_)
  rw [mul_comm]
  refine ValuationSpecialization.small ?_ (hc i)
  rw [map_pow]
  exact pow_lt_one₀ zero_le' v (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi))

theorem general_type_of_algebraic_base_change (sub : GeneralTypeStableUnderBaseChange) (down2 : GeneralTypeDescends) {k F' L' S N π : Type} [Field k] [CharZero k] [Field F'] [Field L'] [Field S] [Field N] [Algebra k F'] [Algebra F' L'] [Algebra k L']
    [IsScalarTower k F' L'] [Algebra k S] [Algebra N S] (p : π → F') (hAdjoinRangeTop : adjoin k (range p) = ⊤) (g : L' →ₐ[k] S) (hk : ∀ c : k, IsAlgebraic N (algebraMap k S c))
    (hp : ∀ l, IsAlgebraic N (g (algebraMap F' L' (p l)))) (fg : FinitelyGeneratedExtension N S) (al : Algebra.IsAlgebraic (adjoin N (range g)) S) (gt : GeneralType2 F' L') : GeneralType2 N S := by
  have := charZero_of_algebra k F'
  have := charZero_of_algebra k S
  have : CharZero N := ((algebraMap N S).charZero_iff (algebraMap N S).injective).2 inferInstance
  letI : Algebra F' S := (g.toRingHom.comp (algebraMap F' L')).toAlgebra
  let g' : L' →ₐ[F'] S := { g.toRingHom with commutes' := fun _ => rfl }
  let M : IntermediateField F' S := adjoin F' (range (algebraMap N S))
  letI : Algebra N M := ((algebraMap N S).codRestrict M fun c => subset_adjoin F' _ ⟨c, rfl⟩).toAlgebra
  haveI : IsScalarTower N M S := .of_algebraMap_eq fun _ => rfl
  have le : M.toSubfield ≤ (algebraicClosure N S).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.2 (union_subset ?_ (range_subset_iff.2 fun c => (algebraicClosure N S).algebraMap_mem c))
    have : (adjoin k (range p)).toSubfield ≤ (algebraicClosure N S).toSubfield.comap (algebraMap F' S) := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 (union_subset (range_subset_iff.2 fun c => mem_algebraicClosure_iff.2 ?_) (range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (hp l)))
      have e : algebraMap F' S (algebraMap k F' c) = algebraMap k S c := (congrArg g (IsScalarTower.algebraMap_apply k F' L' c).symm).trans (g.commutes c)
      exact e ▸ hk c
    exact range_subset_iff.2 fun c => this (hAdjoinRangeTop ▸ mem_top : c ∈ adjoin k (range p))
  have hAlgebraic : Algebra.IsAlgebraic N M := ⟨fun x => (isAlgebraic_algebraMap_iff (A := S) (algebraMap M S).injective).1 (mem_algebraicClosure_iff.1 (le x.2))⟩
  have a1 : GeneralType2 M S := sub F' M S L' g' gt (ValuationSpecialization.fg_top_over_intermediate_base fg) ⟨fun x => ValuationSpecialization.up (A := adjoin N (range g)) (adjoin M (range g')) (fun a =>
    (adjoin_le_iff (T := (adjoin M (range g')).restrictScalars N)).2 (fun y hy => subset_adjoin M _ hy) a.2) (al.isAlgebraic x)⟩
  refine down2 N M S S (AlgHom.id N S) fg ⟨top_unique fun x _ => subset_adjoin M _ ⟨x, rfl⟩, ?_⟩ a1
  have z : Algebra.trdeg N M = 0 := by
    first
    | exact Algebra.trdeg_eq_zero_iff.2 hAlgebraic
    | exact trdeg_eq_zero_iff.2 hAlgebraic
    | exact Algebra.trdeg_eq_zero
    | exact trdeg_eq_zero
  rw [← trdeg_add_eq N M (A := S), z, zero_add]
end UniformPoints2.GeneralTypeSpecializationAndCovers.Y
end

noncomputable section
namespace UniformPoints2.GeneralTypeSpecializationAndCovers.Y
open MvPolynomial Set IntermediateField UniformBounds2

theorem exists_specialization_subalgebra {k F F' π : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Finite π] (k₂ : IntermediateField k F) (η : π → F) (p : π → F')
    (h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0)
    (h2 : ∀ c ∈ k₂, ∃ r s : MvPolynomial π k, aeval p s ≠ 0 ∧ c * aeval η s = aeval η r)
    (ne : ∃ P : MvPolynomial π k, aeval p P = 0 ∧ aeval η P ≠ 0) :
    ∃ (A : Subalgebra k₂ F) (a : F), A.FG ∧ a ∈ A ∧ a ≠ 0 ∧ a⁻¹ ∉ A ∧ ∀ O : ValuationSubring F, (A : Set F) ⊆ O → O.valuation a < 1 →
      (∀ l, η l ∈ O) ∧ ∀ P : MvPolynomial π k, aeval p P = 0 → O.valuation (aeval η P) < 1 := by
  classical
  have hAevalMap : ∀ P : MvPolynomial π k, aeval (algebraMap F' (AlgebraicClosure F') ∘ p) P = algebraMap F' (AlgebraicClosure F') (aeval p P) := fun P => aeval_algebraMap_apply _ _ _
  have H := fun P m => (hAevalMap P).trans (by rw [h0 P (congrArg Subtype.val (m : (aeval η : _ →ₐ[k] F).rangeRestrict P = 0)), map_zero])
  obtain ⟨V, l, φ, e, z⟩ := BoundContext.exists_valuationSubring_extending_hom (aeval η : _ →ₐ[k] F).range.toSubring
    (AlgHom.liftOfSurjective _ (AlgHom.rangeRestrict_surjective _) (aeval (algebraMap F' (AlgebraicClosure F') ∘ p)) H).toRingHom
  have hAevalMem : ∀ P : MvPolynomial π k, aeval η P ∈ V := fun P => l (⟨P, rfl⟩ : aeval η P ∈ (aeval η : _ →ₐ[k] F).range)
  have key : ∀ P : MvPolynomial π k, φ ⟨aeval η P, hAevalMem P⟩ = algebraMap F' (AlgebraicClosure F') (aeval p P) := fun P =>
    (e ((aeval η : _ →ₐ[k] F).rangeRestrict P)).trans ((AlgHom.liftOfSurjective_apply _ _ _ H P).trans (hAevalMap P))
  have s1 : ∀ P : MvPolynomial π k, aeval p P = 0 → V.valuation (aeval η P) < 1 := fun P q => (z ⟨_, hAevalMem P⟩).1 ((key P).trans (by rw [q, map_zero]))
  have s2 : ∀ P : MvPolynomial π k, aeval p P ≠ 0 → V.valuation (aeval η P) = 1 := fun P q => le_antisymm ((V.valuation_le_one_iff _).2 (hAevalMem P))
    (not_lt.1 fun lt => q ((map_eq_zero (algebraMap F' (AlgebraicClosure F'))).1 ((key P).symm.trans ((z ⟨_, hAevalMem P⟩).2 lt))))
  have hKTwoSub : ∀ c ∈ k₂, c ∈ V := fun c hc => by
    obtain ⟨r, s, s0, q⟩ := h2 c hc
    have := congrArg V.valuation q
    rw [map_mul, s2 s s0, mul_one] at this
    exact (V.valuation_le_one_iff _).1 (this.trans_le ((V.valuation_le_one_iff _).2 (hAevalMem r)))
  obtain ⟨G, hG⟩ : (RingHom.ker (aeval p : MvPolynomial π k →ₐ[k] F')).FG := IsNoetherian.noetherian _
  have mG : ∀ g ∈ G, aeval p g = 0 := fun g hg => RingHom.mem_ker.1 (hG.le (Ideal.subset_span hg))
  obtain ⟨g₁, m₁, n₁⟩ : ∃ g ∈ G, aeval η g ≠ 0 := by
    by_contra no
    push_neg at no
    obtain ⟨P, q, n⟩ := ne
    have : Ideal.span (G : Set (MvPolynomial π k)) ≤ RingHom.ker (aeval η : MvPolynomial π k →ₐ[k] F) := Ideal.span_le.2 fun g hg => RingHom.mem_ker.2 (no g hg)
    exact n (RingHom.mem_ker.1 (this (hG.ge (RingHom.mem_ker.2 q))))
  obtain ⟨g₀, m₀, hMax⟩ := G.exists_max_image (fun g => V.valuation (aeval η g)) ⟨g₁, m₁⟩
  have pa := (zero_lt_iff.2 ((Valuation.ne_zero_iff V.valuation).2 n₁)).trans_le (hMax g₁ m₁)
  have a0 := (Valuation.ne_zero_iff _).1 pa.ne'
  have hValGZero := s1 g₀ (mG g₀ m₀)
  have hAuxGZero := hAevalMem g₀
  generalize aeval η g₀ = a at hMax pa a0 hValGZero hAuxGZero
  have RegularZeroBounds : ∀ x ∈ Algebra.adjoin k₂ (range η ∪ insert a ((fun g => aeval η g / a) '' (G : Set (MvPolynomial π k)))), x ∈ V := fun x u => by
    refine Algebra.adjoin_induction ?_ (fun x => hKTwoSub x x.2) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) u
    rintro _ (⟨i, rfl⟩ | rfl | ⟨g, hg, rfl⟩)
    · simpa using hAevalMem (X i)
    · exact hAuxGZero
    · rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ pa]; exact hMax g hg
  refine ⟨Algebra.adjoin k₂ (range η ∪ insert a ((fun g => aeval η g / a) '' (G : Set (MvPolynomial π k)))), a,
    Subalgebra.fg_def.2 ⟨_, (finite_range η).union ((G.finite_toSet.image _).insert a), rfl⟩, Algebra.subset_adjoin (.inr (mem_insert _ _)), a0,
    fun u => hValGZero.ne (ValuationSpecialization.valuation_eq_one_of_mem_inv_mem8 a0 hAuxGZero (RegularZeroBounds _ u)), fun O hO s' => ?_⟩
  · have hη : ∀ i, η i ∈ O := fun i => hO (Algebra.subset_adjoin (.inl ⟨i, rfl⟩))
    have hk : ∀ c : k, algebraMap k F c ∈ O := fun c => by
      rw [IsScalarTower.algebraMap_apply k k₂ F]
      exact hO (Subalgebra.algebraMap_mem _ _)
    refine ⟨hη, fun P q => ?_⟩
    have hPSpan : P ∈ Submodule.span (MvPolynomial π k) (G : Set (MvPolynomial π k)) := hG.ge (RingHom.mem_ker.2 q)
    refine Submodule.span_induction (p := fun P _ => O.valuation (aeval η P) < 1) (fun g hg => ?_) (by simp) (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) hPSpan
    · have := ValuationSpecialization.small s' (hO (Algebra.subset_adjoin (.inr (mem_insert_of_mem _ ⟨g, hg, rfl⟩))))
      rwa [mul_div_cancel₀ _ a0] at this
    · rw [map_add]; exact Valuation.map_add_lt _ hx hy
    · rw [smul_eq_mul, map_mul, mul_comm]; exact ValuationSpecialization.small hx (ValuationSpecialization.aeval_mem7 hk hη c)
end UniformPoints2.GeneralTypeSpecializationAndCovers.Y
end

noncomputable section
namespace UniformPoints2.GeneralTypeSpecializationAndCovers.Y
open MvPolynomial Set IntermediateField UniformBounds2

section ev
variable {A B L ν : Type} [CommRing A] [Field B] [Field L] [Algebra B L]
theorem aeval_option_eq_eval_option_equiv_left {k : Type} [Field k] [Algebra k L] (ζ : ν → L) (θ : L) (Q : MvPolynomial (Option ν) k) :
    aeval (fun o : Option ν => o.elim θ ζ) Q = (optionEquivLeft k ν Q).eval₂ (aeval ζ : MvPolynomial ν k →ₐ[k] L).toRingHom θ := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, aeval_X]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
theorem eval_option_equiv_left_map (c : A →+* B) (y : ν → L) (θ : L) (R : MvPolynomial (Option ν) A) :
    (optionEquivLeft A ν R).eval₂ ((aeval y : MvPolynomial ν B →ₐ[B] L).toRingHom.comp (map c)) θ = aeval (fun o : Option ν => o.elim θ y) (map c R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.eval₂_mul, hp, map_X, aeval_X]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
theorem option_equiv_left_map (c : A →+* B) (R : MvPolynomial (Option ν) A) : (optionEquivLeft A ν R).map (map c) = optionEquivLeft B ν (map c R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, map_add, map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.map_mul, hp, map_X]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
end ev

variable {k F L F' L' σ π : Type} [Field k] [Field F] [Field L] [Field F'] [Field L'] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
  [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] {O : ValuationSubring L}

theorem gauss_sum_eval_lt_one_iff {y : σ → L} {η : π → F} {y' : σ → L'} {p : π → F'}
    (G : ∀ P : MvPolynomial σ F, O.valuation (aeval y P) = P.support.sup fun α => O.valuation (algebraMap F L (P.coeff α))) (hIndepPrime : AlgebraicIndependent F' y')
    (d : ∀ P : MvPolynomial π k, O.valuation (algebraMap F L (aeval η P)) < 1 ↔ aeval p P = 0) (b : MvPolynomial (σ ⊕ π) k) :
    O.valuation (aeval (Sum.elim y (algebraMap F L ∘ η)) b) < 1 ↔ aeval (Sum.elim y' (algebraMap F' L' ∘ p)) b = 0 := by
  rw [ValuationSpecialization.aeval_sum_elim_eq_aeval_map, ValuationSpecialization.aeval_sum_elim_eq_aeval_map, G]
  generalize sumAlgEquiv k σ π b = B
  have e1 : aeval y' (map (aeval p : _ →ₐ[k] F').toRingHom B) = 0 ↔ ∀ α, aeval p (B.coeff α) = 0 :=
    ⟨fun h α => (coeff_map (aeval p : _ →ₐ[k] F').toRingHom B α).symm.trans (congrArg (·.coeff α) (algebraicIndependent_iff.1 hIndepPrime _ h)), fun h => by
      rw [show map (aeval p : _ →ₐ[k] F').toRingHom B = 0 from MvPolynomial.ext _ _ fun α => by rw [coeff_map]; exact h α, map_zero]⟩
  rw [e1]
  refine ⟨fun h α => (d _).1 ?_, fun h => Finset.sup_induction (p := (· < 1)) (lt_of_le_of_lt bot_le zero_lt_one) (fun _ a _ b => max_lt a b) fun α _ => ?_⟩
  · by_cases m : α ∈ (map (aeval η : _ →ₐ[k] F).toRingHom B).support
    · have : O.valuation (algebraMap F L ((map (aeval η : _ →ₐ[k] F).toRingHom B).coeff α)) < 1 :=
        (Finset.le_sup (f := fun α => O.valuation (algebraMap F L ((map (aeval η : _ →ₐ[k] F).toRingHom B).coeff α))) m).trans_lt h
      rwa [coeff_map] at this
    · have := notMem_support_iff.1 m
      rw [coeff_map] at this
      rw [show aeval η (B.coeff α) = 0 from this, map_zero, map_zero]
      exact zero_lt_one
  · rw [coeff_map]
    exact (d _).2 (h α)

theorem valuation_lt_one_of_eval_eq_zero {ν : Type} (hk : ∀ c : k, algebraMap k L c ∈ O) {ζ : ν → L} {ζ' : ν → L'} (hζ : ∀ i, ζ i ∈ O) (LE : ∀ b : MvPolynomial ν k, O.valuation (aeval ζ b) < 1 ↔ aeval ζ' b = 0)
    {θ : L} {θ' : L'} (R : Polynomial (MvPolynomial ν k)) {e : ℕ} (hd : R.natDegree ≤ e) (hRoot43 : R.eval₂ (aeval ζ : _ →ₐ[k] L).toRingHom θ = 0)
    (hEvalZero89 : R.eval₂ (aeval ζ' : _ →ₐ[k] L').toRingHom θ' = 0) (hMapNe8 : R.map (aeval ζ' : _ →ₐ[k] L').toRingHom ≠ 0)
    (hMinDegree2 : ∀ f : Polynomial L', f ≠ 0 → (∀ i, f.coeff i ∈ adjoin k (range ζ')) → f.eval θ' = 0 → e ≤ f.natDegree) :
    θ ∈ O ∧ ∀ Q : Polynomial (MvPolynomial ν k), Q.eval₂ (aeval ζ' : _ →ₐ[k] L').toRingHom θ' = 0 → O.valuation (Q.eval₂ (aeval ζ : _ →ₐ[k] L).toRingHom θ) < 1 := by
  have hAevalAdjoin : ∀ b : MvPolynomial ν k, aeval ζ' b ∈ adjoin k (range ζ') := fun b => by
    have : (aeval ζ' : _ →ₐ[k] L').range ≤ (adjoin k (range ζ')).toSubalgebra := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact Algebra.adjoin_le (subset_adjoin k _)
    exact this ⟨b, rfl⟩
  have de : (R.map (aeval ζ' : _ →ₐ[k] L').toRingHom).natDegree = e :=
    le_antisymm (Polynomial.natDegree_map_le.trans hd) (hMinDegree2 _ hMapNe8 (fun i => by rw [Polynomial.coeff_map]; exact hAevalAdjoin _) (by rw [Polynomial.eval_map]; exact hEvalZero89))
  have ce : aeval ζ' (R.coeff e) ≠ 0 := fun z => hMapNe8 (Polynomial.leadingCoeff_eq_zero.1 (by rw [Polynomial.leadingCoeff, de, Polynomial.coeff_map]; exact z))
  have hθ : θ ∈ O := hgIntegrable (R.map (aeval ζ : _ →ₐ[k] L).toRingHom) e (Polynomial.natDegree_map_le.trans hd) (fun i => by rw [Polynomial.coeff_map]; exact ValuationSpecialization.aeval_mem7 hk hζ _)
    (by rw [Polynomial.coeff_map]; exact le_antisymm ((O.valuation_le_one_iff _).2 (ValuationSpecialization.aeval_mem7 hk hζ _)) (not_lt.1 fun l => ce ((LE _).1 l))) (by rw [Polynomial.eval_map]; exact hRoot43)
  refine ⟨hθ, fun Q q0 => ?_⟩
  obtain ⟨S, _, _, φ, -, -, hc, ev⟩ := ValuationSpecialization.exists_residue_map2 (σ := ν) hk
  have hc' : ∀ c : k, φ ⟨algebraMap k L c, hk c⟩ = algebraMap k S c := fun c => (hc c).elim fun _ h => h
  let zetaAdj : ν → adjoin k (range ζ') := fun i => ⟨ζ' i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have c'' : ∀ b : MvPolynomial ν k, ((aeval zetaAdj b : adjoin k (range ζ')) : L') = aeval ζ' b := fun b => (aeval_algebraMap_apply L' zetaAdj b).symm
  obtain ⟨g, hg⟩ := lift' zetaAdj (ValuationSpecialization.gen ζ') (fun m => φ ⟨ζ m, hζ m⟩) fun P => (ev ζ hζ P).trans ((LE P).trans
    ⟨fun h => Subtype.ext ((c'' P).trans h), fun h => (c'' P).symm.trans (congrArg Subtype.val h)⟩)
  have gc : g.toRingHom.comp (aeval zetaAdj : _ →ₐ[k] adjoin k (range ζ')).toRingHom = (aeval fun m => φ ⟨ζ m, hζ m⟩ : MvPolynomial ν k →ₐ[k] S).toRingHom :=
    congrArg AlgHom.toRingHom (MvPolynomial.algHom_ext (f := g.comp (aeval zetaAdj)) (g := aeval fun m => φ ⟨ζ m, hζ m⟩) fun i => by simp [hg])
  let ψ : MvPolynomial ν k →+* O := (aeval ζ : _ →ₐ[k] L).toRingHom.codRestrict O (ValuationSpecialization.aeval_mem7 hk hζ)
  have pc : φ.comp ψ = (aeval fun m => φ ⟨ζ m, hζ m⟩ : MvPolynomial ν k →ₐ[k] S).toRingHom := RingHom.ext fun b => (ValuationSpecialization.reverse2 hk φ hc' ζ hζ b).symm
  have co : ∀ T : Polynomial (MvPolynomial ν k), ((T.eval₂ ψ ⟨θ, hθ⟩ : O) : L) = T.eval₂ (aeval ζ : _ →ₐ[k] L).toRingHom θ := fun T =>
    (Polynomial.hom_eval₂ T ψ O.subtype ⟨θ, hθ⟩).trans (congrArg (fun h => T.eval₂ h θ) (RingHom.ext fun _ => rfl))
  have hPhiEval : ∀ T : Polynomial (MvPolynomial ν k), φ (T.eval₂ ψ ⟨θ, hθ⟩) = (T.map (aeval zetaAdj : _ →ₐ[k] adjoin k (range ζ')).toRingHom).eval₂ g.toRingHom (φ ⟨θ, hθ⟩) := fun T => by
    rw [Polynomial.hom_eval₂, pc, Polynomial.eval₂_map, gc]
  have up : ∀ T : Polynomial (MvPolynomial ν k), (T.map (aeval zetaAdj : _ →ₐ[k] adjoin k (range ζ')).toRingHom).eval₂ (algebraMap (adjoin k (range ζ')) L') θ' = T.eval₂ (aeval ζ' : _ →ₐ[k] L').toRingHom θ' := fun T => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun h => T.eval₂ h θ') (RingHom.ext c'')
  obtain ⟨q', hq⟩ : ∃ q', q' = Q.map (aeval zetaAdj : _ →ₐ[k] adjoin k (range ζ')).toRingHom := ⟨_, rfl⟩
  obtain ⟨r', hr⟩ : ∃ r', r' = R.map (aeval zetaAdj : _ →ₐ[k] adjoin k (range ζ')).toRingHom := ⟨_, rfl⟩
  have hrPrimeNe : r' ≠ 0 := fun z => hMapNe8 (by
    have : R.map (aeval ζ' : _ →ₐ[k] L').toRingHom = r'.map (algebraMap (adjoin k (range ζ')) L') := by
      rw [hr, Polynomial.map_map]
      exact congrArg (fun h => R.map h) (RingHom.ext fun b => (c'' b).symm)
    rw [this, z, Polynomial.map_zero])
  have rr : r'.eval₂ (algebraMap (adjoin k (range ζ')) L') θ' = 0 := hr ▸ (up R).trans hEvalZero89
  have qq : q'.eval₂ (algebraMap (adjoin k (range ζ')) L') θ' = 0 := hq ▸ (up Q).trans q0
  have hDegNe : r'.natDegree ≠ 0 := fun z => by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero z
    have h0 : algebraMap (adjoin k (range ζ')) L' (r'.coeff 0) = 0 := by
      have := rr
      rw [hC, Polynomial.eval₂_C] at this
      simpa using this
    exact hrPrimeNe (by rw [hC, (map_eq_zero _).1 h0, map_zero])
  have hDivMod := EuclideanDomain.div_add_mod q' r'
  have cm : (q' % r').eval₂ (algebraMap (adjoin k (range ζ')) L') θ' = 0 := by
    have := congrArg (Polynomial.eval₂ (algebraMap (adjoin k (range ζ')) L') θ') hDivMod
    rwa [Polynomial.eval₂_add, Polynomial.eval₂_mul, rr, zero_mul, zero_add, qq] at this
  have c0 : q' % r' = 0 := by
    by_contra n
    have h1 := hMinDegree2 ((q' % r').map (algebraMap (adjoin k (range ζ')) L')) (Polynomial.map_ne_zero n) (fun i => by rw [Polynomial.coeff_map]; exact Subtype.mem _)
      (by rw [Polynomial.eval_map]; exact cm)
    rw [Polynomial.natDegree_map] at h1
    have h2 := Polynomial.natDegree_mod_lt q' hDegNe
    have h3 : r'.natDegree ≤ e := hr ▸ Polynomial.natDegree_map_le.trans hd
    omega
  rw [c0, add_zero] at hDivMod
  have hREval : R.eval₂ ψ ⟨θ, hθ⟩ = 0 := Subtype.ext ((co R).trans hRoot43)
  have z0 : φ (Q.eval₂ ψ ⟨θ, hθ⟩) = 0 := by
    have a := hPhiEval R
    rw [hREval, map_zero, ← hr] at a
    rw [hPhiEval Q, ← hq, ← hDivMod, Polynomial.eval₂_mul, ← a, zero_mul]
  rw [← co Q]
  exact (ValuationSubring.valuation_lt_one_iff O _).1 ((IsLocalRing.mem_maximalIdeal _).2 fun u => (u.map φ).ne_zero z0)
end UniformPoints2.GeneralTypeSpecializationAndCovers.Y
end

noncomputable section
namespace UniformPoints2.GeneralTypeSpecializationAndCovers.Y
open MvPolynomial Set IntermediateField UniformBounds2

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] in
theorem is_basis_of_dependent_option {v : Option σ → K} (top : adjoin k (range v) = ⊤) (a : AlgebraicIndependent k (v ∘ some)) (n : ¬ AlgebraicIndependent k v) : IsTranscendenceBasis k (v ∘ some) := by
  have e : (fun o : Option σ => o.elim (v none) (v ∘ some)) = v := _root_.funext fun o => by cases o <;> rfl
  have l : adjoin k (range v) ≤ (algebraicClosure (adjoin k (range (v ∘ some))) K).restrictScalars k := adjoin_le_iff.2 (range_subset_iff.2 fun o => by
    cases o with
    | none => exact mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (not_not.1 fun q => n (e ▸ AlgebraicIndependent.option_iff.2 ⟨a, q⟩)))
    | some s => exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, subset_adjoin _ _ ⟨s, rfl⟩⟩ : adjoin k (range (v ∘ some)))))
  exact a.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun x => mem_algebraicClosure_iff.1 (l (top.ge mem_top))⟩)

section
variable {k F L σ π : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
def hat (R : MvPolynomial (Option σ) (MvPolynomial π k)) : Polynomial (MvPolynomial (σ ⊕ π) k) := (optionEquivLeft (MvPolynomial π k) σ R).map (sumAlgEquiv k σ π).symm.toRingHom
theorem nat_degree_hat_le (R : MvPolynomial (Option σ) (MvPolynomial π k)) : (hat R).natDegree ≤ R.degreeOf none := Polynomial.natDegree_map_le.trans (natDegree_optionEquivLeft _ R).le
theorem aeval_comp_sum_alg_equiv_symm (y : σ → L) (η : π → F) : (aeval (Sum.elim y (algebraMap F L ∘ η)) : _ →ₐ[k] L).toRingHom.comp (sumAlgEquiv k σ π).symm.toRingHom =
    (aeval y : MvPolynomial σ F →ₐ[F] L).toRingHom.comp (map (aeval η : _ →ₐ[k] F).toRingHom) := RingHom.ext fun B => by
  have := ValuationSpecialization.aeval_sum_elim_eq_aeval_map y η ((sumAlgEquiv k σ π).symm B)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this
theorem eval_hat_eq_aeval (w : Option σ → L) (η : π → F) (R : MvPolynomial (Option σ) (MvPolynomial π k)) :
    (hat R).eval₂ (aeval (Sum.elim (w ∘ some) (algebraMap F L ∘ η)) : _ →ₐ[k] L).toRingHom (w none) = aeval w (map (aeval η : _ →ₐ[k] F).toRingHom R) := by
  have e : (fun o : Option σ => o.elim (w none) (w ∘ some)) = w := _root_.funext fun o => by cases o <;> rfl
  rw [hat, Polynomial.eval₂_map, aeval_comp_sum_alg_equiv_symm, eval_option_equiv_left_map, e]
theorem map_hat_ne_zero_of_independent {y : σ → L} (hIndep93 : AlgebraicIndependent F y) (η : π → F) {R : MvPolynomial (Option σ) (MvPolynomial π k)} (n : map (aeval η : _ →ₐ[k] F).toRingHom R ≠ 0) :
    (hat R).map (aeval (Sum.elim y (algebraMap F L ∘ η)) : _ →ₐ[k] L).toRingHom ≠ 0 := fun z => by
  rw [hat, Polynomial.map_map, aeval_comp_sum_alg_equiv_symm, ← Polynomial.map_map, option_equiv_left_map] at z
  exact n ((map_eq_zero_iff _ (optionEquivLeft F σ).injective).1 (Polynomial.map_injective _ (algebraicIndependent_iff_injective_aeval.1 hIndep93) (z.trans (Polynomial.map_zero _).symm)))
theorem adjoin_eq_top_of_tower_generators {ι : Type} {p : π → F} {w : ι → L} (hpTop : adjoin k (range p) = ⊤) (isScalarTower_intermediateField : adjoin F (range w) = ⊤) {X : Set L} (hp : ∀ l, algebraMap F L (p l) ∈ X) (hw : ∀ o, w o ∈ X) : adjoin k X = ⊤ := by
  have a : ∀ c, algebraMap F L c ∈ adjoin k X := fun c => by
    have : adjoin k (range p) ≤ (adjoin k X).comap (IsScalarTower.toAlgHom k F L) := adjoin_le_iff.2 (range_subset_iff.2 fun i => subset_adjoin k X (hp i))
    exact this (x := c) (hpTop ▸ mem_top)
  have b : (adjoin F (range w)).toSubfield ≤ (adjoin k X).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    exact Subfield.closure_le.2 (union_subset (range_subset_iff.2 a) (range_subset_iff.2 fun o => subset_adjoin k X (hw o)))
  exact top_unique fun x _ => b (isScalarTower_intermediateField ▸ mem_top : x ∈ adjoin F (range w))
end

theorem minpoly_degree_le_of_relation {k F' L' σ π : Type} [Field k] [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] (w' : Option σ → L') (p : π → F') (f : Polynomial L') (hfNe37 : f ≠ 0)
    (h : ∀ i, f.coeff i ∈ adjoin k (range (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p)))) (z : f.eval (w' none) = 0) :
    (minpoly (adjoin F' (range (w' ∘ some))) (w' none)).natDegree ≤ f.natDegree := by
  have le : adjoin k (range (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p))) ≤ (adjoin F' (range (w' ∘ some))).restrictScalars k := adjoin_le_iff.2 (by
    rintro _ ⟨s | l, rfl⟩
    exacts [subset_adjoin F' _ ⟨s, rfl⟩, (adjoin F' (range (w' ∘ some))).algebraMap_mem _])
  obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap (adjoin F' (range (w' ∘ some))) L') f).2 fun n => ⟨(⟨f.coeff n, le (h n)⟩ : adjoin F' (range (w' ∘ some))), rfl⟩)
  have hGNe : g ≠ 0 := fun e => hfNe37 (by rw [← hg, e, Polynomial.map_zero])
  have ga : Polynomial.aeval (w' none) g = 0 := by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, z]
  rw [← hg, Polynomial.natDegree_map]
  exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hGNe ga)

theorem local_hom_eq_zero_iff_valuation_lt_one {L S : Type} [Field L] [Field S] {O : ValuationSubring L} (φ : O →+* S) (lo : IsLocalHom φ) (x : O) : φ x = 0 ↔ O.valuation (x : L) < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact ⟨fun z u => (u.map φ).ne_zero z, fun n => by_contra fun z => n (lo.map_nonunit x (isUnit_iff_ne_zero.2 z))⟩

theorem exists_compatible_residue_embedding {F L S₀ S : Type} [Field F] [Field L] [Field S₀] [Field S] [Algebra F L] {valSubring3 : ValuationSubring F} {O : ValuationSubring L} (hComap6 : O.comap (algebraMap F L) = valSubring3)
    (φ₀ : valSubring3 →+* S₀) (hSurj40 : Function.Surjective φ₀) (hLocal71 : IsLocalHom φ₀) (φ : O →+* S) (lo : IsLocalHom φ) :
    ∃ (m : ∀ a : valSubring3, algebraMap F L a ∈ O) (ι : S₀ →+* S), ∀ a : valSubring3, ι (φ₀ a) = φ ⟨algebraMap F L a, m a⟩ := by
  subst hComap6
  have m : ∀ a : O.comap (algebraMap F L), algebraMap F L a ∈ O := fun a => ValuationSubring.mem_comap.1 a.2
  let inc : O.comap (algebraMap F L) →+* O := ((algebraMap F L).comp (O.comap (algebraMap F L)).subtype).codRestrict O m
  have kl : RingHom.ker φ₀ ≤ RingHom.ker (φ.comp inc) := fun a h => by
    have v := (local_hom_eq_zero_iff_valuation_lt_one φ₀ hLocal71 a).1 (RingHom.mem_ker.1 h)
    refine RingHom.mem_ker.2 ((local_hom_eq_zero_iff_valuation_lt_one φ lo (inc a)).2 ?_)
    exact (ValuationSpecialization.comap_valuation_isEquiv5 (algebraMap F L) O).lt_one_iff_lt_one.1 v
  exact ⟨m, RingHom.liftOfSurjective φ₀ hSurj40 ⟨φ.comp inc, kl⟩, fun a => RingHom.liftOfRightInverse_comp_apply φ₀ _ _ ⟨φ.comp inc, kl⟩ a⟩

section
variable {k F L F' L' σ π : Type} [Field k] [Field F] [Field L] [Field F'] [Field L'] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
  [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] {O : ValuationSubring L}
theorem fin (hk : ∀ c : k, algebraMap k L c ∈ O) {w : Option σ → L} {η : π → F} {w' : Option σ → L'} {p : π → F'} (R : MvPolynomial (Option σ) (MvPolynomial π k))
    (G : ∀ P : MvPolynomial σ F, O.valuation (aeval (w ∘ some) P) = P.support.sup fun α => O.valuation (algebraMap F L (P.coeff α)))
    (d : ∀ P : MvPolynomial π k, O.valuation (algebraMap F L (aeval η P)) < 1 ↔ aeval p P = 0) (hη : ∀ l, algebraMap F L (η l) ∈ O) (hy : ∀ s, w (some s) ∈ O)
    (hwPrimeGen : adjoin F' (range w') = ⊤) (hIndepPrime : AlgebraicIndependent F' (w' ∘ some)) (hAevalZero24 : aeval w (map (aeval η : _ →ₐ[k] F).toRingHom R) = 0)
    (hRelations6 : aeval w' (map (aeval p : _ →ₐ[k] F').toRingHom R) = 0) (hMapNe8 : map (aeval p : _ →ₐ[k] F').toRingHom R ≠ 0)
    (hd : R.degreeOf none ≤ (minpoly (adjoin F' (range (w' ∘ some))) (w' none)).natDegree) {Y : Set π} (hY : IsTranscendenceBasis k fun j : Y => p j) :
    ∃ h : ∀ o : Option (σ ⊕ π), o.elim (w none) (Sum.elim (w ∘ some) (algebraMap F L ∘ η)) ∈ O, ∀ Q : MvPolynomial (Option (σ ⊕ π)) k,
      O.valuation (aeval (fun o : Option (σ ⊕ π) => o.elim (w none) (Sum.elim (w ∘ some) (algebraMap F L ∘ η))) Q) < 1 ↔
        aeval (fun o : Option (σ ⊕ π) => o.elim (w' none) (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p))) Q = 0 := by
  have hζ : ∀ i, Sum.elim (w ∘ some) (algebraMap F L ∘ η) i ∈ O := Sum.forall.2 ⟨hy, hη⟩
  have LE := gauss_sum_eval_lt_one_iff G hIndepPrime d
  obtain ⟨hθ, N⟩ := valuation_lt_one_of_eval_eq_zero hk hζ LE (hat R) (nat_degree_hat_le R) ((eval_hat_eq_aeval w η R).trans hAevalZero24) ((eval_hat_eq_aeval w' p R).trans hRelations6) (map_hat_ne_zero_of_independent hIndepPrime p hMapNe8) fun f hfNe37 h z => hd.trans (minpoly_degree_le_of_relation w' p f hfNe37 h z)
  have hξ : ∀ o : Option (σ ⊕ π), o.elim (w none) (Sum.elim (w ∘ some) (algebraMap F L ∘ η)) ∈ O := fun o => by
    cases o with
    | none => exact hθ
    | some i => exact hζ i
  have N' : ∀ Q : MvPolynomial (Option (σ ⊕ π)) k, aeval (fun o : Option (σ ⊕ π) => o.elim (w' none) (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p))) Q = 0 →
      O.valuation (aeval (fun o : Option (σ ⊕ π) => o.elim (w none) (Sum.elim (w ∘ some) (algebraMap F L ∘ η))) Q) < 1 := fun Q z => by
    rw [aeval_option_eq_eval_option_equiv_left] at z ⊢
    exact N _ z
  have na' : ¬ AlgebraicIndependent F' w' := fun a => hMapNe8 (algebraicIndependent_iff.1 a _ hRelations6)
  have hTrBasis : IsTranscendenceBasis k (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ fun j : Y => p j)) := hY.sumElim_comp (is_basis_of_dependent_option hwPrimeGen hIndepPrime na')
  let f : σ ⊕ Y → Option (σ ⊕ π) := fun i => some (Sum.map id Subtype.val i)
  have hCompEq : (fun o : Option (σ ⊕ π) => o.elim (w' none) (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p))) ∘ f = Sum.elim (w' ∘ some) (algebraMap F' L' ∘ fun j : Y => p j) :=
    funext fun i => by cases i <;> rfl
  refine ⟨hξ, fun Q => ⟨ValuationSpecialization.inj hk hξ f (fun j => ?_) N' (fun B hB => ?_) Q, N' Q⟩⟩
  · rw [hCompEq, ← Algebra.adjoin_range_eq_range_aeval]
    exact hTrBasis.isAlgebraic.isAlgebraic _
  · have e1 : aeval ((fun o : Option (σ ⊕ π) => o.elim (w none) (Sum.elim (w ∘ some) (algebraMap F L ∘ η))) ∘ f) B =
        aeval (Sum.elim (w ∘ some) (algebraMap F L ∘ η)) (rename (Sum.map id Subtype.val) B) := by
      rw [aeval_rename]; rfl
    rw [e1]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (ValuationSpecialization.aeval_mem7 hk hζ _)) (not_lt.1 fun l => hB (algebraicIndependent_iff.1 hTrBasis.1 B ?_))
    have := (LE _).1 l
    rw [aeval_rename] at this
    exact (congrArg (fun v => aeval v B) (funext fun i => by cases i <;> rfl)).trans this
end
end UniformPoints2.GeneralTypeSpecializationAndCovers.Y
end

noncomputable section
namespace UniformPoints2.GeneralTypeSpecializationAndCovers.Y
open MvPolynomial Set IntermediateField GT UniformBounds2

theorem gauss_eval_eq_one_of_unit_coeff {F L σ A : Type} [Field F] [Field L] [Algebra F L] [CommRing A] {O : ValuationSubring L} {y : σ → L}
    (G : ∀ P : MvPolynomial σ F, O.valuation (aeval y P) = P.support.sup fun α => O.valuation (algebraMap F L (P.coeff α))) (γ : A →+* F) (P : MvPolynomial σ A) (β : σ →₀ ℕ)
    (a : ∀ a, algebraMap F L (γ a) ∈ O) (b : O.valuation (algebraMap F L (γ (P.coeff β))) = 1) : O.valuation (aeval y (map γ P)) = 1 := by
  rw [G]
  refine le_antisymm (Finset.sup_le fun β _ => (O.valuation_le_one_iff _).2 (coeff_map γ P β ▸ a _)) ?_
  rw [← coeff_map] at b
  exact b.ge.trans (Finset.le_sup (f := fun β => O.valuation (algebraMap F L ((map γ P).coeff β))) (mem_support_iff.2 fun z => zero_ne_one (by rwa [z, map_zero, map_zero] at b)))

theorem aeval_mem_adjoin_range {k L ι : Type} [Field k] [Field L] [Algebra k L] (x : ι → L) (b : MvPolynomial ι k) : aeval x b ∈ adjoin k (range x) := by
  have : (aeval x : _ →ₐ[k] L).range ≤ (adjoin k (range x)).toSubalgebra := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact Algebra.adjoin_le (subset_adjoin k _)
  exact this ⟨b, rfl⟩

variable {k F L F' L' σ π : Type} [Field k] [CharZero k] [Field F] [Field L] [Field F'] [Field L'] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
  [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] [Fintype π] [Fintype σ] {R : MvPolynomial (Option σ) (MvPolynomial π k)}
  {η : π → F} {p : π → F'} {w : Option σ → L} {w' : Option σ → L'}

theorem combined_generators_adjoin_eq_top (hpGen : adjoin k (range p) = ⊤) (hwPrimeGen : adjoin F' (range w') = ⊤) : adjoin k (range (fun o : Option (σ ⊕ π) => o.elim (w' none) (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p)))) = ⊤ :=
  adjoin_eq_top_of_tower_generators hpGen hwPrimeGen (fun l => ⟨some (.inr l), rfl⟩) fun o => by
    cases o with
    | none => exact ⟨none, rfl⟩
    | some s => exact ⟨some (.inl s), rfl⟩

theorem general_type_of_same_relations (sub : GeneralTypeStableUnderBaseChange) (down2 : GeneralTypeDescends) (hpGen : adjoin k (range p) = ⊤) (h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0) (hwGen : adjoin F (range w) = ⊤)
    (hwPrimeGen : adjoin F' (range w') = ⊤) (hIndep93 : AlgebraicIndependent F (w ∘ some)) (hIndepPrime : AlgebraicIndependent F' (w' ∘ some)) (hAevalZero24 : aeval w (map (aeval η : _ →ₐ[k] F).toRingHom R) = 0)
    (hRelations6 : aeval w' (map (aeval p : _ →ₐ[k] F').toRingHom R) = 0) (hMapNe8 : map (aeval p : _ →ₐ[k] F').toRingHom R ≠ 0)
    (hd : R.degreeOf none ≤ (minpoly (adjoin F' (range (w' ∘ some))) (w' none)).natDegree) (gt : GeneralType2 F' L') {Y : Set π} (hY : IsTranscendenceBasis k fun j : Y => p j)
    (eq : ∀ P : MvPolynomial π k, aeval p P = 0 → aeval η P = 0) : GeneralType2 F L := by
  have t : ∀ a ≠ (0 : L), (⊤ : ValuationSubring L).valuation a = 1 := fun a n => ValuationSpecialization.valuation_eq_one_of_mem_inv_mem8 n trivial trivial
  have lt : ∀ a : L, (⊤ : ValuationSubring L).valuation a < 1 ↔ a = 0 := fun a => ⟨fun l => by_contra fun n => l.ne (t a n), fun e => by rw [e, map_zero]; exact zero_lt_one⟩
  have G : ∀ P : MvPolynomial σ F, (⊤ : ValuationSubring L).valuation (aeval (w ∘ some) P) = P.support.sup fun α => (⊤ : ValuationSubring L).valuation (algebraMap F L (P.coeff α)) := fun P => by
    by_cases p0 : P = 0
    · rw [p0, map_zero, map_zero, support_zero, Finset.sup_empty]
      exact le_antisymm zero_le' bot_le
    · rw [t _ fun z => p0 (algebraicIndependent_iff.1 hIndep93 _ z), Finset.sup_congr (g := fun _ => 1) rfl fun α h => t _ ((map_ne_zero _).2 (mem_support_iff.1 h)),
        Finset.sup_const (support_nonempty.2 p0)]
  obtain ⟨-, iff⟩ := fin (O := ⊤) (fun _ => trivial) R G (fun P => (lt _).trans ((map_eq_zero _).trans ⟨h0 P, eq P⟩)) (fun _ => trivial) (fun _ => trivial) hwPrimeGen hIndepPrime hAevalZero24 hRelations6 hMapNe8 hd hY
  obtain ⟨g, hg⟩ := lift' (fun o : Option (σ ⊕ π) => o.elim (w' none) (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p))) (combined_generators_adjoin_eq_top hpGen hwPrimeGen) (fun o : Option (σ ⊕ π) => o.elim (w none) (Sum.elim (w ∘ some) (algebraMap F L ∘ η))) fun Q => (lt _).symm.trans (iff Q)
  have hw : ∀ o, w o ∈ range g := fun o => by
    cases o with
    | none => exact ⟨_, hg none⟩
    | some s => exact ⟨_, hg (some (.inl s))⟩
  refine general_type_of_algebraic_base_change sub down2 p hpGen g (fun c => IsScalarTower.algebraMap_apply k F L c ▸ isAlgebraic_algebraMap _) (fun l => ?_) (ValuationSpecialization.fg_of_adjoin_finite_eq_top hwGen)
    ⟨fun x => isAlgebraic_algebraMap (⟨x, (hwGen.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 hw))) mem_top⟩ : adjoin F (range g))⟩ gt
  exact (show g (algebraMap F' L' (p l)) = algebraMap F L (η l) from hg (some (.inr l))) ▸ isAlgebraic_algebraMap _

theorem general_type_of_valuation_reduction (dvr_of_transcendence_center : adaptedBasisProperties) (sub : GeneralTypeStableUnderBaseChange) (down2 : GeneralTypeDescends) (hBasisSpecialization : GeneralTypeBasisSpecialization) (hpGen : adjoin k (range p) = ⊤)
    (h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0) (hwGen : adjoin F (range w) = ⊤)
    (hwPrimeGen : adjoin F' (range w') = ⊤) (hIndep93 : AlgebraicIndependent F (w ∘ some)) (hIndepPrime : AlgebraicIndependent F' (w' ∘ some)) (hAevalZero24 : aeval w (map (aeval η : _ →ₐ[k] F).toRingHom R) = 0)
    (hRelations6 : aeval w' (map (aeval p : _ →ₐ[k] F').toRingHom R) = 0) (hMapNe8 : map (aeval p : _ →ₐ[k] F').toRingHom R ≠ 0)
    (hd : R.degreeOf none ≤ (minpoly (adjoin F' (range (w' ∘ some))) (w' none)).natDegree) (gt : GeneralType2 F' L') {Y : Set π} (hY : IsTranscendenceBasis k fun j : Y => p j)
    {k₂ Z : Type} [Field k₂] [CharZero k₂] [Algebra k k₂] [Algebra k₂ F] [Algebra k₂ L] [IsScalarTower k₂ F L] [IsScalarTower k k₂ L] [Fintype Z] [DecidableEq Z] (hEtaAdjoin : adjoin k₂ (range η) = ⊤)
    {valSubring3 : ValuationSubring F} {t : Z → F} {i : Z} (d₀ : IsValuationAdaptedBasis k₂ valSubring3 t i) (hEtaMem19 : ∀ l, η l ∈ valSubring3) (hk₂ : ∀ c : k₂, algebraMap k₂ F c ∈ valSubring3) (hk₀ : ∀ c : k, algebraMap k F c ∈ valSubring3)
    (d₁ : ∀ P : MvPolynomial π k, valSubring3.valuation (aeval η P) < 1 ↔ aeval p P = 0) : GeneralType2 F L := by
  classical
  obtain ⟨relativeDimensionGain2, hIndexMem5, -, -, -, rs₀⟩ := dvr_of_transcendence_center k₂ F (ValuationSpecialization.fg_of_adjoin_finite_eq_top hEtaAdjoin) Z _ t i d₀
  obtain ⟨O, rfl, G⟩ := BoundContext.exists_valuation_extension_sup_coeff valSubring3 (w ∘ some) hIndep93
  have v := ValuationSpecialization.comap_valuation_isEquiv5 (algebraMap F L) O
  have hComap : ∀ x ∈ O.comap (algebraMap F L), algebraMap F L x ∈ O := fun x h => ValuationSubring.mem_comap.1 h
  have hk : ∀ c : k, algebraMap k L c ∈ O := fun c => IsScalarTower.algebraMap_apply k F L c ▸ hComap _ (hk₀ c)
  have d : ∀ P : MvPolynomial π k, O.valuation (algebraMap F L (aeval η P)) < 1 ↔ aeval p P = 0 := fun P => Iff.trans v.lt_one_iff_lt_one.symm (d₁ P)
  have hy : ∀ s, w (some s) ∈ O := fun s => (O.valuation_le_one_iff _).1 (by
    have := gauss_eval_eq_one_of_unit_coeff G (algebraMap k F) (X s) (Finsupp.single s 1) (fun c => hComap _ (hk₀ c)) (by simp [coeff_X])
    rw [map_X, aeval_X] at this
    exact this.le)
  obtain ⟨hξ, iff⟩ := fin hk R G d (fun l => hComap _ (hEtaMem19 l)) hy hwPrimeGen hIndepPrime hAevalZero24 hRelations6 hMapNe8 hd hY
  have hMapRNeZero : map (aeval η : _ →ₐ[k] F).toRingHom R ≠ 0 := fun z => hMapNe8 (MvPolynomial.ext _ _ fun α => by
    rw [coeff_map]
    exact h0 _ ((coeff_map (aeval η : _ →ₐ[k] F).toRingHom R α).symm.trans (congrArg (·.coeff α) z)))
  have isFormula_tangent_determined := is_basis_of_dependent_option hwGen hIndep93 fun a => hMapRNeZero (algebraicIndependent_iff.1 a _ hAevalZero24)
  have d' : IsValuationAdaptedBasis k₂ O (Sum.elim (algebraMap F L ∘ t) (w ∘ some)) (.inl i) := by
    refine ⟨ValuationSpecialization.vertexProduct d₀.1 isFormula_tangent_determined, v.lt_one_iff_lt_one.1 d₀.2.1, fun P p0 n => ?_⟩
    refine ValuationSpecialization.valuation_aeval_eq_one_of_not_mem_vars (k := k₂) (valSubring3 := O.comap (algebraMap F L)) (algebraMap F L) (w ∘ some) id Function.injective_id t i (fun ht P p0 => ?_) d₀.2.2 P p0 n
    obtain ⟨β, h⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv k₂ σ {j // j ≠ i}).injective).2 p0)
    rw [ValuationSpecialization.aeval_sum_elim_eq_aeval_map]
    refine gauss_eval_eq_one_of_unit_coeff G _ _ β (fun a => hComap _ ?_) (v.eq_one_iff_eq_one.1 (ht _ h))
    exact ValuationSpecialization.aeval_mem7 hk₂ (fun j : {j // j ≠ i} => hIndexMem5 j.1) a
  have fL : FinitelyGeneratedExtension k₂ L := ValuationSpecialization.fg_top_trans_of_tower (ValuationSpecialization.fg_of_adjoin_finite_eq_top hEtaAdjoin) (ValuationSpecialization.fg_of_adjoin_finite_eq_top hwGen)
  obtain ⟨relativeDimensionGain, hDimSpec, -, -, -, reduceInteger⟩ := dvr_of_transcendence_center k₂ L fL (Z ⊕ σ) O _ _ d'
  obtain ⟨S, _, _, φ, hSurj40, lo, hc, -⟩ := ValuationSpecialization.exists_residue_map2 (k := k₂) (σ := Empty) relativeDimensionGain.2
  obtain ⟨intLift, hIntLift⟩ := reduceInteger S φ (fun o => φ ⟨_, hDimSpec o.1⟩) hSurj40 lo hc fun o => ⟨_, rfl⟩
  letI : Algebra k S := ((algebraMap k₂ S).comp (algebraMap k k₂)).toAlgebra
  haveI : IsScalarTower k k₂ S := .of_algebraMap_eq fun _ => rfl
  have hPhiAlg : ∀ c : k, φ ⟨algebraMap k L c, hk c⟩ = algebraMap k S c := fun c => by
    obtain ⟨h, e⟩ := hc (algebraMap k k₂ c)
    exact (congrArg φ (Subtype.ext (IsScalarTower.algebraMap_apply k k₂ L c))).trans e
  obtain ⟨g, hg⟩ := lift' (fun o : Option (σ ⊕ π) => o.elim (w' none) (Sum.elim (w' ∘ some) (algebraMap F' L' ∘ p))) (combined_generators_adjoin_eq_top hpGen hwPrimeGen) (fun o => φ ⟨_, hξ o⟩) fun Q => by
    rw [ValuationSpecialization.reverse2 hk φ hPhiAlg _ hξ Q, local_hom_eq_zero_iff_valuation_lt_one φ lo]
    exact iff Q
  refine hBasisSpecialization k₂ F L S Z σ t _ i _ φ (fun o => φ ⟨_, hDimSpec (.inl o.1)⟩) fL d₀.1 d' hSurj40 lo hc (fun o => ⟨_, rfl⟩) ?_
  refine general_type_of_algebraic_base_change sub down2 p hpGen g (fun c => isAlgebraic_algebraMap
    (⟨_, (adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, hDimSpec (.inl o.1)⟩)).algebraMap_mem (algebraMap k k₂ c)⟩ : adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, hDimSpec (.inl o.1)⟩)))
    (fun l => ?_) (ValuationSpecialization.fg_top_over_intermediate_base intLift) (ValuationSpecialization.isAlgebraic_of_basis_subset hIntLift _ ?_) gt
  · obtain ⟨S₀, _, _, φ₀, hPhiZero, hLocal71, hc₀, -⟩ := ValuationSpecialization.exists_residue_map2 (k := k₂) (σ := Empty) relativeDimensionGain2.2
    obtain ⟨-, hReindex7⟩ := rs₀ S₀ φ₀ (fun o => φ₀ ⟨_, hIndexMem5 o.1⟩) hPhiZero hLocal71 hc₀ fun o => ⟨_, rfl⟩
    obtain ⟨m, ι, hι⟩ := exists_compatible_residue_embedding rfl φ₀ hPhiZero hLocal71 φ lo
    let ιa : S₀ →ₐ[k₂] S := { ι with
      commutes' := fun c => by
        obtain ⟨h, e⟩ := hc₀ c
        obtain ⟨h', e'⟩ := hc c
        exact (congrArg ι e.symm).trans ((hι ⟨_, h⟩).trans ((congrArg φ (Subtype.ext (IsScalarTower.algebraMap_apply k₂ F L c).symm)).trans e')) }
    have mem : ∀ r : Algebra.adjoin k₂ (range fun o : {j // j ≠ i} => φ₀ ⟨_, hIndexMem5 o.1⟩), ιa r ∈ adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, hDimSpec (.inl o.1)⟩) := fun r => by
      have : Algebra.adjoin k₂ (range fun o : {j // j ≠ i} => φ₀ ⟨_, hIndexMem5 o.1⟩) ≤ (adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, hDimSpec (.inl o.1)⟩)).toSubalgebra.comap ιa :=
        Algebra.adjoin_le (range_subset_iff.2 fun o => subset_adjoin k₂ _ ⟨o, (hι ⟨_, hIndexMem5 o.1⟩).symm⟩)
      exact this r.2
    have al := (hReindex7.isAlgebraic.isAlgebraic (φ₀ ⟨η l, hEtaMem19 l⟩)).ringHom_of_comp_eq ((ιa.toRingHom.comp (Algebra.adjoin k₂ (range fun o : {j // j ≠ i} => φ₀ ⟨_, hIndexMem5 o.1⟩)).val.toRingHom).codRestrict
      (adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, hDimSpec (.inl o.1)⟩)) mem) ιa.toRingHom (fun a b e => Subtype.ext (ιa.injective (congrArg Subtype.val e))) rfl
    exact (show g (algebraMap F' L' (p l)) = ιa (φ₀ ⟨η l, hEtaMem19 l⟩) from (hg (some (.inr l))).trans (hι ⟨η l, hEtaMem19 l⟩).symm) ▸ al
  · rintro ⟨o | o, n⟩
    · have m : φ ⟨_, hDimSpec (.inl o)⟩ ∈ adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, hDimSpec (.inl o.1)⟩) := subset_adjoin k₂ _ ⟨⟨o, fun z => n (congrArg _ z)⟩, rfl⟩
      exact IntermediateField.algebraMap_mem _ (⟨_, m⟩ : adjoin k₂ (range fun o : {j // j ≠ i} => φ ⟨_, hDimSpec (.inl o.1)⟩))
    · exact subset_adjoin _ _ ⟨_, hg (some (.inl o))⟩

theorem general_type_of_strict_specialization (coordWeight : ValuationExtensionExistence) (dvr_of_transcendence_center : adaptedBasisProperties) (sub : GeneralTypeStableUnderBaseChange) (down2 : GeneralTypeDescends) (hBasisSpecialization : GeneralTypeBasisSpecialization) (hEtaGen : adjoin k (range η) = ⊤) (hpGen : adjoin k (range p) = ⊤)
    (h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0) (hwGen : adjoin F (range w) = ⊤)
    (hwPrimeGen : adjoin F' (range w') = ⊤) (hIndep93 : AlgebraicIndependent F (w ∘ some)) (hIndepPrime : AlgebraicIndependent F' (w' ∘ some)) (hAevalZero24 : aeval w (map (aeval η : _ →ₐ[k] F).toRingHom R) = 0)
    (hRelations6 : aeval w' (map (aeval p : _ →ₐ[k] F').toRingHom R) = 0) (hMapNe8 : map (aeval p : _ →ₐ[k] F').toRingHom R ≠ 0)
    (hd : R.degreeOf none ≤ (minpoly (adjoin F' (range (w' ∘ some))) (w' none)).natDegree) (gt : GeneralType2 F' L') {Y : Set π} (hY : IsTranscendenceBasis k fun j : Y => p j)
    (ne : ∃ P : MvPolynomial π k, aeval p P = 0 ∧ aeval η P ≠ 0) : GeneralType2 F L := by
  classical
  obtain ⟨k₂, hKTwoDef⟩ : ∃ k₂ : IntermediateField k F, k₂ = adjoin k (range fun j : Y => η j) := ⟨_, rfl⟩
  haveI : IsScalarTower k k₂ L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply k F L c
  have := charZero_of_algebra k k₂
  have iY : AlgebraicIndependent k fun j : Y => η j := algebraicIndependent_iff.2 fun P e => algebraicIndependent_iff.1 hY.1 P (by
    have := h0 (rename Subtype.val P) (by rw [aeval_rename]; exact e)
    rwa [aeval_rename] at this)
  have h2 : ∀ c ∈ k₂, ∃ r s : MvPolynomial π k, aeval p s ≠ 0 ∧ c * aeval η s = aeval η r := fun c hc => by
    obtain ⟨r, s, e⟩ := (mem_adjoin_range_iff k _ c).1 (hKTwoDef ▸ hc)
    by_cases s0 : aeval (fun j : Y => η j) s = 0
    · exact ⟨0, 1, by simp, by rw [e, s0, div_zero]; simp⟩
    · refine ⟨rename Subtype.val r, rename Subtype.val s, ?_, ?_⟩
      · rw [aeval_rename]
        exact fun z => s0 (by rw [algebraicIndependent_iff.1 hY.1 s z, map_zero])
      · rw [aeval_rename, aeval_rename, e]
        exact div_mul_cancel₀ _ s0
  obtain ⟨A, a, hAProp, hAAux, a0, ia, hA⟩ := exists_specialization_subalgebra k₂ η p h0 h2 ne
  have hEtaAdjoin : adjoin k₂ (range η) = ⊤ := top_unique fun x _ =>
    (adjoin_le_iff (T := (adjoin k₂ (range η)).restrictScalars k)).2 (subset_adjoin k₂ _) (hEtaGen ▸ mem_top : x ∈ adjoin k (range η))
  obtain ⟨Z, hZBasis⟩ := ValuationSpecialization.right_independent_of_basis_change (k := k₂) η hEtaAdjoin
  have := Fintype.ofFinite Z
  obtain ⟨valSubring3, t, i, d₀, hDecomp, va⟩ := coordWeight k₂ F (ValuationSpecialization.fg_of_adjoin_finite_eq_top hEtaAdjoin) Z _ A a hZBasis hAProp hAAux a0 ia
  obtain ⟨hEtaMem19, N₀⟩ := hA valSubring3 hDecomp va
  have hk₂ : ∀ c : k₂, algebraMap k₂ F c ∈ valSubring3 := fun c => hDecomp (A.algebraMap_mem c)
  have hk₀ : ∀ c : k, algebraMap k F c ∈ valSubring3 := fun c => hk₂ (algebraMap k k₂ c)
  have U₀ : ∀ Q : MvPolynomial Y k, Q ≠ 0 → valSubring3.valuation (aeval (η ∘ Subtype.val) Q) = 1 := fun Q q0 =>
    ValuationSpecialization.localPairing (k := k₂) hk₂ (a := ⟨aeval (fun j : Y => η j) Q, hKTwoDef ▸ aeval_mem_adjoin_range _ Q⟩) fun z => q0 (algebraicIndependent_iff.1 iY Q (congrArg Subtype.val z))
  have d₁ : ∀ P : MvPolynomial π k, valSubring3.valuation (aeval η P) < 1 ↔ aeval p P = 0 := fun P => ⟨ValuationSpecialization.inj hk₀ hEtaMem19 (Subtype.val : Y → π) (fun j => by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact hY.isAlgebraic.isAlgebraic _) N₀ U₀ P, N₀ P⟩
  exact general_type_of_valuation_reduction dvr_of_transcendence_center sub down2 hBasisSpecialization hpGen h0 hwGen hwPrimeGen hIndep93 hIndepPrime hAevalZero24 hRelations6 hMapNe8 hd gt hY hEtaAdjoin d₀ hEtaMem19 hk₂ hk₀ d₁
end UniformPoints2.GeneralTypeSpecializationAndCovers.Y
end
