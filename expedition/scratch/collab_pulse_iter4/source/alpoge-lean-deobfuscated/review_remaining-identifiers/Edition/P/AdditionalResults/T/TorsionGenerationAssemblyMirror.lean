/- Reading edition
Mirrors the torsion generation helper lemmas in a parallel namespace, covering homogeneous
monomial expansions, degree-bounded algebraic relations, and assembly of the generation
statement from determinant and fiber height inputs.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.I.IteratedFormHeightsOverBaseField
import P.AdditionalResults.D.DegreeBoundedValuesAndWedgeRelations
set_option autoImplicit false

namespace ValuationHeights3.P.EqualityExpansion
end ValuationHeights3.P.EqualityExpansion
namespace DynamicalHeightDescent.P.EqualityExpansion
open ValuationHeights3 ValuationHeights3.P.EqualityExpansion
variable [HeightEliminationData]
open MvPolynomial BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta Set
open Matrix hiding map map_injective
open Fintype (card)
open SupplementaryConsequences.B.Counting5 (reindex2)
noncomputable section
attribute [local irreducible] SupplementaryConsequences.slotDegree SupplementaryConsequences.T
variable {Ω L σ τ ι ι' : Type} [Field Ω] [Field L] {g g' n m : ℕ}

theorem ratio_scalar_descends [Algebra Ω L] [Fintype ι] {M κ d : ℕ} {I : Ideal (FinSuccPolynomial M Ω)} (hm : Hom I) (t : Algebra.trdeg Ω (FinSuccPolynomial M Ω ⧸ I) = (κ + 1 : ℕ))
    (K : IntermediateField Ω L) (p : (I.map (map (algebraMap Ω K))).IsPrime) {z : Fin (M + 1) → L} (h : I ≤ defectIdeal Ω z) {o} (e : z o = 1)
    {f : Fin κ → _} (a : AlgebraicIndependent K (z ∘ f)) {P : ι → FinSuccPolynomial M Ω} (m : ∀ l, (P l).IsHomogeneous d)
    (i : LinearIndependent Ω fun l => Ideal.Quotient.mk I (P l)) : LinearIndependent K fun l => aeval z (P l) := by
  refine Fintype.linearIndependent_iff.2 fun c u l => (Module.forall_dual_apply_eq_zero_iff Ω _).1 fun φ =>
    Fintype.linearIndependent_iff.1 i (fun l => φ (c l)) ?_ l
  have := (TensorHeightEstimates.mem_map_iff_forall_linear I _).1 (mem_hom_iff_intertwines ((TensorHeightEstimates.trdeg_quotient_eq_of_map_isPrime I p).symm.trans t) (Ideal.map_le_iff_le_comap (K := RingHom.ker (aeval (R := K) _)).2
    fun Q q => ?_) e a (F := ∑ l, C (c l) * map (algebraMap Ω K) (P l)) (.sum _ _ _ fun l _ => ((m l).map _).C_mul _)
    (by simpa [aeval_map_algebraMap, Algebra.smul_def] using u)) φ
  · rw [show TensorHeightEstimates.conjugationEndomorphism φ _ = _ from map_sum (AddMonoidHom.mk' _ (TensorHeightEstimates.conjugation_add φ)) _ _] at this
    refine Eq.trans ?_ ((map_sum _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 this))
    exact Finset.sum_congr rfl fun l _ => congrArg (Ideal.Quotient.mk I) (by
      rw [AddMonoidHom.mk'_apply, TensorHeightEstimates.conjugation_mul_map, TensorHeightEstimates.project_coefficients_C]; exact smul_eq_C_mul _ _)
  refine (aeval_map_algebraMap K _ Q).trans ?_
  rw [← sum_homogeneousComponent Q, map_sum]
  exact Finset.sum_eq_zero fun j _ => (homogeneousEvaluation (homogeneousComponent_isHomogeneous j Q) _ _).trans (mul_eq_zero_of_left
    ((comp_aeval_apply z (IsScalarTower.toAlgHom Ω L _) _).symm.trans ((congrArg _ (h (hm Q q j))).trans (map_zero _))) _)
theorem vectorToMatrix [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (O : ValuationSubring L) (s : ι' → L) : maxValuation2 O (s ∘ e) = maxValuation2 O s := by
  rw [maxValuation2, maxValuation2, ← Finset.univ_map_equiv_to_embedding e, Finset.sup_map]; rfl
theorem exists_aeval_eq_homogeneous_eval [Algebra Ω L] {M e : ℕ} {P : FinSuccPolynomial M Ω} (h : P.IsHomogeneous e) : ∃ α : (Fin (M + 1) → Fin (e + 1)) → _, ∀ x : Fin (M + 1) → L,
    aeval x P = hFixedPair (fun μ => algebraMap Ω L (P.coeff (α μ))) x := (exists_fin_expansion_of_isHomogeneous h).imp fun α u x => by
  rw [← aeval_homogeneous_form]; exact congrArg (aeval x) u.symm
theorem orbitPoint [Algebra Ω L] {M e : ℕ} {v : σ ⊕ τ → L} {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ Ω} (h : ∀ μ, (c μ).totalDegree ≤ g)
    (s : Fin (M + 1) → τ) : isChartPlace Ω v (g + e) (hFixedPair (fun μ => aeval (v ∘ .inl) (c μ)) fun l => v (.inr (s l))) := by
  unfold hFixedPair
  refine isChartPlace_sum (s := Finset.univ) fun μ => isChartPlace.mul (a := aeval (v ∘ .inl) (c μ))
    ⟨rename Sum.inl (c μ), (totalDegree_rename_le Sum.inl (c μ)).trans (h μ), aeval_rename Sum.inl v (c μ)⟩ ?_
  split_ifs with e
  exacts [(isChartPlace_prod (s := Finset.univ) fun l => bounded_value_coord_pow (v := v) (.inr (s l)) (μ l)).up e.le, isChartPlace_zero]
variable [CharZero L] {y : τ → L} {v : σ → L} {a : L}
theorem bounded_relation_of_alg_of_size2 (h : AlgOfSize2 g y a) : HasBoundedAlgebraicRelation4 ℚ g y a := let ⟨H, b, c, d⟩ := h
  ⟨map (algebraMap ℤ ℚ) H, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℚ).injective_int)).2 b,
    (Finset.sup_mono (support_map_subset _ _)).trans c.1, (aeval_map_algebraMap ℚ _ H).trans d⟩
theorem curve_valuation_ratio_cases (i : AlgebraicIndependent ℚ y) (h : AlgOfSize2 g y a) : IsAlgebraic (Algebra.adjoin ℚ (range y)) a := by_contra fun t =>
  let ⟨H, b, _, d⟩ := bounded_relation_of_alg_of_size2 h; b ((AlgebraicIndependent.option_iff.2 ⟨i, t⟩).eq_zero_of_aeval_eq_zero H d)
variable [Fintype τ] [Fintype σ] [Fintype ι]
theorem bounded_family_of_graded_family (h : B.StructuralData g y v) (l : g ≤ g') : ModPReduction ℚ g' y v :=
  ⟨h.1, h.2.1.trans l, fun j => (bounded_relation_of_alg_of_size2 (h.2.2 j)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩
theorem weightedColumnBlocks (h : B.StructuralData g y v) (l : g ≤ g') (e : ι ≃ τ) : B.StructuralData g' (y ∘ e) v := ⟨h.1.comp e e.injective, by rw [Fintype.card_congr e]; exact h.2.1.trans l,
  fun j => (reindex2 (Option.map e.symm) (Option.map_injective e.symm.injective) (Option.rec rfl (by simp)) (h.2.2 j)).imp fun _ u =>
    ⟨u.1, C.Construction16.bounded_mono184 l u.2.1, u.2.2⟩⟩
theorem val_cons_zero (al : AlgebraicDependenceBound4) (h : ModPReduction ℚ g y v) (l : 1 ≤ g) (p : isChartPlace ℚ v g a) : HasBoundedAlgebraicRelation4 ℚ (T 8 g) y a := by
  obtain ⟨q, d, rfl⟩ := p
  refine (al ℚ L τ σ g y v h).1 (Polynomial.X - Polynomial.C q) _ ((Polynomial.natDegree_X_sub_C q).trans_le l) (fun j => ?_)
    ((Polynomial.monic_X_sub_C q).map _).ne_zero (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_self _)
  rcases j with _ | _ | j <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, d]
theorem val (al : AlgebraicDependenceBound4) (h : B.StructuralData (T n m) y v) {s : ι → L} (c : card ι ≤ T n m) (p : ∀ i, isChartPlace ℚ v (T n m) (s i)) : ModPReduction ℚ (T (n + 9) m) y s :=
  have l : T 8 (T n m) ≤ T (n + 9) m := le_T_of_le_T (T_comp_le (k := n) (x := m) le_rfl)
  ⟨h.1, le_T_of_le_T (add_le_tower_succ (le_self_add.trans h.2.1) c), fun i => (val_cons_zero al (bounded_family_of_graded_family h le_rfl) special_sets_and_minimal_closure (p i)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩

theorem _root_.DynamicalHeightDescent.P.gen (al : AlgebraicDependenceBound4) (hFlatRep : CommonDenominatorBound3) (ke : SmallDegreeKernelVector) : BoundedRepresentationExists := by
  classical
  rintro M κ δ k j G U D R hk hjLe m hm ⟨A, w, le, hWeightLe, co, sl, hSpanTop⟩
  obtain ⟨L, _, _, _, _, x, ⟨x1, hx1⟩, x0, tb, xa, sp⟩ := R.periodPoints2 m
  have hBoundLeM := (self_le_T 50 j).trans hm
  have m0 : 65536 ≤ m := (large_T 50 j).trans hm
  have st' := R.le
  have qs : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have hKappaLeM : κ ≤ M := by simpa using Fintype.card_le_of_embedding R.e
  have hRankLeM : ∀ a, A.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  let ω := IsScalarTower.toAlgHom ℚ R.Ω L
  let v := Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry
  have ev : ∀ p : MvPolynomial (Fin R.s) ℚ, aeval (v ∘ .inl) p = algebraMap R.Ω L (aeval R.β p) := fun p => (comp_aeval_apply _ ω p).symm
  have hvComp : v ∘ finiteIndex R m = Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) fun p => x p.1 (R.e p.2.succ) := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have ty : IsTranscendenceBasis ℚ (v ∘ finiteIndex R m) := by
    have := (isTranscendenceBasis_equiv (Equiv.sumComm _ _)).2 ((R.weightedColumnBlocks.1.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a =>
      IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 ((R.top.ge.trans (IntermediateField.adjoin_le_iff
        (T := (algebraicClosure (IntermediateField.adjoin ℚ (range (R.β ∘ R.S))) R.Ω).restrictScalars ℚ).2 (range_subset_iff.2 fun l =>
          mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (curve_valuation_ratio_cases R.weightedColumnBlocks.1 (R.weightedColumnBlocks.2.2 l))))))
            IntermediateField.mem_top))⟩).sumElim_comp tb)
    convert this using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hMapInj : ∀ i : Fin m, Function.Injective (Sum.map id (Prod.mk i) : Fin R.q ⊕ Fin κ → _) := fun i =>
    Function.injective_id.sumMap (Prod.mk_right_injective i)
  have F : B.StructuralData (T 3 m) (v ∘ finiteIndex R m) v := ⟨ty.1, add_le_tower_succ (card_sum_le_tower card_fin_le_tower (card_prod_le_tower card_fin_le_tower card_fin_le_tower)) (card_sum_le_tower card_fin_le_tower (card_prod_le_tower card_fin_le_tower card_fin_le_tower)), fun l => Exists.imp
    (fun _ u => ⟨u.1, C.Construction16.bounded_mono184 (le_tower3 3 hBoundLeM) u.2.1, u.2.2⟩) (show AlgOfSize2 j _ (v l) from l.rec (fun l => reindex2 (Option.map .inl)
      (Option.map_injective Sum.inl_injective) (s := ω ∘ fun o : Option _ => o.elim (R.β l) (R.β ∘ R.S)) (Option.rec rfl fun _ => rfl)
        ((R.weightedColumnBlocks.2.2 l).imp fun H u => ⟨u.1, u.2.1, (comp_aeval_apply _ (ω.restrictScalars ℤ) H).symm.trans
          ((congrArg _ u.2.2).trans (map_zero _))⟩)) fun p => reindex2 _ (Option.map_injective (hMapInj p.1))
            (Option.rec rfl (Sum.rec (fun _ => rfl) fun _ => rfl)) (xa p.1 p.2))⟩
  obtain ⟨n, ⟨S⟩⟩ : ∃ n, Nonempty (Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ) := ⟨_, ⟨(Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos
    (Fintype.card_pos_iff.2 ⟨.inr (⟨0, by omega⟩, ⟨0, D.pos⟩)⟩)).symm).symm⟩⟩
  have hTransBasis := (isTranscendenceBasis_equiv S).2 ty
  choose IsUniformizingCoord hD using fun a => TensorHeightEstimates.exists_derivation_of_transcendenceBasis3 hTransBasis fun b => if a = b then 1 else 0
  have cr : DualTranscendenceBasis ℚ IsUniformizingCoord (v ∘ finiteIndex R m ∘ S) := ⟨hTransBasis, hD⟩
  let P := fun a l i => aeval (x i) (A.P a l)
  have hAlgebraic : ∀ i l, IsAlgebraic (Algebra.adjoin R.Ω (range fun p : Fin κ => x i (R.e p.succ))) (x i l) := fun i l => by
    refine isAlgebraic_adjoin_of_base_extension (k := ℚ) (β := R.β ∘ R.S) (curve_valuation_ratio_cases ?_ (xa i l))
    convert ty.1.comp _ (hMapInj i) using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have fr : ∀ a, Frame2 R.Ω fun i l => P a l i := fun a i => (kerFixedField tb.1 i).imp fun K h => ⟨fun i' u l => aeval_mem_of_total_degree_le (fun l => h.1 i' u _ (hAlgebraic i' l)) _,
    ratio_scalar_descends R.hom R.dim K (R.interp K) (x1 i).1 (x0 i) (f := fun p => R.e p.succ) h.2 (A.hom a) (A.ind a)⟩
  choose α hα using fun a l => exists_aeval_eq_homogeneous_eval (L := L) (A.hom a l)
  choose c c1 c2 using fun a l μ => co a l (α a l μ)
  have hP : ∀ a l i, P a l i = hFixedPair (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l)) := fun a l i =>
    (hα a l _).trans (congrArg (hFixedPair · _) (funext fun μ => (congrArg _ (c2 a l μ)).trans (ev _).symm))
  have hPolyBound : ∀ a l i, isChartPlace ℚ v (T 1 m) (P a l i) := fun a l i => (hP a l i).symm.subst (motive := isChartPlace ℚ v _)
    ((orbitPoint (c1 a l) (Prod.mk i)).up (add_le_tower_succ (j := 0) special_sets_and_minimal_closure (special_sets_and_minimal_closure (by have := a.2; omega))))
  have hKernelLemma : ∀ {ι ι' V : Type} [Fintype ι] [AddCommGroup V] [Module R.Ω V] (s : ι' → ι → L) (φ : (ι → R.Ω) →ₗ[R.Ω] V), card ι ≤ T 3 m →
      (∀ a l, isChartPlace ℚ v (T (4 * m + 55) m) (s a l)) → (∃ u, φ u ≠ 0 ∧ ∀ a, ∑ l, u l • s a l = 0) → ∃ p : ι → MvPolynomial (Fin R.s) ℚ,
        (∀ l, (p l).totalDegree ≤ T (9 * m + 120) m) ∧ φ (fun l => aeval R.β (p l)) ≠ 0 ∧ ∀ a, ∑ l, aeval R.β (p l) • s a l = 0 := by
    intro ι ι' V _ _ _ s φ h p e
    obtain ⟨u, u1, huSpec, huKernel⟩ := ke ℚ R.Ω L _ _ _ ι ι' V (T (4 * m + 55 + 9) m) R.β R.S (fun p : Fin m × Fin κ => x p.1 (R.e p.2.succ)) s φ R.top
      (bounded_family_of_graded_family R.weightedColumnBlocks (le_tower3 _ hBoundLeM)) (fun a => by rw [← hvComp]; exact val al (weightedColumnBlocks F (T_mono (by omega) le_rfl) (.refl _)) (le_T_of_le_T h) (p a)) e
    choose q quotOfSize_one hDvd28 using huKernel
    obtain rfl := funext hDvd28
    exact ⟨q, fun l => le_T_of_le_T ((quotOfSize_one l).trans (T_comp_le le_rfl)), u1, huSpec⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  choose s₁ s₂ hs using sl
  have hd : ∀ u : Fin (M + 1) × Fin (A.r 0), ∃ d : Option (Fin (A.r 1)) → MvPolynomial (Fin R.s) ℚ, (∀ l, (d l).totalDegree ≤ T (9 * m + 120) m) ∧
      aeval R.β (d none) ≠ 0 ∧ aeval R.β (d none) • (x i₀ u.1 ^ 1 * P 0 u.2 i₀) = ∑ l, aeval R.β (d (some l)) • P 1 l i₀ := fun u => by
    obtain ⟨t, e⟩ := exists_eval_relation_of_mem_span (x1 i₀).1 (A.mul.ge (Submodule.subset_span ⟨u, rfl⟩))
    exact (hKernelLemma (fun (_ : Unit) (o : Option _) => o.elim (x i₀ u.1 ^ 1 * P 0 u.2 i₀) fun l => 0 - P 1 l i₀) (LinearMap.proj none)
      (card_option_le_tower (card_fin_le_tower ((hRankLeM 1).trans le_self_add))) (fun _ => Option.rec (((bounded_value_coord_pow (v := v) (.inr (i₀, u.1)) 1).mul (hPolyBound 0 u.2 i₀)).up
        (le_T_of_le_T (add_le_tower_succ (j := 1) special_sets_and_minimal_closure le_rfl))) fun l => (isChartPlace_zero.sub2 (hPolyBound 1 l i₀)).up (T_mono (by omega) le_rfl))
      ⟨fun o => o.elim 1 t, one_ne_zero, fun _ => (opt _ _).2 ((one_smul _ _).trans e)⟩).imp fun _ h => ⟨h.1, h.2.1, (opt _ _).1 (h.2.2 ())⟩
  choose d d1 d2 d3 using hd
  let t := fun a (J : Fin m → Fin (A.r a)) => ∏ i, P a (J i) i
  have pt : ∀ a J, isChartPlace ℚ v (T 2 m) (t a J) := fun a J => (isChartPlace_prod fun i => hPolyBound a _ i).up (by simpa using mul_le_tower_succ (j := 1) (a := m) special_sets_and_minimal_closure le_rfl)
  have hxMemAdjoin : ∀ i l, x i l ∈ IntermediateField.adjoin R.Ω (range x.uncurry) := fun i l => IntermediateField.subset_adjoin _ _ ⟨(i, l), rfl⟩
  have hη : ∀ a, ∃ C₀ : Matrix _ _ R.Ω, C₀.det ≠ 0 ∧ ∃ η ∈ IntermediateField.adjoin R.Ω (range x.uncurry), η ≠ 0 ∧ ∀ J,
      weightedSimplex IsUniformizingCoord (η * ∑ K, C₀ J K • t a K) (δ ^ m) (maxValuation2 · (intStep R (w a) m v)) := fun a => (hSpanTop a m m).imp fun C₀ h => ⟨h.1, by
    simp only [Algebra.smul_def]
    exact h.2 L n IsUniformizingCoord _ x cr ⟨x1, hx1⟩ fun i => (S i).rec (motive := fun s => v (finiteIndex R m s) ∈ IntermediateField.adjoin R.Ω (range x.uncurry))
      (fun _ => IntermediateField.algebraMap_mem _ _) fun p => hxMemAdjoin _ _⟩
  choose C₀ C1 η hEtaPos19 hEtaNeZero hEtaReg using hη
  have cs : card (Option (Fin R.s) × (Fin m → Fin (M + 1))) ≤ T 3 m := card_prod_le_tower (card_option_le_tower card_fin_le_tower) (card_fun_le_tower card_fin_le_tower card_fin_le_tower)
  have hWeightLeT : ∀ a, w a ≤ T 3 m := fun a => (hWeightLe a).trans (mul_le_tower_succ special_sets_and_minimal_closure (add_le_tower_succ (add_le_tower_succ special_sets_and_minimal_closure special_sets_and_minimal_closure) special_sets_and_minimal_closure))
  have fs : ∀ a, ModPReduction ℚ (T (4 * m + 7 + 9) m) ((v ∘ finiteIndex R m) ∘ S) (intStep R (w a) m v ∘ (Fintype.equivFin _).symm) := fun a =>
    val al (weightedColumnBlocks F (T_mono (by omega) le_rfl) S) ((Fintype.card_fin _).trans_le (le_T_of_le_T cs)) fun i =>
      ⟨map (algebraMap ℤ ℚ) (intStep R (w a) m X ((Fintype.equivFin _).symm i)), (Finset.sup_mono (support_map_subset _ _)).trans
        (bounded_fibre_interp_int R (n := m) (by omega) (by omega) le_rfl le_rfl (hWeightLeT a) _).1, (aeval_map_algebraMap ℚ _ _).trans (aeval_fibre_interp_int R _ _ _ _)⟩
  have hπ : ∃ π : Option (Σ a, Fin m → Fin (A.r a)) → MvPolynomial _ ℚ, (∀ o, (π o).totalDegree ≤ T (4 * m + 54) m) ∧
      aeval v (π none) ≠ 0 ∧ ∀ a J, aeval v (π (some ⟨a, J⟩)) = aeval v (π none) * (η a * ∑ K, C₀ a J K • t a K) :=
    (eq_zero_of_zsmul_eq_zero (γ := fun a J => η a * ∑ K, C₀ a J K • t a K) fun a => (hFlatRep ℚ L n IsUniformizingCoord _ cr _ _ _ v _ (bounded_family_of_graded_family (weightedColumnBlocks F le_rfl S) (T_mono (by omega) le_rfl)) (fs a) (range_comp_subset_range _ _)).imp
      fun q h => ⟨h.1, h.2.1, fun J => h.2.2 _ (mem_adjoin_base_of_generating R.top (mul_mem (hEtaPos19 a) (sum_mem fun K _ => IntermediateField.smul_mem _ (prod_mem fun i _ =>
        aeval_mem_of_total_degree_le (hxMemAdjoin i) _)))) _ (pow_pos (two_pos.trans_le D.two) m)
          (by simpa only [vectorToMatrix] using hEtaReg a J)⟩).imp fun _ h => ⟨fun o => le_T_of_le_T ((h.1 o).trans (add_le_tower_succ (T_comp_le le_rfl) (T_comp_le le_rfl))), h.2⟩
  obtain ⟨π, hPiDeg, hPiEval, hPiSpec⟩ := hπ
  have hC : ∀ a, ∃ B : _ → _ → MvPolynomial (Fin R.s) ℚ, (∀ J J', (B J J').totalDegree ≤ T (9 * m + 120) m) ∧
      (of fun J J' => aeval R.β (B J J')).det ≠ 0 ∧ ∀ J J', aeval v (π (some ⟨a, J⟩)) * ∑ K, aeval R.β (B J' K) • t a K =
        aeval v (π (some ⟨a, J'⟩)) * ∑ K, aeval R.β (B J K) • t a K := fun a =>
    have hCardLe : card (Fin m → Fin (A.r a)) ≤ T 2 m := card_fun_le_tower card_fin_le_tower (card_fin_le_tower ((hRankLeM a).trans le_self_add))
    boundedCoannihilator (Q := fun p : MvPolynomial (Fin R.s) ℚ => p.totalDegree ≤ T (9 * m + 120) m) (π := fun J => aeval v (π (some ⟨a, J⟩))) (t := t a)
      (aeval R.β) (fr a).toTensor2 (C1 a) (mul_ne_zero hPiEval (hEtaNeZero a)) (fun J => (hPiSpec a J).trans (mul_assoc _ _ _).symm) (hKernelLemma _ .id (card_prod_le_tower hCardLe hCardLe)
      fun J l => (bounded_value_wedge_entry (fun K => ⟨_, hPiDeg (some ⟨a, K⟩), rfl⟩) (pt a) J l).up (add_le_tower_succ le_rfl (T_mono (by omega) le_rfl)))
  choose B b1 b2 first_index_card_le_two_pow_T using hC
  exact ⟨{
    L := L, v := v, n := n, IsUniformizingCoord := IsUniformizingCoord, S := S, boundedPolyCount_bound := cr, weightedColumnBlocks := weightedColumnBlocks F (T_mono (by omega) le_rfl) S, spec := sp, E := A.e, r := A.r, w := w, le := le
    pos := A.ne, coeff_weight_le := hWeightLe, c := c, P := P, hP := hP, i₀ := i₀, selectionMatrix := fun l => (s₁ l, s₂ l), d := d, em := fun a => Fin.castLE (hRankLeM a)
    hSupport20 := fun l => (congrArg (aeval (x i₀)) (hs l)).trans ((map_mul _ _ _).trans (congrArg (· * _) (aeval_X _ _)))
    hd := fun u => ⟨(ev _).trans_ne ((_root_.map_ne_zero _).2 (d2 u)), by
      have := d3 u
      rw [pow_one] at this
      simp only [ev, ← Algebra.smul_def]
      exact this⟩
    ind := fun a => ((fr a).sub2 (Fin.castLE_injective (hRankLeM a))).det
    C := B, p := π
    det := fun a => by
      simp only [ev]
      exact ((algebraMap R.Ω L).map_det _).symm.trans_ne ((_root_.map_ne_zero _).2 (b2 a))
    ne := Option.rec hPiEval fun s => (hPiSpec _ _).trans_ne (mul_ne_zero hPiEval (mul_ne_zero (hEtaNeZero _) fun z => C1 _
      (det_eq_zero_of_row_eq_zero s.2 (Fintype.linearIndependent_iff.1 (fr s.1).toTensor2 _ z))))
    prop := fun a J J' => by simpa only [ev, Algebra.smul_def] using first_index_card_le_two_pow_T a J J'
    deg := ⟨fun a l μ => (c1 a l μ).trans (le_tower3 _ hm), d1, b1, fun o => le_T_of_le_T (hPiDeg o)⟩
    reg := fun a J => by rw [hPiSpec, mul_div_cancel_left₀ _ hPiEval]; exact hEtaReg a J }⟩

end
end DynamicalHeightDescent.P.EqualityExpansion
