/- Reading edition
Expresses the coordinates of a product period point as a scaled product of normalized
coordinates, and shows that suitable product tuples lie in a bounded relation block.
-/

import P.MixedShimura.S.SpecializationOfIntegerRelations

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.periodMatrix3
open Siegel2 Matrix MvPolynomial ZilberPink3
open GrowthBounds (ScaleAtLeast65536 E IsCutOutByHomogeneousEquations CoordDual Le le_E_succ_of_Le le_E_one_of_Le le_E E_mono_index E_comp)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] MixedShimura2.co GrowthBounds.E
variable (hRelation3 : BoundedRelationPrimeExtension) (hStepAux5 : F.GenericPointOverCountable) (p1 : FrobeniusProjectiveFiltration.hMulBound6) {j M M' R v : ℕ} (hRBound19 : GrowthBounds.ScaleAtLeast65536 R) (hM : 0 < M') (blockSumEmbedding : ThetaFamilyStructure g r M' (admissibleFamilies g M'))
  (eq : hasEliminationPolynomials g r M' R) (c0 : 8 * M' ^ 2 ≤ R) {π : Fin j → PreservesUpper (g * j) (r * j) M' → PreservesUpper g r M'}
  (hπ : ∀ p : Fin j → CoordinateFamily (g + r), (∀ i, p i ∈ siegelBlockMatrices g r) →
    shiftedVertexProduct j p ∈ siegelBlockMatrices (g * j) (r * j) ∧ ∀ k, co M' (shiftedVertexProduct j p) k = ∏ i, co M' (p i) (π i k))
  {ι : PreservesUpper g r M → PreservesUpper g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {c₀ : PreservesUpper g r M} {I : Fin v → PreservesUpper g r M}
include hπ in
theorem coord_product_eq_smul_prod {p : Fin j → CoordinateFamily (g + r)} {c : PreservesUpper g r M'} (hp : ∀ i, p i ∈ siegelBlockMatrices g r ∧ co M' (p i) c ≠ 0) :
    co M' (shiftedVertexProduct j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.embed2 (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem bounded_of_perm_expansion2 (p1 : FrobeniusProjectiveFiltration.hMulBound6) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : HasPermutationExpansion f Z (2 ^ Z)) : BoundedWittIndex Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include hRelation3 hStepAux5 p1 hRBound19 hM blockSumEmbedding eq c0 hπ hι
theorem shiftedVertexProduct_mem_blockTest (al : ∀ T ∈ siegelBlockMatrices g r, IsRatioAlgebraic F.AlgNumbers (co M T) (co M' T)) {e w : ℕ} {f : PreservesUpper g r M → (Option (Fin v) → ℂ) → ℂ}
    (hf : ∀ c, ProductDatumExists e (f c)) (t : PreservesUpper g r M → ℂ) (hw : Fintype.card (PreservesUpper g r M) * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card (PreservesUpper g r M') ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (finiteness_branch_of_auxiliary_results : 1 + (v + 1) * e ≤ R) (slotLabels : 1 + j ≤ R)
    {p : Fin j → CoordinateFamily (g + r)} (hp : ∀ i, p i ∈ siegelBlockMatrices g r ∧ co M (p i) c₀ ≠ 0 ∧ ∀ c,
      f c (fun o => o.elim (F.embed2 (co M) c₀ (p i) c) fun l => F.embed2 (co M) c₀ (p i) (I l)) = 0 ∧
      f c (fun o => o.elim (t c) fun l => F.embed2 (co M) c₀ (p i) (I l)) ≠ 0) :
    shiftedVertexProduct j p ∈ blockTest (g * j) (r * j) M' w (E 2 R) := by
  classical
  have hCoordEq : ∀ T k, F.embed2 (co M) c₀ T k = F.embed2 (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.embed2, hι]
  have hp' : ∀ i, p i ∈ siegelBlockMatrices g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨(hp i).1, hι _ _ ▸ (hp i).2.1⟩
  refine ⟨(hπ p fun i => (hp i).1).1, fun cc => ?_⟩
  choose P d1 d2 using hf
  choose a ha using fun c => exists_monomial_expansion6 (d1 c)
  simp only [d2, ha, hCoordEq] at hp
  obtain ⟨u, hu⟩ : ∃ u, u = fun l => ∏ i, F.embed2 (co M') (ι c₀) (p i) (π i (cc l)) := ⟨_, rfl⟩
  have hCountableField := countable_algClosureAdjoin (K := F.AlgNumbers) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : algebraicClosureAdjoin F.AlgNumbers (Set.range t ∪ Set.range u) = K at hCountableField
  have hKAlgClosed : IsAlgClosed K := hK ▸ inferInstance
  have htMem : ∀ c, t c ∈ K := fun c => hK ▸ mem_algClosureAdjoin_of_mem (Or.inl ⟨c, rfl⟩)
  have huMem : ∀ c, u c ∈ K := fun c => hK ▸ mem_algClosureAdjoin_of_mem (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 hCountableField).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases exists_lift_preserving_relations hRelation3 hStepAux5 hRBound19 hM blockSumEmbedding eq c0 (α₀ := Empty) (α := Fin (w + 2)) (β := Option (PreservesUpper g r M × (Option (Fin v) → Fin (e + 1))))
    (by simp; omega) (by simp only [Fintype.card_option, Fintype.card_prod (PreservesUpper g r M), Fintype.card_fun, Fintype.card_fin]; omega)
    K (ι c₀) Empty.elim (s • u) (fun o => o.elim s fun x => a x.1 x.2) hp' with ⟨F, f1, f2, y, hEval32⟩ | ⟨a', b', p', h1, h2, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) F) = aeval (Sum.elim Empty.elim x) F :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    obtain ⟨F', x⟩ := exists_homogeneous_on_line (f := rename (Sum.elim Empty.elim id) F) (fun z => hEval32 (by rw [← ev, z, map_zero]))
      (bounded_of_perm_expansion2 p1 fun x ρ hRho y2 => by rw [ev]; exact f1 _ ρ hRho (by rintro (i | i); exacts [i.elim, y2 i])) (u := u)
      (fun x => by_contra fun z => hs (mem_alg_closed_of_is_algebraic (isAlgebraic_of_vanish_nonvanish (IsPolynomialOver.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) F)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (IsPolynomialOver.coord3 _).mul (IsPolynomialOver.coord3 _))
        huMem (t := x) ((eval_map_int_cast_eq_aeval2 _ _).trans ((ev _).trans f2)) fun y => z ((eval_map_int_cast_eq_aeval2 _ _).symm.trans y))))
      (∏ i, co M' (p i) (ι c₀))
    exact ⟨F', by rw [coord_product_eq_smul_prod hπ hp']; rw [hu] at x; exact x⟩
  exfalso
  generalize hL : algebraicClosureAdjoin K (Set.range (Sum.elim b' fun x : Fin j × Fin v => F.embed2 (co M') (ι c₀) (p' x.1) (ι (I x.2)))) = L
  have hLAlgClosed : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' o ∈ L := fun o => hL ▸ mem_algClosureAdjoin_of_mem ⟨.inl o, rfl⟩
  have hRatioMem : ∀ i c, co M (p' i) c / co M (p' i) c₀ ∈ L := fun i c => by
    rw [hι, hι]
    refine mem_alg_closed_of_is_algebraic (isAlgebraic_of_vanish_nonvanish (IsPolynomialOver.sum2 Finset.univ fun m => (IsPolynomialOver.const (bL (some (c, m)))).mul
      (IsPolynomialOver.abelianProd Finset.univ fun o => definedOver_pow (IsPolynomialOver.coord3 o) (m o))) (x := fun l => F.embed2 (co M') (ι c₀) (p' i) (ι (I l)))
      (fun l => hL ▸ mem_algClosureAdjoin_of_mem ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => ((hp i).2.2 c).2 ?_)
    · have key := h3 _ (HasBoundedIntegerCoefficients.sum2 Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((IsUnitHeightPolyFun.coord3 (Sum.inr (Sum.inl (some (c, m))))).mul
        (IsUnitHeightPolyFun.abelianProd Finset.univ fun o : Option (Fin v) => (IsUnitHeightPolyFun.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, ι c))))
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o <;> exact IsUnitHeightPolyFun.coord3 _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using finiteness_branch_of_auxiliary_results)) (by simpa using c2))
      simp only [intStep, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key ((hp i).2.2 c).1
    · have key := h4 _ (IsPolynomialOver.sum2 Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (IsPolynomialOver.coord3 (Sum.inr (Sum.inl (some (c, m))))).mul
        (IsPolynomialOver.abelianProd Finset.univ fun o : Option (Fin v) => definedOver_pow (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, ι (I l))))) (by cases o; exacts [IsPolynomialOver.const (htMem c), IsPolynomialOver.coord3 _]) (m o)))
      simp only [intStep, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (HasBoundedIntegerCoefficients.sub2 ((IsUnitHeightPolyFun.coord3 (Sum.inl (Sum.inr l))).mono (by omega)) (((IsUnitHeightPolyFun.coord3 (Sum.inr (Sum.inl none))).mul
        (IsUnitHeightPolyFun.abelianProd Finset.univ fun i => IsUnitHeightPolyFun.coord3 (Sum.inr (Sum.inr (i, π i (cc l)))))).mono (by simpa using slotLabels)) (by omega))
    simp only [intStep, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [hu]; exact sub_self _))]
    refine mul_mem (bL _) (prod_mem fun i _ => mem_alg_closed_of_is_algebraic (is_algebraic_of_subfield_le (ratioField_le_of_ratios_mem (algebraic_numbers_le_alg_closed L) fun c c' => ?_) (al _ (h2 i).1 _ _)))
    rw [← div_div_div_cancel_right₀ (hι _ _ ▸ (h2 i).2 : co M (p' i) c₀ ≠ 0)]
    exact div_mem (hRatioMem i _) (hRatioMem i _)
  rw [← hL] at mem
  have := card_le_of_algebraic_independent h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod (PreservesUpper g r M), Fintype.card_prod (Fin j),
    Fintype.card_fun, Fintype.card_fin] at this
  omega

end MixedShimura2.periodMatrix3
