/- Reading edition
Constructs a nonzero bounded homogeneous integer polynomial vanishing at scaled products
of coordinates, given algebraic relations satisfied by tuples and explicit size
conditions.
-/

import P.MixedShimura.S.SpecializationOfIntegerRelations

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.BoxCombinatorics
open Siegel2 MixedShimura2 MixedShimura2.periodMatrix3 MvPolynomial ZilberPink3
open GrowthBounds (E)
attribute [local irreducible] GrowthBounds.E

theorem exists_ne_zero_homogeneous_poly_aeval_eq_zero (hRelation3 : BoundedRelationPrimeExtension) (hStepAux5 : F.GenericPointOverCountable) (p1 : FrobeniusProjectiveFiltration.hMulBound6) {κ : Type} [Fintype κ] {j R v e w : ℕ} (hRBound19 : GrowthBounds.ScaleAtLeast65536 R)
    {f : κ → (Option (Fin v) → ℂ) → ℂ} (hf : ∀ c, ProductDatumExists e (f c)) (t : κ → ℂ) (I : Fin v → κ)
    (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w) (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R)
    (finiteness_branch_of_auxiliary_results : 1 + (v + 1) * e ≤ R) (slotLabels : 1 + j ≤ R) {y : Fin j → κ → ℂ}
    (hp : ∀ i c, f c (fun o => o.elim (y i c) fun l => y i (I l)) = 0 ∧ f c (fun o => o.elim (t c) fun l => y i (I l)) ≠ 0)
    (cc : Fin (w + 2) → Fin j → κ) (s₀ : ℂ) : ∃ G : MvPolynomial (Fin (w + 2)) ℤ, G ≠ 0 ∧ BoundedWittIndex (E 2 R) G ∧
      (∃ k, G.IsHomogeneous k) ∧ aeval (s₀ • fun l => ∏ i, y i (cc l i)) G = 0 := by
  classical
  choose P d1 d2 using hf
  choose a ha using fun c => exists_monomial_expansion6 (d1 c)
  simp only [d2, ha] at hp
  generalize hu : (fun l => ∏ i, y i (cc l i)) = u
  have hCountableField := countable_algClosureAdjoin (K := F.AlgNumbers) ((Set.countable_range t).union (Set.countable_range u))
  generalize hK : algebraicClosureAdjoin F.AlgNumbers (Set.range t ∪ Set.range u) = K at hCountableField
  have hKAlgClosed : IsAlgClosed K := hK ▸ inferInstance
  have htMem : ∀ c, t c ∈ K := fun c => hK ▸ mem_algClosureAdjoin_of_mem (Or.inl ⟨c, rfl⟩)
  have huMem : ∀ c, u c ∈ K := fun c => hK ▸ mem_algClosureAdjoin_of_mem (Or.inr ⟨c, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, s ∉ K := by_contra fun hn => not_countable_complex
    ((Set.countable_coe_iff.1 hCountableField).mono fun s _ => not_not.1 fun z => hn ⟨s, z⟩)
  rcases exists_specialization_preserving_relations2 hRelation3 hStepAux5 hRBound19 (α₀ := Empty) (α := Fin (w + 2)) (β := Option (κ × (Option (Fin v) → Fin (e + 1))) ⊕ Fin j × κ)
    (by simp; omega) (by
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; omega)
    K Empty.elim (s • u) (Sum.elim (fun o => o.elim s fun x => a x.1 x.2) fun x => y x.1 x.2) with
    ⟨G, f1, f2, x₀, hCombined3⟩ | ⟨a', b', h1, h3, h4⟩
  · have ev : ∀ x : Fin (w + 2) → ℂ, aeval x (rename (Sum.elim Empty.elim id) G) = aeval (Sum.elim Empty.elim x) G :=
      fun x => by rw [aeval_rename]; congr 2; ext (i | i); exacts [i.elim, rfl]
    have hP1Applied := p1 _ (rename (Sum.elim Empty.elim id) G) (E 2 R) (2 ^ E 2 R) fun x ρ hRho y2 => by
      rw [ev]; exact f1 _ ρ hRho (by rintro (i | i); exacts [i.elim, y2 i])
    exact exists_homogeneous_on_line (f := rename (Sum.elim Empty.elim id) G) (fun z => hCombined3 (by rw [← ev, z, map_zero]))
      ⟨hP1Applied.1, fun m => by exact_mod_cast hP1Applied.2 m⟩ (u := u)
      (fun x => by_contra fun z => hs (mem_alg_closed_of_is_algebraic (isAlgebraic_of_vanish_nonvanish (IsPolynomialOver.ev (K := K)
        (P := MvPolynomial.map (Int.castRingHom ℂ) (rename (Sum.elim Empty.elim id) G)) (fun m => by
          rw [coeff_map]; exact intCast_mem K _) (e := fun x l => x none * x (some l)) fun _ => (IsPolynomialOver.coord3 _).mul (IsPolynomialOver.coord3 _))
        huMem (t := x) ((eval_map_int_cast_eq_aeval2 _ _).trans ((ev _).trans f2)) fun y => z ((eval_map_int_cast_eq_aeval2 _ _).symm.trans y)))) s₀
  exfalso
  generalize hL : algebraicClosureAdjoin K (Set.range (Sum.elim (fun o => b' (.inl o)) fun x : Fin j × Fin v => b' (.inr (x.1, I x.2)))) = L
  have hAlgClosed : IsAlgClosed L := hL ▸ inferInstance
  have bL : ∀ o, b' (.inl o) ∈ L := fun o => hL ▸ mem_algClosureAdjoin_of_mem ⟨.inl o, rfl⟩
  have hInrMem : ∀ i c, b' (.inr (i, c)) ∈ L := fun i c => by
    refine mem_alg_closed_of_is_algebraic (isAlgebraic_of_vanish_nonvanish (IsPolynomialOver.sum2 Finset.univ fun m => (IsPolynomialOver.const (bL (some (c, m)))).mul
      (IsPolynomialOver.abelianProd Finset.univ fun o => definedOver_pow (IsPolynomialOver.coord3 o) (m o))) (x := fun l => b' (.inr (i, I l)))
      (fun l => hL ▸ mem_algClosureAdjoin_of_mem ⟨.inr (i, l), rfl⟩) (t := t c) ?_ fun z => (hp i c).2 ?_)
    · have key := h3 _ (HasBoundedIntegerCoefficients.sum2 Finset.univ (fun m : Option (Fin v) → Fin (e + 1) => ((IsUnitHeightPolyFun.coord3 (Sum.inr (Sum.inl (some (c, m))))).mul
        (IsUnitHeightPolyFun.abelianProd Finset.univ fun o : Option (Fin v) => (IsUnitHeightPolyFun.pow (f := fun x => o.elim (x (Sum.inr (Sum.inr (i, c))))
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o <;> exact IsUnitHeightPolyFun.coord3 _) (m o)).mono
          (Nat.le_of_lt_succ (m o).2))).mono (by simpa using finiteness_branch_of_auxiliary_results)) (by simpa using c2))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key (hp i c).1
    · have key := h4 _ (IsPolynomialOver.sum2 Finset.univ fun m : Option (Fin v) → Fin (e + 1) => (IsPolynomialOver.coord3 (Sum.inr (Sum.inl (some (c, m))))).mul
        (IsPolynomialOver.abelianProd Finset.univ fun o : Option (Fin v) => definedOver_pow (f := fun x => o.elim (t c)
          fun l => x (Sum.inr (Sum.inr (i, I l)))) (by cases o; exacts [IsPolynomialOver.const (htMem c), IsPolynomialOver.coord3 _]) (m o)))
      simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
      exact key z
  have mem : ∀ l, a' l ∈ L := fun l => by
    have key := h3 _ (HasBoundedIntegerCoefficients.sub2 ((IsUnitHeightPolyFun.coord3 (Sum.inl (Sum.inr l))).mono (by omega)) (((IsUnitHeightPolyFun.coord3 (Sum.inr (Sum.inl none))).mul
        (IsUnitHeightPolyFun.abelianProd Finset.univ fun i => IsUnitHeightPolyFun.coord3 (Sum.inr (Sum.inr (i, cc l i))))).mono (by simpa using slotLabels)) (by omega))
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    rw [sub_eq_zero.1 (key (by rw [← hu]; exact sub_self _))]
    exact mul_mem (bL _) (prod_mem fun i _ => hInrMem i _)
  rw [← hL] at mem
  have := card_le_of_algebraic_independent h1 mem
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at this
  omega
end ShimuraComponentBounds.BoxCombinatorics
