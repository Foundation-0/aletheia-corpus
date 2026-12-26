/- Reading edition
Gives a second version of the universal coefficient polynomial. It evaluates the
polynomial, recovers bounded degree polynomials, bounds its complexity, and uses these
facts in a derivative height assembly.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.A.ArithmeticReductionPropositions
import P.AdditionalResults.A.AffineWeightedSystemHeightBounds
set_option autoImplicit false

namespace ValuationHeights3.P
end ValuationHeights3.P
namespace DynamicalHeightDescent.P
open ValuationHeights3 ValuationHeights3.P
variable [HeightEliminationData]
open MvPolynomial BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta Sum
open Fintype (card)
noncomputable section
namespace SymbolSet
variable {σ K Λ A B : Type} {g : ℕ}
theorem map_aeval15 [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (t : σ → A) (H : MvPolynomial σ ℤ) :
    φ (aeval t H) = aeval (fun i => φ (t i)) H := by
  rw [map_aeval, aeval_eq_eval₂Hom]
  exact congrArg (eval₂Hom · _ H) (Subsingleton.elim _ _)
theorem vectorToMatrix [Field A] [Fintype σ] [Fintype K] (O : ValuationSubring A) (y : σ → A) (e : K ≃ σ) : maxValuation2 O (fun k => y (e k)) = maxValuation2 O y :=
  le_antisymm (Finset.sup_le fun k _ => Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ _))
    (Finset.sup_le fun i _ => (congrArg (O.valuation <| y ·) (e.apply_symm_apply i)).ge.trans
      (Finset.le_sup (f := fun k => O.valuation (y (e k))) (Finset.mem_univ _)))
variable [Fintype σ] [DecidableEq σ]
def toExponent2 (μ : σ → Fin (g + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => μ i
def fourPermutations (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : MvPolynomial (K ⊕ Λ) ℤ := ∑ μ, X (inr (i μ)) * ∏ s, X (inl (e s)) ^ (μ s : ℕ)
theorem aeval_universal_polynomial [CommRing A] [Algebra ℤ A] (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) (w : K → A) (m : Λ → A) :
    aeval (Sum.elim w m) (fourPermutations e i) = ∑ μ, m (i μ) * ∏ s, w (e s) ^ (μ s : ℕ) := by simp [fourPermutations]
theorem ex [Field A] [CharZero A] {π : MvPolynomial σ ℚ} (h : π.totalDegree ≤ g) (w : σ → A) :
    ∑ μ : σ → Fin (g + 1), (π.coeff (toExponent2 μ) : A) * ∏ s, w s ^ (μ s : ℕ) = aeval w π := by
  rw [aeval_def, eval₂_eq', Finset.sum_subset (s₂ := Finset.univ.image (toExponent2 (g := g))) (fun d m => Finset.mem_image.2 ⟨fun i => ⟨d i,
    Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree π i).trans h))⟩, Finset.mem_univ _,
      Finsupp.ext fun _ => rfl⟩) fun d _ n => by rw [notMem_support_iff.1 n, map_zero, zero_mul],
    Finset.sum_image fun _ _ _ _ h => _root_.funext fun i => Fin.ext (DFunLike.congr_fun h i)]
  rfl
theorem lexKey (h : card σ ≤ g) : Le 3 (T 0 g) (card (σ → Fin (g + 1))) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact ((Le.pairSub (self_le_T 0 g)).add .discriminant_estimates_le_bound).pow (.pairSub (le_tower3 0 h))
theorem bounded_universal_polynomial (h : card σ ≤ g) (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : Bounded2 (T 4 g) (fourPermutations e i) :=
  have x : ∀ o, Bounded2 1 (X o : MvPolynomial (K ⊕ Λ) ℤ) := (shiftedVertexProduct _ σ 0 0 0 0).2.2.1
  (shiftedVertexProduct _ σ _ _ _ 0).1 (boostedConfig 4 0 ((Le.add .discriminant_estimates_le_bound ((Le.pairSub (le_tower3 0 h)).mul (.pairSub (self_le_T 0 g)))).add (lexKey h)))
    ((shiftedVertexProduct _ _ (1 + card σ * g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => (shiftedVertexProduct _ σ _ _ _ _).2.2.2.2.2.2.1 (x _)
      ((shiftedVertexProduct _ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun s _ => (shiftedVertexProduct _ σ _ g _ 0).1 ((mul_one _).trans_le (μ s).is_le)
        ((shiftedVertexProduct _ σ 1 0 _ 0).2.2.2.2.2.2.2.1 (x _) _)).2).1
end SymbolSet
open SymbolSet
attribute [local irreducible] T W in
theorem affine_height_comparison_of_uniform_bound (ht : uniformHeightOrSubspace) : AffineHeightComparison := fun L κ B₀ A₁ A₂ ι 𝒜 τ ρ _ _ _ _ _ _ _ _ _ _ _ n g e D w S π₁ π₂ F p q s b dg cr weightedBlocks c e0 d₁ d₂ betaBasis bs hF hq hRangeSubset => by
  classical
  have c₂ : card (B₀ ⊕ κ) ≤ g := le_of_add_le_right weightedBlocks.2.1
  have c₁ : card B₀ ≤ g := le_of_add_le_left (Fintype.card_sum.ge.trans c₂)
  have hBoundedMono : ∀ {σ : Type} {a} {P : MvPolynomial σ ℤ}, Bounded2 a P → a ≤ T 9 g → Bounded2 (T 9 g) P := fun h l => (shiftedVertexProduct _ κ _ _ _ 0).1 l h
  let Λ := A₁ × (B₀ → Fin (g + 1)) ⊕ A₂ × (B₀ ⊕ κ → Fin (g + 1))
  let θ : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → MvPolynomial ((B₀ ⊕ κ) ⊕ Λ) ℤ :=
    Sum.elim (fun l => X (inl l)) (Sum.elim (fun a => fourPermutations inl fun μ => inl (a, μ)) fun a => fourPermutations id fun μ => inr (a, μ))
  have hThetaBounded : ∀ o, Bounded2 (T 4 g) (θ o) := by
    rintro (l | a | a)
    exacts [(shiftedVertexProduct _ κ _ _ _ 0).1 (le_trans (by decide) (large_T 4 g)) ((shiftedVertexProduct _ κ 0 0 0 0).2.2.1 _), bounded_universal_polynomial c₁ _ _, bounded_universal_polynomial c₂ _ _]
  let lam : Λ → ℚ := Sum.elim (fun a => (π₁ a.1).coeff (toExponent2 a.2)) fun a => (π₂ a.1).coeff (toExponent2 a.2)
  have e1 : ∀ o, aeval (Sum.elim w fun l => (lam l : L)) (θ o) =
      Sum.elim w (Sum.elim (fun a => aeval (w ∘ inl) (π₁ a)) fun a => aeval w (π₂ a)) o := by
    rintro (l | a | a)
    exacts [aeval_X _ _, (aeval_universal_polynomial _ _ _ _).trans (ex (d₁ a) (w ∘ inl)), (aeval_universal_polynomial _ _ _ _).trans (ex (d₂ a) w)]
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .pairSub (le_tower3 0 h)
  obtain ⟨mu, h1, h2⟩ := ht L _ Λ ι 𝒜 n (T 9 g) e D w S lam (fun a => aeval θ (F a)) (fun a => card (ρ a)) (fun _ => card τ)
    (fun a i => θ (inr (inr (p a ((Fintype.equivFin _).symm i))))) (θ (inr (inr q))) (fun a k => s a ((Fintype.equivFin τ).symm k)) cr
    ⟨weightedBlocks.1, le_tower3 9 weightedBlocks.2.1, fun l => (weightedBlocks.2.2 l).imp fun _ h => ⟨h.1, hBoundedMono h.2.1 (self_le_T 9 g), h.2.2⟩⟩ (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, add_assoc _ e]
      exact boostedConfig 6 0 ((((G 3 (by omega)).mul (lexKey c₁)).add ((G 3 (by omega)).mul (lexKey c₂))).add (G 5 (by omega)))) e0
    (fun a => hBoundedMono ((shiftedVertexProduct _ _ g _ _ 0).2.2.2.2.2.2.2.2.2.2.2.1 (betaBasis a) θ hThetaBounded)
      (boostedConfig 2 4 ((Le.pairSub (self_le_T 4 g)).add ((Le.pairSub (self_le_T 4 g)).mul (.pairSub le_rfl)))))
    (hBoundedMono (hThetaBounded _) (T_mono (by omega) le_rfl)) (fun a => ⟨fun _ => hBoundedMono (hThetaBounded _) (T_mono (by omega) le_rfl), fun _ => hBoundedMono (bs _ _) (self_le_T 9 g)⟩)
    (fun a => by rw [comp_aeval_apply, _root_.funext e1]; exact hF a) ((e1 _).trans_ne hq) fun a i => by
      rw [e1, e1, _root_.funext fun O => vectorToMatrix O (fun k => aeval w (s a k)) (Fintype.equivFin τ).symm]
      exact hRangeSubset a _
  refine ⟨fun a => ∑ μ, mu (inl (a, μ)) * ∏ t, (b t : Qbar) ^ (μ t : ℕ),
    fun x a => aeval (Sum.elim (fun l => ((Sum.elim b x l : BaseField) : Qbar)) mu) (θ (inr (inr a))), fun x u hu sp => ?_⟩
  have e2 : ∀ a, aeval (Sum.elim (fun l => ((Sum.elim b x l : BaseField) : Qbar)) mu) (aeval θ (F a)) = aeval u (F a) := fun a => by
    rw [comp_aeval_apply, hu]
    refine congrArg (aeval · _) (_root_.funext ?_)
    rintro (l | a | a)
    exacts [aeval_X _ _, aeval_universal_polynomial _ _ _ _, rfl]
  subst hu
  refine ⟨fun a => (e2 _).symm.trans (h1 _ sp a), fun H H1 ne hH => ?_⟩
  obtain ⟨h3, h4⟩ := h2 HeightEliminationData.K (Sum.elim b x) H _ dg H1
    (fun f z => (map_eq_zero (algebraMap BaseField Qbar)).1 ((map_aeval15 _ _ f).trans (sp f z))) ne fun l =>
    (SupplementaryConsequences.C.PolynomialHeightBounds.affineHeight_comp_embedding (algebraMap BaseField Qbar) _).ge.trans (le_of_eq_of_le (b := algebraicTupleLogHeight ![1, ((Sum.elim b x l : BaseField) : Qbar)])
      (congrArg algebraicTupleLogHeight (_root_.funext (Fin.forall_fin_two.2 ⟨map_one (algebraMap BaseField Qbar), rfl⟩))) (hH l))
  refine ⟨(e2 _).symm.trans_ne h3, fun a hA => ?_⟩
  have := h4 a (Finset.univ.map .inl) fun O o => (hA O fun l => o _ (Finset.mem_map_of_mem _ (Finset.mem_univ l))).imp fun ξ =>
    (vectorToMatrix O (fun k => aeval (Sum.elim b x) (s a k)) (Fintype.equivFin τ).symm).trans
  rw [Finset.card_map] at this
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg algebraicTupleLogHeight (_root_.funext fun i => ?_))
    (DerivationHeights.ProjPolynomial.affine_height_comp_le _ (Fintype.equivFin (ρ a)))) e.cast_nonneg) (this.trans (add_le_add ((SupplementaryConsequences.C.PolynomialHeightBounds.affineHeight_comp_embedding (algebraMap BaseField Qbar) _).ge.trans
      (le_of_eq_of_le (congrArg algebraicTupleLogHeight (_root_.funext fun i => map_aeval15 _ _ _)) (DerivationHeights.ProjPolynomial.affine_height_comp_le (fun k => aeval (fun l => ((Sum.elim b x l : BaseField) : Qbar)) (s a k))
        (Fintype.equivFin τ).symm))) le_rfl))
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end
end DynamicalHeightDescent.P
