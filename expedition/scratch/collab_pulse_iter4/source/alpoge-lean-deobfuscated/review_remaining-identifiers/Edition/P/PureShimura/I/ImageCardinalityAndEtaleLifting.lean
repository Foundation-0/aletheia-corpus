/- Reading edition
Bounds image cardinalities under maps constant on equivalence classes, adds
proportionality constraints to dimension-bounded sets, and assembles an effective lifting
statement.
-/

import P.PureShimura.G.GroupQuotientOptimalTransfer
import P.Siegel.C.CountableSubfieldClosure

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords.GradedForms
open Set Siegel2.F Siegel4.FiniteIndexZilberPink Siegel2.CountableSubfieldClosure
open MvPolynomial (C eval isHomogeneous_X isHomogeneous_C_mul_X)

variable {A κ B : Type} {Y V : Set A} {θ : A → κ → ℂ} {c δ w : ℕ}
theorem encard_image_le_of_count (h : SeparatedCountBound θ c V) (f : A → B) (k : ∀ p ∈ V, ∀ q ∈ V, Siegel2.NonzeroScalarProportional (θ p) (θ q) → f p = f q) : (f '' V).encard ≤ c := by
  obtain ⟨s, l, b⟩ := exists_subset_bijOn V f
  rw [← b.image_eq, b.injOn.encard_image]
  by_contra n
  obtain ⟨t, u, e⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 n))
  lift t to Finset A using finite_of_encard_eq_coe (k := c + 1) e
  have := h t (u.trans l) fun p a q d r => b.injOn (u a) (u d) (k p (l (u a)) q (l (u d)) r)
  rw [encard_coe_eq_coe_finsetCard] at e
  norm_cast at e; omega
theorem eval2 (ne : ∀ x ∈ Y, θ x ≠ 0) (h : CutOutInWeight2 Y θ δ V) (c₀ : κ) (j : Fin w → κ) (t : Fin w → ℂ) :
    CutOutInWeight2 Y θ (δ + 1) {x ∈ V | ∀ i, θ x (j i) = t i * θ x c₀} := by
  obtain ⟨T, h, rfl⟩ := h
  refine ⟨{Q | ∃ o, (∃ P ∈ T, Q = P * .X o) ∨ ∃ i, Q = .X o ^ δ * (.X (j i) - C (t i) * .X c₀)}, ?_, Subset.antisymm ?_ fun x ⟨m, u⟩ => ?_⟩
  · rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [(h P m).mul (isHomogeneous_X ℂ o), (MvPolynomial.isHomogeneous_X_pow o δ).mul ((isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _))]
  · rintro x ⟨⟨m, u⟩, v⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [by simp [u P m], by simp [v i]]
  obtain ⟨o, (z : θ x o ≠ 0)⟩ := Function.ne_iff.1 (ne x m)
  exact ⟨⟨m, fun P k => by simpa [z] using u _ ⟨o, .inl ⟨P, k, rfl⟩⟩⟩, fun i => by simpa [z, sub_eq_zero] using u _ ⟨o, .inr ⟨i, rfl⟩⟩⟩

theorem optimalCount_holds : OptimalCountReduction := fun aut isAut_one_add_ad_grade_two n1 hTensor hLower p2 hGrowthBound hImageCondition A κ _ X θ 𝒯 specialSet sp hKernelTestBounds ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨Fintype.card (Σ w : Fin (Siegel2.F.dim X (coordForm θ) X + 1), κ × (Fin w → κ)) * c, fun V v => ?_⟩
  obtain ⟨-, -, -, hGrowthWitness, N⟩ := n1 A X (coordForm θ) (hTensor A κ X θ 𝒯 M).1
  have hVRepresentation : Siegel2.F.Closed2 X (coordForm θ) V := let ⟨T, a, e⟩ := v; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((hLower A κ X θ).1 V hVRepresentation).1
  obtain ⟨K, hKCountable, hKAlgClosed, hZetaMemK, hClosureLeK⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := countable_closure_finset (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, countable_algebraicClosure _, isAlgClosed_algebraicClosure _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ formsOver θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => hClosureLeK (b m), d⟩
  obtain ⟨-, a3, hGrowthConclusion⟩ := hGrowthBound A κ X θ 𝒯 specialSet sp hKernelTestBounds ζ M S
  have hSubspaceOverK := (p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K hKAlgClosed
  have hMemOwnFiber : ∀ p ∈ X, p ∈ Siegel2.F.pointClosureOver X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  choose t ht using (aut K hKCountable).2
  refine encard_le_card_mul_of_cover (S := fun i => Siegel2.F.pointClosureOver X θ K '' {p ∈ {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} |
    ¬ Siegel2.F.IsOptimalAt X θ sp {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} p}) (fun i => encard_image_le_of_count (h _ (eval2 M.ne v _ _ _)) _ fun p a q b r =>
      (((hGrowthConclusion (.refl ℂ) rfl).2 p q ⟨subset_of_closed3 hVRepresentation a.1.1, subset_of_closed3 hVRepresentation b.1.1, r⟩).2 K fun _ _ => rfl).1.symm) fun W w => ?_
  obtain ⟨p, m, l⟩ := (p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 hKCountable)
  have hFiberAux := subset_of_closed3 w.1.1 m
  have lw : Siegel2.F.pointClosureOver X θ K p = W := by_contra fun n => by
    have lt : W ⊂ Siegel2.F.pointClosureOver X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (hSubspaceOverK p hFiberAux).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (hSubspaceOverK p hFiberAux).1 lt
    rw [(a3 K hKAlgClosed p hFiberAux).2 W m l, (a3 K hKAlgClosed p hFiberAux).2 _ (hMemOwnFiber p hFiberAux) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p hFiberAux)
  obtain ⟨j, hj⟩ := (((hSubspaceOverK p hFiberAux).2 c₀ c0).2 (Siegel2.F.dim X (coordForm θ) W)).1 (by rw [lw])
  obtain ⟨σ, hSigmaSpec, hSigmaSpec10⟩ := (isAut_one_add_ad_grade_two K hKCountable).1 _ _ _ hj (ht _)
  obtain ⟨q, hQOrbit, -⟩ := S.is_galois_of_algebraic_alg_closed σ (hSigmaSpec ζ hZetaMemK) p hFiberAux
  obtain ⟨a, a0, pr⟩ := hQOrbit.2.2
  have hθ : ∀ c, θ q c = a * σ (θ p c) := fun c => by simpa using congrFun pr c
  have c1 : θ q c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero a0 ((map_ne_zero σ).2 c0)
  have hCoordsEqT : ∀ i, Siegel2.F.embed2 θ c₀ q (j i) = t _ i := fun i => Eq.trans (by
    simp only [Function.comp, Siegel2.F.embed2, hθ, map_div₀]; exact mul_div_mul_left _ _ a0) (hSigmaSpec10 i)
  obtain rfl : Siegel2.F.pointClosureOver X θ K q = W := (((hGrowthConclusion σ (hSigmaSpec ζ hZetaMemK)).2 p q hQOrbit).2 K hSigmaSpec).1.trans lw
  have hImageConclusion := hImageCondition A κ X θ 𝒯 specialSet sp hKernelTestBounds ζ M S K hKCountable hKAlgClosed V ⟨T, hT, e⟩ q hQOrbit.2.1 w c₀ j c1 ((funext hCoordsEqT : Siegel2.F.embed2 θ c₀ q ∘ j = _) ▸ ht _)
  simp only [hCoordsEqT] at hImageConclusion
  exact ⟨⟨⟨_, Nat.lt_succ_of_le (hGrowthWitness _ X (subset_of_closed3 w.1.1))⟩, c₀, j⟩, q, ⟨⟨w.2.1 (hMemOwnFiber q hQOrbit.2.1), fun i =>
    hCoordsEqT i ▸ (div_mul_cancel₀ _ c1).symm⟩, hImageConclusion⟩, rfl⟩

end PureShimura2.FiniteCoords.GradedForms
