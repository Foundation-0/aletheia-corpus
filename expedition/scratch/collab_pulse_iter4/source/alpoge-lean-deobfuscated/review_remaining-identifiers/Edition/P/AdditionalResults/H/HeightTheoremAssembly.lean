/- Reading edition
Assembles the main height statement from algebraicity, valuation integrality, local
approximation, homogeneous comparison, Jacobian place bounds, and one further imported
input.
-/

import P.AdditionalResults.T.TowerComparisonAndHeightReduction

set_option autoImplicit false
namespace ValuationHeights3.IntegralityBounds
open MvPolynomial BoundContext ArithmeticBackground Matrix DerivationHeights SupplementaryConsequences SupplementaryConsequences.C.Construction16 ArithmeticCore.V.Vojta NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] SupplementaryConsequences.slotDegree

theorem ht (al : AlgebraicDependenceBound4) (valuation5 : NullstellensatzBound) (lo : LocalLogApproximationAndSeparation) (sp : SpecialisationPreservesRelations) (hFixed33 : JacobianLogPlaceBound) (ms : PlacewiseHeightComparison) : uniformHeightOrSubspace := by
  intro L κ Λ ι 𝒜 _ _ _ _ _ _ _ n g e D w S lam F r l p q s c h k e0 hEAux hFSpec bp f q0 hQAux
  classical
  simp only [eval_compose_eq] at f q0 hQAux
  have g1 : 1 ≤ g := by omega
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  obtain ⟨U, Λ', _, _, mu, u, j, c1, c2, hMuProp, hSlotLabels, hSlotEq⟩ := exists_jacobian_ratio_unit_valuation al valuation5 lo (I := Σ a, Fin (r a) ⊕ Fin (l a)) lam (fun i => i.2.elim
    (fun t => ev w (fun l => (lam l : L)) (p i.1 t) / ev w (fun l => (lam l : L)) q) fun k => aeval w (s i.1 k)) c h
    (by simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]; omega) (by
      rintro ⟨a, i | i⟩
      · exact gramBound_of_ratio al h g1 lam ((bp a).1 i) hFSpec q0
      simpa only [ev_rename_inl, map_one, div_one, elim_inr] using gramBound_of_ratio al h g1 lam (bounded_rename42 ((bp a).2 i) inl) (bounded_mono184 g.zero_le bounded_one6) (by simp))
  choose k₀ hSlotEq using fun i : {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} =>
    hSlotEq ⟨i.1.1, inl i.1.2⟩ e _ (fun k => ⟨_, inr k⟩) e0 (div_ne_zero i.2 q0) (hQAux _ _)
  have wl : T 163 (T 6 (T (50 * T 8 g) (T 8 g))) ≤ W g := (encoding_of_combined_input le_rfl).trans (coeff_weight_le g)
  have hgLeT : g ≤ T 6 (T (50 * T 8 g) (T 8 g)) := (self_le_T 8 g).trans ((self_le_T _ _).trans (self_le_T _ _))
  generalize T 6 (T (50 * T 8 g) (T 8 g)) = G at c1 c2 wl hgLeT
  have a0 : ∀ j {a}, a ≤ G → Le j (T 0 G) a := fun j _ b => Le.pairSub (b.trans (self_le_T 0 G))
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ {P}, Bounded2 g P → Bounded2 (T 3 G) (ρ P)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m P, ev x m (ρ P) = ev x (m ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun b => bounded_mono184 (hgLeT.trans (self_le_T _ _)) (bounded_rename42 b _), fun x m P => aeval_rename_sum_map x m _ _ P⟩
  obtain ⟨numPoly, denPoly, hBounded, hSum⟩ : ∃ numPoly denPoly : Option U → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ β, Bounded2 (T 3 G) (numPoly β) ∧ Bounded2 (T 3 G) (denPoly β)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m β, ev x m (numPoly β) = ev (x ∘ S) m (of fun a i => pderiv (inl a) (u β i)).det ∧
        ev x m (denPoly β) = ev (x ∘ S) m (∏ i, u β i) := by
    have t := (Fintype.card_fin _).trans_le (n1.trans hgLeT)
    exact ⟨fun β => rename (Sum.map S id) _, fun β => rename (Sum.map S id) _, fun β => ⟨bounded_rename42 (bounded_mono184 (boostedConfig 3 0 ((a0 _ t).mul
      ((Le.mul (Le.discriminant_estimates_le_bound (a := 2)) (a0 _ le_rfl)).add (a0 _ t)))) (bounded_det5 fun a i => (shiftedVertexProduct _ Unit G G _ 0).2.2.2.2.2.2.2.2.1 (c2 β i) _)) _,
      bounded_rename42 (bounded_mono184 (boostedConfig 1 0 ((a0 _ t).mul (a0 _ le_rfl))) (bounded_sum_and_prod2 (c2 β)).2) _⟩, fun x m β => ⟨aeval_rename_sum_map x m _ _ _, aeval_rename_sum_map x m _ _ _⟩⟩
  have a3 : ∀ j {a}, a ≤ G → Le j (T 3 G) a := fun j _ b => Le.pairSub (b.trans (self_le_T 3 G))
  have hLeAll : ∀ j, Le j (T 3 G) (T 3 G) := fun j => Le.pairSub le_rfl
  have hMulBound := (a3 0 (show e ≤ G by omega)).mul (hLeAll 0)
  obtain ⟨coeffFam, secondFam, t1, t2, hFamSpec⟩ : ∃ (coeffFam : ∀ a, Option U → Fin (l a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ)
      (secondFam : ∀ a, Option U → Fin (r a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ), (∀ a β k, Bounded2 (T 8 G) (coeffFam a β k)) ∧
      (∀ a β i, Bounded2 (T 8 G) (secondFam a β i)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m a β i,
        (ev x m (denPoly β) ≠ 0 → ev x (m ∘ inl) (p a i) ≠ 0 → ev x m (secondFam a β i) ≠ 0) ∧ ∀ k, ev x m (coeffFam a β k) / ev x m (secondFam a β i) =
          (ev x m (numPoly β) / ev x m (denPoly β)) ^ e * aeval x (s a k) / (ev x (m ∘ inl) (p a i) / ev x (m ∘ inl) q) ^ e :=
    ⟨fun a β k => numPoly β ^ e * rename inl (s a k) * ρ q ^ e, fun a β i => denPoly β ^ e * ρ (p a i) ^ e, fun a β k =>
      bounded_mono184 (boostedConfig 3 3 ((hMulBound.add (a3 _ hgLeT)).add hMulBound.mono)) (bounded_mul50 (bounded_mul50 (bounded_pow3 (hBounded β).1 e) (bounded_rename42 ((bp a).2 k) _)) (bounded_pow3 (r1 hFSpec) e)),
      fun a β i => bounded_mono184 (boostedConfig 2 3 (hMulBound.add hMulBound)) (bounded_mul50 (bounded_pow3 (hBounded β).2 e) (bounded_pow3 (r1 ((bp a).1 i)) e)), fun x m a β i => by
        simp only [map_mul, map_pow, r2, ev_rename_inl, div_pow]
        exact ⟨fun y z => mul_ne_zero (pow_ne_zero _ y) (pow_ne_zero _ z), fun k => coordWeight _ _ _ _ _⟩⟩
  have hRatioEq := fun β => (hSlotLabels β).2.trans (congrArg₂ (· / ·) (hSum w _ β).1 (hSum w _ β).2).symm
  have hNumDenNe := fun β => div_ne_zero_iff.1 ((hRatioEq β).symm.trans_ne (hSlotLabels β).1)
  obtain ⟨subPoly, stepPoly, hOneLeY, y2⟩ : ∃ subPoly stepPoly : Fin (n + 1) × Bool → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ,
      (∀ b, Bounded2 (T 8 G) (subPoly b) ∧ Bounded2 (T 8 G) (stepPoly b)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m b,
        (x (S b.1) ≠ 0 → ev x m (stepPoly b) ≠ 0) ∧ ev x m (subPoly b) / ev x m (stepPoly b) = cond b.2 (x (S b.1)) (x (S b.1))⁻¹ := by
    have a := fun i : κ ⊕ Λ ⊕ Λ' => bounded_mono184 (g1.trans (hgLeT.trans (self_le_T 8 _))) (bounded_X8 i)
    have b := bounded_mono184 (T 8 G).zero_le (bounded_one6 (σ := κ ⊕ Λ ⊕ Λ'))
    refine ⟨fun b => cond b.2 (X (inl (S b.1))) 1, fun b => cond b.2 1 (X (inl (S b.1))), ?_, fun x m => ?_⟩ <;>
      rintro ⟨i, _ | _⟩ <;> simp [a, b, ev_X_inl]
  have hCardLe : card (Option U) ≤ G := le_of_add_le_left c1
  obtain ⟨discPoly, f1, f2⟩ : ∃ discPoly : MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, Bounded2 (T 8 G) discPoly ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m, ev x m discPoly ≠ 0 ↔
      (ev x (m ∘ inl) (F none) ≠ 0 ∧ ev x (m ∘ inl) q ≠ 0) ∧ ∀ β, ev x m (numPoly β) ≠ 0 ∧ ev x m (denPoly β) ≠ 0 :=
    ⟨_, bounded_mono184 (boostedConfig 3 3 (((hLeAll _).add (hLeAll _)).add ((a3 _ hCardLe).mul ((hLeAll _).add (hLeAll _)))))
      (bounded_mul50 (bounded_mul50 (r1 (hEAux none)) (r1 hFSpec)) (bounded_sum_and_prod2 fun β => bounded_mul50 (hBounded β).1 (hBounded β).2).2), fun x m => by
        simp only [map_mul, map_prod, r2, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]⟩
  obtain ⟨P0, p1, p2⟩ : ∃ P0 : (Σ a, Fin (r a)) → MvPolynomial (κ ⊕ Λ) ℤ, (∀ i, Bounded2 g (P0 i) ∧
      ev w (fun l => (lam l : L)) (P0 i) = 0) ∧ ∀ a i, ev w (fun l => (lam l : L)) (p a i) = 0 → P0 ⟨a, i⟩ = p a i := by
    refine ⟨fun i => if ev w (fun l => (lam l : L)) (p i.1 i.2) = 0 then p i.1 i.2 else 0, fun i => ?_, fun a i z => ite_eq_left z⟩
    beta_reduce
    split_ifs with z
    exacts [⟨(bp _).1 _, z⟩, ⟨busemann_zero_left, map_zero _⟩]
  have hCardSumLe : card (Λ ⊕ Λ') ≤ G + G := by rw [Fintype.card_sum]; omega
  obtain ⟨E, _, _, m, N, s1, hPlaceBound, hThetaBounds, s2, hIterates⟩ := exists_place_bounds_for_ratios al valuation5 sp (g := T 8 G) (ι := ι ⊕ Σ a, Fin (r a))
    (C := {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} × Option (Fin (n + 1) × Bool))
    (Z := fun c => Option (Option U × Fin (l c.1.1.1))) S (Sum.elim lam mu) (fun a => a.elim discPoly fun a =>
      ρ (a.elim (fun a => F (some a)) P0)) (fun _ => none) (fun c z => z.elim (c.2.elim (coeffFam _ none (k₀ c.1)) subPoly) fun z => coeffFam _ z.1 z.2)
    (fun c z => z.elim (c.2.elim (secondFam _ none c.1.1.2) stepPoly) fun z => secondFam _ z.1 c.1.1.2)
    (bounded_rep_mono h (hgLeT.trans (self_le_T _ _))) (g1.trans (hgLeT.trans (self_le_T _ _))) (hCardSumLe.trans (boostedConfig 1 0 ((a0 _ le_rfl).add (a0 _ le_rfl)))) (by
      rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      refine boostedConfig 3 0 ((a0 _ ((Fintype.card_subtype_le _).trans ?_)).mul (((a0 _ (n1.trans hgLeT)).mul Le.discriminant_estimates_le_bound).add Le.discriminant_estimates_le_bound))
      simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib] at k ⊢
      omega) (fun c => by
      have := Finset.single_le_sum (f := fun a => r a + l a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c.1.1.1)
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
      exact boostedConfig 2 0 (((a0 _ hCardLe).mul (a0 _ (by omega))).add Le.discriminant_estimates_le_bound)) (by
      rintro (_ | a | i)
      exacts [f1, bounded_mono184 (le_T_of_le_T le_rfl) (r1 (hEAux (some a))), bounded_mono184 (le_T_of_le_T le_rfl) (r1 (p1 i).1)]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim, t1, t2, hOneLeY, and_self]) (by
      rintro (_ | a | i) <;> simp only [Option.elim, elim_inl, elim_inr, r2]
      exacts [iff_of_false ((f2 _ _).2 ⟨⟨fun z => (f none).1 z rfl, q0⟩, hNumDenNe⟩) (· rfl), iff_of_true ((f (some a)).2 nofun) nofun,
        iff_of_true (p1 i).2 nofun]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim]
      exacts [(hFamSpec _ _ _ _ _).1 (hNumDenNe _).2 i.2, (hFamSpec _ _ _ _ _).1 (hNumDenNe _).2 i.2, (y2 _ _ b).1 (h.1.ne_zero b.1),
        (hFamSpec _ _ _ _ _).1 (hNumDenNe _).2 i.2]) (by
      rintro ⟨i, b⟩ O o z
      have := hSlotEq i O o fun β k => by
        have := z (some (β, k))
        simp only [Option.elim, (hFamSpec w _ _ _ _).2, ← hRatioEq] at this
        exact this
      rcases b with _ | ⟨b, _ | _⟩ <;> simp only [Option.elim, (hFamSpec w _ _ _ _).2, ← hRatioEq, (y2 w _ _).2, cond, map_inv₀, this.2, inv_one]
      exact this.1)
  clear hSlotLabels hSlotEq hRatioEq hNumDenNe t1 t2 hBounded r1
  have σ : E →+* Qbar := (IsAlgClosed.lift : E →ₐ[ℚ] Qbar)
  refine ⟨σ ∘ m ∘ inl, fun x y a => (r2 x (σ ∘ m) _).symm.trans (s2 _ σ x y (inl a)), fun x H y z hx => ?_⟩
  obtain ⟨ξ, x1, hEvalEq⟩ : ∃ ξ : κ → E, (∀ i, (x i : E) = ξ i) ∧ ∀ P : MvPolynomial κ ℤ, ((aeval x P : ℚ) : E) = aeval ξ P :=
    ⟨_, fun _ => rfl, ringHom_aeval4 (Rat.castHom E) x⟩
  have hEvalSum : ∀ P, aeval (Sum.elim (fun i => (x i : Qbar)) (σ ∘ m ∘ inl)) P = σ (ev ξ (m ∘ inl) P) := fun P => ((map_aeval_sum_elim σ _ _ P).trans
    (by rw [show σ ∘ ξ = fun i => (x i : Qbar) from _root_.funext fun i => (congrArg σ (x1 i)).symm.trans (map_ratCast σ _)]; rfl)).symm
  have hHeightLe : ∀ i, SupplementaryConditions.logHouse ![1, ξ i] ≤ H := fun i => ((congrArg SupplementaryConditions.logHouse (_root_.funext (Fin.forall_fin_two.2
    ⟨(map_one _).symm, (x1 i).symm⟩))).trans (SupplementaryConditions.logHouse_comp_ringHom (Rat.castHom E) ![1, x i])).trans_le (hx i)
  have H0 := (SupplementaryConditions.logHouse_nonneg2 _).trans (hx (S 0))
  replace y : Specialises2 w ξ := fun P v => by rw [← hEvalEq, y P v, Rat.cast_zero]
  replace z : ¬Exceptional2 (W g) (ξ ∘ S) := fun ⟨P, a, b, v⟩ => z ⟨P, a, b, by
    rwa [← aeval_rename, ← hEvalEq, Rat.cast_eq_zero, aeval_rename] at v⟩
  have l1 : T 120 (T 8 G) ≤ T 129 G := encoding_of_combined_input le_rfl
  obtain ⟨v0, v1⟩ := hIterates ξ y fun v => z (bounded_relation_mono4 v ((le_T_of_le_T l1).trans wl))
  replace v0 := (f2 ξ m).1 v0
  refine ⟨by rw [hEvalSum]; exact (map_ne_zero σ).2 v0.1.1, fun a β hβ => ?_⟩
  rw [_root_.funext fun i => hEvalSum (p a i), show algebraicTupleLogHeight (fun i => σ (ev ξ (m ∘ inl) (p a i))) = SupplementaryConditions.logHouse fun i =>
    ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q from (SupplementaryConsequences.C.PolynomialHeightBounds.affineHeight_comp_embedding σ fun i => ev ξ (m ∘ inl) (p a i)).trans
      ((SupplementaryConditions.logHouse_smul _ (inv_ne_zero v0.1.2)).symm.trans (congrArg _ (_root_.funext fun i => (div_eq_inv_mul _ _).symm))),
    show SupplementaryConditions.logHouse (fun k => aeval x (s a k)) = SupplementaryConditions.logHouse fun k => aeval ξ (s a k) from
      (SupplementaryConditions.logHouse_comp_ringHom (Rat.castHom E) _).symm.trans (congrArg _ (_root_.funext fun k => hEvalEq (s a k)))]
  have u0 : ∀ β i, ev (ξ ∘ S) m (u β i) ≠ 0 := fun β i => Finset.prod_ne_zero_iff.1
    (((hSum ξ m β).2.trans (map_prod _ _ _)).symm.trans_ne (v0.2 β).2) i (Finset.mem_univ i)
  have u1 : ∀ i, ev (ξ ∘ S) m (u none i) = ξ (S i) := fun i => by rw [hMuProp]; exact ev_X_inl _ _ _
  replace v1 := fun i (γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q ≠ 0) b => v1 (⟨⟨a, i⟩, fun t => (div_ne_zero_iff.1 γ).1 (by
      rw [← p2 a i t, ← r2]; exact s2 E (.id E) ξ y (inr ⟨a, i⟩))⟩, b) (by
    have := fun β => (hFamSpec ξ m a β i).1 (v0.2 β).2 (div_ne_zero_iff.1 γ).1
    rcases b with _ | b <;> rintro (_ | z)
    exacts [this none, this z.1, (y2 ξ m b).1 ((u1 _).symm.trans_ne (u0 _ _)), this z.1])
  simp only [Option.forall, Prod.forall, Bool.forall_bool, Option.elim, cond, (hFamSpec ξ m a _ _).2, (y2 ξ m _).2, ← u1] at v1
  have ci := fun i γ (P : InfinitePlace E) => exists_infinite_place_bound γ P hPlaceBound (j := fun β => ev ξ m (numPoly β) / ev ξ m (denPoly β))
    (s := fun k => aeval ξ (s a k)) fun t => (v1 i γ).1.1 P ⟨t _ _, t _, fun _ => t _⟩
  by_cases γ : (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) = 0
  · rw [γ, SupplementaryConditions.log_house_zero, mul_zero]
    exact add_nonneg (SupplementaryConditions.logHouse_nonneg2 _) (by positivity)
  obtain ⟨k, hkNe⟩ : ∃ k, aeval ξ (s a k) ≠ 0 := by
    obtain ⟨i, γ⟩ := Function.ne_iff.1 γ
    obtain ⟨_, k, t⟩ := ci i γ (Classical.arbitrary _)
    exact ⟨k, fun z => (pow_pos (InfinitePlace.pos_iff.2 γ) e).not_ge (by rwa [z, map_zero, mul_zero, mul_zero] at t)⟩
  have J := fun β => div_ne_zero (v0.2 β).1 (v0.2 β).2
  refine (ms E _ _ β _ _ (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) (fun k => aeval ξ (s a k)) (fun i => ξ i)
    (fun β => ev ξ m (numPoly β) / ev ξ m (denPoly β)) (fun β i => ev (ξ ∘ S) m (u β i)) e N _ e0 hPlaceBound (Function.ne_iff.2 ⟨k, hkNe⟩)
    (fun β => ⟨J β, u0 β⟩) (fun P i => ?_) (fun P i => ?_) (fun P t => ?_) (hFixed33 E _ _ _ _ m (ξ ∘ S) u H
      (le_trans (b := G + G + (G + G)) (by omega) ((boostedConfig 2 0 (((a0 _ le_rfl).add (a0 _ le_rfl)).add
        ((a0 _ le_rfl).add (a0 _ le_rfl)))).trans (self_le_T 120 (T 8 G)))) s1 (fun β i => bounded_mono184 ((self_le_T _ _).trans (self_le_T _ _)) (c2 β i)) H0
      (fun i => hHeightLe _) (fun v => z (bounded_relation_mono4 v ((encoding_of_combined_input l1).trans wl))) _ _ (fun _ _ => rfl) fun β =>
        ⟨J β, (congrArg₂ (· / ·) (hSum ξ m β).1 (hSum ξ m β).2).trans (det_map_div_eq2 (ev (ξ ∘ S) m) _ _).symm⟩)).trans ?_
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne']; positivity⟩
    exact ci i γ P
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · have := mul_pos (pow_pos (FinitePlace.pos_iff (w := P).2 (J none)) e) (FinitePlace.pos_iff (w := P).2 hkNe)
      exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne', mul_zero]; exact ⟨this.le, fun _ => .inr this⟩⟩
    exact exists_place_dominant_term γ P fun t => ⟨(v1 i γ).1.2 P ⟨t _ _, t _, fun _ => t _⟩, fun b => ⟨fun z => ((v1 i γ).2 b).2.2 P ⟨z, t _, fun _ => t _⟩,
      fun z => ((v1 i γ).2 b).1.2 P ⟨z, t _, fun _ => t _⟩⟩⟩
  · have : Nonempty (Fin (l a)) := ⟨k⟩
    obtain ⟨η, b⟩ := hβ ((Corresponds P).comap (Rat.castHom E)) fun i b => (congrArg P (x1 i)).trans_le (t ⟨i, b⟩)
    exact ⟨η, by simpa only [hEvalEq] using iSup_place_eq_pow_of_valuation P (fun _ => Iff.rfl) b⟩
  have hSumLe := Finset.sum_le_card_nsmul Finset.univ _ H fun (i : β) _ => hHeightLe i
  have hTBound : T 30 (T 120 (T 8 G)) + 3 * N ≤ W g := (boostedConfig 2 160 ((Le.pairSub (encoding_of_combined_input l1)).add
    (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub (le_T_of_le_T (hThetaBounds.trans l1)))))).trans wl
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hSumLe
  rw [max_eq_left (by positivity)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ e.cast_nonneg) _
  have hCastLe := (Nat.cast_le (α := ℝ)).2 hTBound
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hCastLe
  linarith only [hSumLe, hCastLe]

end
end ValuationHeights3.IntegralityBounds
