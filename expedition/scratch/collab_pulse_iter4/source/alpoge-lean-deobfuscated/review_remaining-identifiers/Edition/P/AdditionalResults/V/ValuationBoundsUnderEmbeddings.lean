/- Reading edition
Shows integrality and archimedean bounds transfer along field embeddings, compares
valuations of coefficient suprema, and bounds finite-place valuations of rational
expressions in algebraic parameters.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.T.TowerComparisonAndHeightReduction
import P.AdditionalResults.G.GenericPointsAndValuationCenters

set_option autoImplicit false
namespace ValuationHeights3.IntegralityBounds
end ValuationHeights3.IntegralityBounds
namespace DynamicalHeightDescent.IntegralityBounds
open ValuationHeights3 ValuationHeights3.IntegralityBounds
export ValuationHeights3.IntegralityBounds (ringHom_aeval4 map_aeval_sum_elim aeval_rename_sum_map ev eval_compose_eq ev_X_inl ev_X_inr ev_rename_inl coordWeight det_map_div_eq2 equalityExponent exists_adapted_valuation_subring clearedForm cleared_form_eq_zero_iff Corresponds place_le_of_integral_equality rel_inf_right_le iSup_place_eq_pow_of_valuation exists_infinite_place_bound exists_place_dominant_term encoding_of_combined_input bounded_relation_mono4 bounded_rep_mono gramBound_of_ratio bounded_cleared_form exists_place_bounds_for_ratios coeff_weight_le exists_jacobian_ratio_unit_valuation)
open MvPolynomial BoundContext ArithmeticBackground Matrix DerivationHeights SupplementaryConsequences SupplementaryConsequences.C.Construction16 ArithmeticCore.V.Vojta NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] SupplementaryConsequences.slotDegree

theorem up {E E' : Type} [Field E] [Field E'] (j : E →+* E') {a : E} {N : ℕ} (h : IsIntegral ℤ (N * a) ∧ ∀ v : InfinitePlace E, v a ≤ N) :
    IsIntegral ℤ (N * j a) ∧ ∀ v : InfinitePlace E', v (j a) ≤ N := ⟨by simpa using map_isIntegral_int j h.1, fun v => h.2 (v.comap j)⟩
theorem sup_finite_place_eq_pow_of_comap {σ L K E : Type} [Fintype σ] [Nonempty σ] [Field L] [Field K] [Field E] [NumberField E] (p : FinitePlace E) {O : ValuationSubring L}
    {f : K →+* L} {f' : E →+* L} (o : O.comap f' = Corresponds p) {s : σ → K} {s' : σ → E} {ξ : K} {compositeMap : E} {e : ℕ} (u : ∀ k, f' (s' k) = f (s k))
    (v : f' compositeMap = f ξ) (h : maxValuation2 (O.comap f) s = (O.comap f).valuation ξ ^ e) : ⨆ k, p (s' k) = p compositeMap ^ e := by
  have l : ∀ a b a' b', f' a' = f a → f' b' = f b → (O.comap f).valuation a ≤ (O.comap f).valuation b → p a' ≤ p b' := fun a b a' b' x y h => by
    rw [exists_common_evaluation_bases.comap_valuation_le_iff16, ← x, ← y, ← exists_common_evaluation_bases.comap_valuation_le_iff16, o] at h
    obtain ⟨t, e⟩ := ((Corresponds p).valuation_le_iff _ _).1 h
    rw [← e, map_mul]
    exact mul_le_of_le_one_left (apply_nonneg _ _) t.2
  replace v : f' (compositeMap ^ e) = f (ξ ^ e) := by rw [map_pow, map_pow, v]
  rw [← map_pow] at h ⊢
  obtain ⟨k, -, m⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun k => (O.comap f).valuation (s k)
  exact (ciSup_le fun j => l _ _ _ _ (u j) v ((Finset.le_sup (f := fun k => (O.comap f).valuation (s k)) (Finset.mem_univ j)).trans_eq h)).antisymm
    ((l _ _ _ _ v (u k) (h.symm.trans m).le).trans (Finite.le_ciSup (fun k => p (s' k)) k))
theorem valuation_bound_of_quotients {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {w : κ → L}
    (al : AlgebraicDependenceBound4) (valuation5 : NullstellensatzBound) (sp : SpecialisationPreservesRelations) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.StructuralData g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (finiteness_branch_of_auxiliary_results : ∀ c, card (Z c) ≤ g) (b1 : ∀ a, Bounded2 g (F a))
    (b2 : ∀ c l, Bounded2 g (n c l) ∧ Bounded2 g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), BoundedFieldOfDefinition2 (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), Specialises2 w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ (E' : Type) [Field E'] [NumberField E'] (j : E →+* E') (x : κ → E'),
      Specialises2 w x → ¬Exceptional2 (T 120 g) (x ∘ S) → ev x (j ∘ mu) (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x (j ∘ mu) (m c l) ≠ 0) →
        (∀ p : InfinitePlace E', (∀ l, p (ev x (j ∘ mu) (n c l) / ev x (j ∘ mu) (m c l)) ≤ 1) →
          1 ≤ N * p (ev x (j ∘ mu) (n c (o c)) / ev x (j ∘ mu) (m c (o c)))) ∧ ∀ p : FinitePlace E',
            (∀ l, p (ev x (j ∘ mu) (n c l) / ev x (j ∘ mu) (m c l)) ≤ 1) → p N ≤ p (ev x (j ∘ mu) (n c (o c)) / ev x (j ∘ mu) (m c (o c))) := by
  classical
  have a0 : ∀ j k, Le j (T k g) g := fun j k => Le.pairSub (self_le_T k g)
  choose Q quotOfSize_one hDvd28 using fun c => valuation5 ℚ L τ (Z c) (T 8 g) (w ∘ S) _ ⟨h.1, (add_le_add (le_of_add_le_left h.2.1) (finiteness_branch_of_auxiliary_results c)).trans
    (boostedConfig 1 0 ((a0 0 0).add (a0 0 0))), fun l => gramBound_of_ratio al h g1 lam (b2 c l).1 (b2 c l).2 (m0 c l)⟩ {o c}
      fun O a b => ⟨_, Finset.mem_singleton_self _, v c O a b⟩
  have d1 : Le 0 (T 39 g) (T 30 (T 8 g)) := Le.pairSub (encoding_of_combined_input le_rfl)
  generalize T 30 (T 8 g) = d at quotOfSize_one d1
  choose t ht using fun c => exists_adapted_valuation_subring (quotOfSize_one c (o c)) fun l => ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l)
  have d2 : Le 3 (T 39 g) ((d + 1) ^ g) := (d1.add Le.discriminant_estimates_le_bound).pow (a0 _ _)
  have d3 := d1.mul (a0 _ _)
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ P, Bounded2 g P → Bounded2 g (r P)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu P, ev x mu (r P) = ev x (mu ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun P b => bounded_rename42 b _, fun _ _ x mu P => aeval_rename_sum_map x mu _ _ P⟩
  obtain ⟨K, hK6, k⟩ : ∃ K : C → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ c, Bounded2 (T 46 g) (K c)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu c, (∀ l, ev x (mu ∘ inl) (m c l) ≠ 0) → (ev x mu (K c) = 0 ↔
        ev x (mu ∘ inl) (n c (o c)) / ev x (mu ∘ inl) (m c (o c)) * equalityExponent (fun μ => mu (inr ⟨c, μ⟩))
          (fun l => ev x (mu ∘ inl) (n c l) / ev x (mu ∘ inl) (m c l)) = 1) := by
    have s : g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1 ≤ T 46 g :=
      boostedConfig 7 39 (((a0 _ _).add ((Le.add Le.discriminant_estimates_le_bound ((a0 _ _).mul (d3.add d3))).add d2.mono)).add Le.discriminant_estimates_le_bound)
    refine ⟨fun c => clearedForm (o c) (fun μ => X (inr (inr ⟨c, μ⟩))) (fun l => r (n c l)) fun l => r (m c l), fun c => bounded_mono184 s
      (bounded_cleared_form (υ := κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) (d := d) (o := o c) (c := fun μ => inr (inr ⟨c, μ⟩))
        (fun l => hr.1 _ (b2 c l).1) (fun l => hr.1 _ (b2 c l).2) (finiteness_branch_of_auxiliary_results c)),
      fun Ω _ x mu c z => ?_⟩
    have := cleared_form_eq_zero_iff (ev x mu) (d := d) (o := o c) (c := fun μ => X (inr (inr ⟨c, μ⟩))) (n := fun l => r (n c l))
      (m := fun l => r (m c l)) fun l => by rw [hr.2]; exact z l
    simpa only [hr.2, ev_X_inr] using this
  obtain ⟨E, _, _, mu, ⟨s1, s2, N, conclusion_of_auxiliary_hypotheses, hNSpec, hSplit⟩, u⟩ := sp L τ κ (Λ ⊕ Σ c, Z c → Fin (d + 1)) (ι ⊕ C) (T 46 g) w S
    (Sum.elim lam fun i => t i.1 i.2) (fun a => a.elim (r (F none)) (Sum.elim (fun a => r (F (some a))) K)) (bounded_rep_mono h (self_le_T _ _)) (by
        rw [Fintype.card_sum, Fintype.card_sigma]
        exact (add_le_add c1 ((Finset.sum_le_card_nsmul _ _ ((d + 1) ^ g) fun c _ => by
          simpa using Nat.pow_le_pow_right d.succ_pos (finiteness_branch_of_auxiliary_results c)).trans (Nat.mul_le_mul_right _ c2))).trans
            (boostedConfig 5 39 ((a0 _ _).add ((a0 _ _).mul d2)))) (by
      rintro (_ | a | c)
      exacts [bounded_mono184 (self_le_T _ _) (hr.1 _ (b1 none)), bounded_mono184 (self_le_T _ _) (hr.1 _ (b1 (some a))), hK6 c]) (by
      rintro (_ | a | c) <;> simp only [eval_compose_eq, Option.elim, elim_inl, elim_inr, hr.2]
      · exact iff_of_false (fun z => (f none).1 z rfl) (· rfl)
      · exact iff_of_true ((f (some a)).2 nofun) nofun
      have := hDvd28 c
      rw [Finset.sum_singleton, ← ht] at this
      refine iff_of_true ((k L w _ c ?_).2 ?_) nofun
      exacts [m0 c, this])
  simp only [eval_compose_eq, Option.elim, Sum.forall, elim_inl, elim_inr, hr.2] at u
  have l : T 60 (T 46 g) ≤ T 107 g := encoding_of_combined_input le_rfl
  have l' : T 60 (T 46 g) ≤ T 120 g := encoding_of_combined_input le_rfl
  refine ⟨E, _, ‹_›, mu ∘ inl, (d + 1) ^ g * N, ⟨s1.trans l', s2.trans (Nat.cast_le.2 l'), N, conclusion_of_auxiliary_hypotheses, hNSpec.trans l', fun i => hSplit _⟩,
    by positivity, boostedConfig 1 107 ((Le.pairSub (boostedConfig 3 39 d2)).mul (Le.pairSub (hNSpec.trans l))),
    fun Ω _ j x e => (u Ω j x e).1.1, fun E' _ _ j x e z => ⟨fun i => z (bounded_relation_mono4 ((u E' j x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E' x (j ∘ mu) c i).1 ((u E' j x e).1.2 c)
  exact ⟨fun p b => rel_inf_right_le p (fun μ => (up j (hSplit _)).2 p) b this (Nat.pow_le_pow_right d.succ_pos (finiteness_branch_of_auxiliary_results c)),
    fun p b => place_le_of_integral_equality p (fun μ => (up j (hSplit _)).1) b this _⟩
theorem ht (al : AlgebraicDependenceBound4) (valuation5 : NullstellensatzBound) (lo : LocalLogApproximationAndSeparation) (sp : SpecialisationPreservesRelations) (coefficients : FieldEnlargementBound) (hFixed33 : JacobianLogPlaceBound) (ms : PlacewiseHeightComparison) : uniformHeightOrSubspace := by
  intro L κ Λ ι 𝒜 _ _ _ _ _ _ _ n g e D w S lam F r l p q s c h k e0 hEAux hFSpec bp f q0 hQAux
  classical
  simp only [eval_compose_eq] at f q0 hQAux
  have g1 : 1 ≤ g := by omega
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  obtain ⟨U, Λ', _, _, mu, u, j, c1, c2, finiteness_branch_of_auxiliary_results, hSlotLabels, hSlotEq⟩ := exists_jacobian_ratio_unit_valuation al valuation5 lo (I := Σ a, Fin (r a) ⊕ Fin (l a)) lam (fun i => i.2.elim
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
  obtain ⟨E₀, _, _, m₀, N, ⟨d0, dl, N', n0, n', s1⟩, hDeg, hBoundSpec, s2, conclusion_of_auxiliary_hypotheses⟩ := valuation_bound_of_quotients al valuation5 sp (g := T 8 G) (ι := ι ⊕ Σ a, Fin (r a))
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
  have τ : E₀ →+* Qbar := (IsAlgClosed.lift : E₀ →ₐ[ℚ] Qbar)
  refine ⟨τ ∘ m₀ ∘ inl, fun x y a => (r2 x (τ ∘ m₀) _).symm.trans (s2 _ τ x y (inl a)), fun K x H Δ hDelta H1 y z hx => ?_⟩
  have H0 := zero_le_one.trans H1
  have D1 : 1 ≤ Δ := (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos)
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K.F)))).trans hDelta
  have hDNonneg := zero_le_one.trans D1
  obtain ⟨E, _, _, σ, baseEmbed, ξ, rfl, x1, lE⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* Qbar) (baseEmbed : E₀ →+* E) (ξ : κ → E),
      τ = σ.comp baseEmbed ∧ (∀ i, σ (ξ i) = algebraMap K.F Qbar (x i)) ∧
        Module.finrank ℚ E + SupplementaryConditions.logDiscr E ≤ (T 2 (T 120 (T 8 G)) : ℕ) * Δ :=
    let ⟨E, a, b, c⟩ := coefficients E₀ τ K _ Δ d0 dl hDelta
    ⟨E.F, inferInstance, inferInstance, algebraMap E.F Qbar, τ.codRestrict E.F a, fun i => ⟨x i, b (x i).2⟩, rfl, fun _ => rfl, c⟩
  have hEvalCompat : ∀ [Algebra ℤ K.F] (P : MvPolynomial κ ℤ), σ (aeval ξ P) = algebraMap K.F Qbar (aeval x P) := fun P => by rw [ringHom_aeval4, ringHom_aeval4, _root_.funext x1]
  have hLogHouseEq : ∀ {ι : Type} [Fintype ι] (a : ι → K.F) (b : ι → E), (∀ i, σ (b i) = algebraMap K.F Qbar (a i)) → SupplementaryConditions.logHouse a = SupplementaryConditions.logHouse b := fun a b h =>
    (SupplementaryConsequences.C.PolynomialHeightBounds.affineHeight_comp_embedding _ a).symm.trans ((congrArg algebraicTupleLogHeight (_root_.funext h).symm).trans (SupplementaryConsequences.C.PolynomialHeightBounds.affineHeight_comp_embedding σ b))
  replace s1 := fun l => up baseEmbed (s1 l)
  replace s2 := s2 E baseEmbed
  replace conclusion_of_auxiliary_hypotheses := conclusion_of_auxiliary_hypotheses E baseEmbed
  obtain ⟨m, hm⟩ : ∃ m, baseEmbed ∘ m₀ = m := ⟨_, rfl⟩
  replace s1 : ∀ l, IsIntegral ℤ (N' * m l) ∧ ∀ v : InfinitePlace E, v (m l) ≤ N' := hm ▸ s1
  have hMinpolyDegLe : ∀ l, (minpoly ℚ (m l)).natDegree ≤ T 120 (T 8 G) := fun l => by
    rw [← hm]
    exact (congrArg Polynomial.natDegree (minpoly.algHom_eq baseEmbed.toRatAlgHom baseEmbed.injective (m₀ l))).trans_le ((minpoly.natDegree_le _).trans d0)
  rw [hm] at s2 conclusion_of_auxiliary_hypotheses
  have hAevalSumElim : ∀ P, aeval (Sum.elim (fun i => (x i : Qbar)) (σ.comp baseEmbed ∘ m₀ ∘ inl)) P = σ (ev ξ (m ∘ inl) P) := fun P => ((map_aeval_sum_elim σ _ _ P).trans
    (by rw [show σ ∘ ξ = fun i => (x i : Qbar) from _root_.funext x1, ← hm]; rfl)).symm
  have hLogHouseLe : ∀ i, SupplementaryConditions.logHouse ![1, ξ i] ≤ H := fun i => (hLogHouseEq _ _ (Fin.forall_fin_two.2 ⟨(map_one σ).trans (map_one _).symm, x1 i⟩)).ge.trans (hx i)
  replace y : Specialises2 w ξ := fun P v => (map_eq_zero σ).1 ((@hEvalCompat (_) P).trans ((congrArg _ (y P v)).trans (map_zero _)))
  replace z : ¬Exceptional2 (W g) (ξ ∘ S) := fun ⟨P, a, b, v⟩ => z ⟨P, a, b, (map_eq_zero (algebraMap K.F Qbar)).1 (by
    rw [← aeval_rename, ← @hEvalCompat (_), aeval_rename, v, map_zero])⟩
  have l1 : T 120 (T 8 G) ≤ T 129 G := encoding_of_combined_input le_rfl
  obtain ⟨v0, v1⟩ := conclusion_of_auxiliary_hypotheses ξ y fun v => z (bounded_relation_mono4 v ((le_T_of_le_T l1).trans wl))
  replace v0 := (f2 ξ m).1 v0
  refine ⟨by rw [hAevalSumElim]; exact (map_ne_zero σ).2 v0.1.1, fun a β hβ => ?_⟩
  rw [_root_.funext fun i => hAevalSumElim (p a i), show algebraicTupleLogHeight (fun i => σ (ev ξ (m ∘ inl) (p a i))) = SupplementaryConditions.logHouse fun i =>
    ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q from (SupplementaryConsequences.C.PolynomialHeightBounds.affineHeight_comp_embedding σ fun i => ev ξ (m ∘ inl) (p a i)).trans
      ((SupplementaryConditions.logHouse_smul _ (inv_ne_zero v0.1.2)).symm.trans (congrArg _ (_root_.funext fun i => (div_eq_inv_mul _ _).symm))),
    hLogHouseEq (fun k => aeval x (s a k)) (fun k => aeval ξ (s a k)) fun k => hEvalCompat (s a k)]
  have u0 : ∀ β i, ev (ξ ∘ S) m (u β i) ≠ 0 := fun β i => Finset.prod_ne_zero_iff.1
    (((hSum ξ m β).2.trans (map_prod _ _ _)).symm.trans_ne (v0.2 β).2) i (Finset.mem_univ i)
  have u1 : ∀ i, ev (ξ ∘ S) m (u none i) = ξ (S i) := fun i => by rw [finiteness_branch_of_auxiliary_results]; exact ev_X_inl _ _ _
  replace v1 := fun i (γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q ≠ 0) b => v1 (⟨⟨a, i⟩, fun t => (div_ne_zero_iff.1 γ).1 (by
      rw [← p2 a i t, ← r2]; exact s2 ξ y (inr ⟨a, i⟩))⟩, b) (by
    have := fun β => (hFamSpec ξ m a β i).1 (v0.2 β).2 (div_ne_zero_iff.1 γ).1
    rcases b with _ | b <;> rintro (_ | z)
    exacts [this none, this z.1, (y2 ξ m b).1 ((u1 _).symm.trans_ne (u0 _ _)), this z.1])
  simp only [Option.forall, Prod.forall, Bool.forall_bool, Option.elim, cond, (hFamSpec ξ m a _ _).2, (y2 ξ m _).2, ← u1] at v1
  have ci := fun i γ (P : InfinitePlace E) => exists_infinite_place_bound γ P hDeg (j := fun β => ev ξ m (numPoly β) / ev ξ m (denPoly β))
    (s := fun k => aeval ξ (s a k)) fun t => (v1 i γ).1.1 P ⟨t _ _, t _, fun _ => t _⟩
  by_cases γ : (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) = 0
  · rw [γ, SupplementaryConditions.log_house_zero, mul_zero]
    exact add_nonneg (SupplementaryConditions.logHouse_nonneg2 _) (by positivity)
  obtain ⟨k, hK6⟩ : ∃ k, aeval ξ (s a k) ≠ 0 := by
    obtain ⟨i, γ⟩ := Function.ne_iff.1 γ
    obtain ⟨_, k, t⟩ := ci i γ (Classical.arbitrary _)
    exact ⟨k, fun z => (pow_pos (InfinitePlace.pos_iff.2 γ) e).not_ge (by rwa [z, map_zero, mul_zero, mul_zero] at t)⟩
  have J := fun β => div_ne_zero (v0.2 β).1 (v0.2 β).2
  refine (ms E _ _ β _ _ (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) (fun k => aeval ξ (s a k)) (fun i => ξ i)
    (fun β => ev ξ m (numPoly β) / ev ξ m (denPoly β)) (fun β i => ev (ξ ∘ S) m (u β i)) e N _ e0 hDeg (Function.ne_iff.2 ⟨k, hK6⟩)
    (fun β => ⟨J β, u0 β⟩) (fun P i => ?_) (fun P i => ?_) (fun P t => ?_) (hFixed33 E _ _ _ (T 130 G) m (ξ ∘ S) u H _ N'
      (le_trans (b := G + G + (G + G)) (by omega) (boostedConfig 2 0 (((a0 _ le_rfl).add (a0 _ le_rfl)).add
        ((a0 _ le_rfl).add (a0 _ le_rfl))))) lE (fun l => le_T_of_le_T ((hMinpolyDegLe l).trans l1)) n0
      (le_T_of_le_T (n'.trans l1)) s1 (fun β i => bounded_mono184 (self_le_T _ _) (c2 β i)) H0 (fun i => hLogHouseLe _) (fun v => z (bounded_relation_mono4 v ((encoding_of_combined_input le_rfl).trans wl))) _ _ (fun _ _ => rfl) fun β =>
        ⟨J β, (congrArg₂ (· / ·) (hSum ξ m β).1 (hSum ξ m β).2).trans (det_map_div_eq2 (ev (ξ ∘ S) m) _ _).symm⟩)).trans ?_
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne']; positivity⟩
    exact ci i γ P
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · have := mul_pos (pow_pos (FinitePlace.pos_iff (w := P).2 (J none)) e) (FinitePlace.pos_iff (w := P).2 hK6)
      exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne', mul_zero]; exact ⟨this.le, fun _ => .inr this⟩⟩
    exact exists_place_dominant_term γ P fun t => ⟨(v1 i γ).1.2 P ⟨t _ _, t _, fun _ => t _⟩, fun b => ⟨fun z => ((v1 i γ).2 b).2.2 P ⟨z, t _, fun _ => t _⟩,
      fun z => ((v1 i γ).2 b).1.2 P ⟨z, t _, fun _ => t _⟩⟩⟩
  · have : Nonempty (Fin (l a)) := ⟨k⟩
    obtain ⟨O, o⟩ := pairs.exists_lift_over_map σ (Corresponds P)
    obtain ⟨η, b⟩ := hβ (O.comap (algebraMap K.F Qbar)) fun i b => ValuationSubring.mem_comap.2 (by
      rw [← x1]; exact (SetLike.ext_iff.1 o (ξ i)).2 (t ⟨i, b⟩))
    exact ⟨_, sup_finite_place_eq_pow_of_comap P o (fun k => hEvalCompat (s a k)) (hEvalCompat η) b⟩
  have b1 := Finset.sum_le_card_nsmul Finset.univ _ H fun (i : β) _ => hLogHouseLe i
  have b2 : T 30 (T 130 G) * T 2 (T 120 (T 8 G)) + 3 * N ≤ W g := (boostedConfig 2 161 (((Le.pairSub (encoding_of_combined_input le_rfl)).mul (Le.pairSub (encoding_of_combined_input l1))).add
    (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub (le_T_of_le_T (hBoundSpec.trans l1)))))).trans wl
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at b1
  rw [max_eq_left (by positivity)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ e.cast_nonneg) _
  have hMulLe := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 b2) hDNonneg
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hMulLe
  linarith only [b1, hMulLe, le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N) D1]

end
end DynamicalHeightDescent.IntegralityBounds
