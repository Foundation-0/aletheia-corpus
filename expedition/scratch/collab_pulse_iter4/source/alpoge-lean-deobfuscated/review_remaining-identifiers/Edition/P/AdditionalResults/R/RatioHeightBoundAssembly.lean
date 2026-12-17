/- Reading edition
Establishes monotonicity of bounded relations and representations, complexity bounds for
cleared-denominator polynomials, and combines them into place-wise estimates for ratios of
bounded integer polynomial evaluations.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
import P.AdditionalResults.P.PlaceBoundsForRationalEvaluations
import P.AdditionalResults.B.BoundedIntegerPolynomialArithmetic

set_option autoImplicit false
namespace ValuationHeights3.IntegralityBounds
open MvPolynomial BoundContext ArithmeticBackground Matrix DerivationHeights SupplementaryConsequences SupplementaryConsequences.C.Construction16 ArithmeticCore.V.Vojta NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] SupplementaryConsequences.slotDegree
variable {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {y : τ → L} {w : κ → L}

theorem encoding_of_combined_input {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := le_T_of_le_T (T_comp_le h) e le_rfl
theorem bounded_relation_mono4 {σ F : Type} [CommRing F] {t : σ → F} {g' : ℕ} (h : Exceptional2 g t) (l : g ≤ g') : Exceptional2 g' t :=
  h.imp fun _ u => ⟨u.1, bounded_mono184 l u.2.1, u.2.2⟩
theorem bounded_rep_mono {g' : ℕ} (h : B.StructuralData g y w) (l : g ≤ g') : B.StructuralData g' y w := ⟨h.1, h.2.1.trans l, fun i => bounded_relation_mono4 (h.2.2 i) l⟩
theorem gramBound_of_ratio (al : AlgebraicDependenceBound4) (h : B.StructuralData g y w) (g1 : 1 ≤ g) (lam : Λ → ℚ) {n m : MvPolynomial (κ ⊕ Λ) ℤ} (a : Bounded2 g n)
    (b : Bounded2 g m) (z : ev w (fun l => (lam l : L)) m ≠ 0) :
    HasBoundedAlgebraicRelation4 ℚ (T 8 g) y (ev w (fun l => (lam l : L)) n / ev w (fun l => (lam l : L)) m) := by
  obtain ⟨P, p1, p2, hPSpec, hPBound⟩ := ratio_scalar_descends w lam a.1 b.1 z
  exact (al ℚ L τ κ g y w ⟨h.1, h.2.1, fun l => (h.2.2 l).elim fun H u => toq u.1 u.2.1.1 u.2.2⟩).1 P _ (p1.trans g1) p2 hPSpec hPBound
theorem bounded_cleared_form {σ υ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ} {o : σ} {c : (σ → Fin (d + 1)) → υ} {n m : σ → MvPolynomial υ ℤ}
    (a : ∀ l, Bounded2 g (n l)) (b : ∀ l, Bounded2 g (m l)) (s : card σ ≤ g) :
    Bounded2 (g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1) (clearedForm o (fun μ => X (c μ)) n m) :=
  bounded_sub7 (bounded_mul50 (a o) (bounded_mono184 (Nat.add_le_add_left (by simpa using Nat.pow_le_pow_right d.succ_pos s) _) (bounded_sum_and_prod2 fun μ =>
    bounded_mul50 (bounded_X8 _) (bounded_mono184 (Nat.mul_le_mul_right _ s) (bounded_sum_and_prod2 fun l => bounded_mul50 (bounded_mono184 (Nat.mul_le_mul_right _ (μ l).is_le) (bounded_pow3 (a l) _))
      (bounded_mono184 (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (bounded_pow3 (b l) _))).2)).1)) (bounded_mul50 (b o) (bounded_mono184
        ((Nat.mul_le_mul s (Nat.le_add_right _ (d * g))).trans (by omega)) (bounded_sum_and_prod2 fun l => bounded_pow3 (b l) d).2))

theorem exists_place_bounds_for_ratios (al : AlgebraicDependenceBound4) (valuation5 : NullstellensatzBound) (sp : SpecialisationPreservesRelations) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.StructuralData g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (finiteness_branch_of_auxiliary_results : ∀ c, card (Z c) ≤ g) (b1 : ∀ a, Bounded2 g (F a))
    (b2 : ∀ c l, Bounded2 g (n c l) ∧ Bounded2 g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), BoundedFieldOfDefinition2 (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), Specialises2 w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ x : κ → E, Specialises2 w x → ¬Exceptional2 (T 120 g) (x ∘ S) → ev x mu (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x mu (m c l) ≠ 0) →
        (∀ p : InfinitePlace E, (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) →
          1 ≤ N * p (ev x mu (n c (o c)) / ev x mu (m c (o c)))) ∧ ∀ p : FinitePlace E,
            (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) → p N ≤ p (ev x mu (n c (o c)) / ev x mu (m c (o c))) := by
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
  obtain ⟨K, hKBounded, k⟩ : ∃ K : C → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ c, Bounded2 (T 46 g) (K c)) ∧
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
  obtain ⟨E, _, _, mu, ⟨s1, s2, N, hNSpec, hNSpec2, hSplit⟩, u⟩ := sp L τ κ (Λ ⊕ Σ c, Z c → Fin (d + 1)) (ι ⊕ C) (T 46 g) w S
    (Sum.elim lam fun i => t i.1 i.2) (fun a => a.elim (r (F none)) (Sum.elim (fun a => r (F (some a))) K)) (bounded_rep_mono h (self_le_T _ _)) (by
        rw [Fintype.card_sum, Fintype.card_sigma]
        exact (add_le_add c1 ((Finset.sum_le_card_nsmul _ _ ((d + 1) ^ g) fun c _ => by
          simpa using Nat.pow_le_pow_right d.succ_pos (finiteness_branch_of_auxiliary_results c)).trans (Nat.mul_le_mul_right _ c2))).trans
            (boostedConfig 5 39 ((a0 _ _).add ((a0 _ _).mul d2)))) (by
      rintro (_ | a | c)
      exacts [bounded_mono184 (self_le_T _ _) (hr.1 _ (b1 none)), bounded_mono184 (self_le_T _ _) (hr.1 _ (b1 (some a))), hKBounded c]) (by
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
  refine ⟨E, _, ‹_›, mu ∘ inl, (d + 1) ^ g * N, ⟨s1.trans l', s2.trans (Nat.cast_le.2 l'), N, hNSpec, hNSpec2.trans l', fun i => hSplit _⟩,
    by positivity, boostedConfig 1 107 ((Le.pairSub (boostedConfig 3 39 d2)).mul (Le.pairSub (hNSpec2.trans l))),
    fun Ω _ j x e => (u Ω j x e).1.1, fun x e z => ⟨fun i => z (bounded_relation_mono4 ((u E (.id E) x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E x mu c i).1 ((u E (.id E) x e).1.2 c)
  exact ⟨fun p b => rel_inf_right_le p (fun μ => (hSplit _).2 p) b this (Nat.pow_le_pow_right d.succ_pos (finiteness_branch_of_auxiliary_results c)),
    fun p b => place_le_of_integral_equality p (fun μ => (hSplit _).1) b this _⟩

end
end ValuationHeights3.IntegralityBounds
