/- Reading edition
Uses the primitive line criterion and bounded Bézout identities to describe primitive
specializations by projection. The construction takes 9 · ((n + 1) ^ (n + 1))² as its bound.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.B.BoundedPolynomialWitnessEncoding
set_option autoImplicit false

namespace UniformPoints2.PolynomialFactorConditions.W
open MvPolynomial UniformPoints2.PolynomialFactorConditions.IsPrimrecPredicate
open Fintype (card)

theorem primitive_specializations_definable_of_line_criterion (lin : UniformPoints2.PrimitiveLineCriterion) : UniformPoints2.W.primitiveSpecializationsDefinable := by
  refine ⟨fun n => 9 * ((n + 1) ^ (n + 1) * (n + 1) ^ (n + 1)), fun n => UniformPoints2.W.Control.mono (j := 4)
    (.mul .discriminant_estimates_le_bound (.mul (.pow (.succ_of_scale_by_q .pairSub) (.succ_of_scale_by_q .pairSub)) (.pow (.succ_of_scale_by_q .pairSub) (.succ_of_scale_by_q .pairSub)))), fun n k _ _ _ τ ι ν _ _ _ N hc hN δ => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (n + 1) ^ (n + 1) := ⟨_, rfl⟩
  simp only [← hY]
  have hSuccLeY : n + 1 ≤ Y := hY ▸ Nat.le_self_pow n.succ_ne_zero _
  have hSuccPowLeY : ∀ d e, d ≤ n → e ≤ n → (d + 1) ^ e ≤ Y := fun d e a b =>
    hY ▸ (Nat.pow_le_pow_left (Nat.succ_le_succ a) e).trans (Nat.pow_le_pow_right n.succ_pos (b.trans n.le_succ))
  have hDegreeBounds : ∀ t, (specializeParams4 t N).totalDegree ≤ n ∧ ∀ α, ((specializeParams4 t N).coeff α).totalDegree ≤ n := fun t => nested_degree_filtration.aeval_mem_of_total_degree_le (by
    rintro (i | i | i)
    exacts [hBase5 i, totalDegree_C_le _ (totalDegree_X i).le, totalDegree_C_le _ ((totalDegree_C _).trans_le zero_le_one)]) hN
  have ev : ∀ t a z, eval₂ (eval z) a (specializeParams4 t N) = eval (Sum.elim a (Sum.elim z t)) N := fun t a z => (eval_eval_aeval a z _ N).trans
    (congrArg (eval · N) (funext (by rintro (i | i | i) <;> simp)))
  have dg : ∀ t (c : MvPolynomial ι k) P, c ≠ 0 → specializeParams4 t N = C c * P → ∀ α ∈ P.support,
      ∑ i ∈ α.support, α i ≤ n ∧ c.totalDegree + (P.coeff α).totalDegree ≤ n := fun t c P c0 e α m => by
    have u : (specializeParams4 t N).coeff α = c * P.coeff α := by rw [e, coeff_C_mul]
    refine ⟨(le_totalDegree (mem_support_iff.2 (u.trans_ne (mul_ne_zero c0 (mem_support_iff.1 m))))).trans (hDegreeBounds t).1, ?_⟩
    rw [← totalDegree_mul_of_isDomain c0 (mem_support_iff.1 m), ← u]
    exact (hDegreeBounds t).2 α
  by_cases hδ : δ ≤ n
  swap
  · obtain ⟨M, l, T, e, h1, h2⟩ := exists_bounded_equations_of_projection (k := k) (ν := ν) (V := Empty) (B := 9 * (Y * Y)) (by
      have := Nat.le_mul_self Y
      simp only [Fintype.card_sum, Fintype.card_eq_zero]
      omega) (fun _ : Unit => 1) fun _ => by simp
    refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ⟨fun ⟨w, h⟩ => absurd (h ()) (by simp), fun ⟨c, c0, P, p, u⟩ => absurd ?_ hδ⟩)⟩
    exact p.2 ▸ Finset.sup_le fun α m => (Nat.le_add_left _ _).trans (dg t c P c0 u α m).2
  obtain ⟨F, f1, f2⟩ := box ι n
  obtain ⟨F', hFBound, hFSpec⟩ := box ι δ
  obtain ⟨G, g1, g2⟩ := box τ n
  obtain ⟨hFirstDiscriminantBound, hSecondDiscriminantBound⟩ := discriminant_estimates_le_bound hSuccLeY (a := card ν) (b := card ι) (by omega) (by omega) (f1.trans (hSuccPowLeY _ _ le_rfl (by omega)))
    (hFBound.trans (hSuccPowLeY _ _ hδ (by omega))) (g1.trans (hSuccPowLeY _ _ le_rfl (by omega))) hδ
  obtain ⟨M, l, T, e, h1, h2⟩ := lineBezout_set_definable N F F' G hN (fun β => (f2 β).1) (fun β m => ((hFSpec β).1 m).trans hδ) (fun β => (g2 β).1) hFirstDiscriminantBound hSecondDiscriminantBound
  refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ?_)⟩
  have e1 : ∀ (c : F → k) (P : G → F' → k), specializeParams4 t N = C (finsetPolynomial F c) * finsetPolynomial G (fun α => finsetPolynomial F' (P α)) ↔
      ∀ a z, eval (Sum.elim a (Sum.elim z t)) N = evalFinsetPolynomial F c z * evalFinsetPolynomial G (fun α => evalFinsetPolynomial F' (P α) z) a := fun c P => by
    have u : ∀ a z, eval₂ (eval z) a (C (finsetPolynomial F c) * finsetPolynomial G fun α => finsetPolynomial F' (P α)) = evalFinsetPolynomial F c z * evalFinsetPolynomial G (fun α => evalFinsetPolynomial F' (P α) z) a := fun a z => by
      rw [eval₂_mul, eval₂_C, eval_two_monomial_sum]
      exact congrArg₂ (· * evalFinsetPolynomial G · a) (eval_two_monomial_sum (RingHom.id k) c z) (funext fun α => eval_two_monomial_sum (RingHom.id k) (P α) z)
    exact ⟨fun h a z => by rw [← ev, h, u], fun h => eq_of_eval_eval_eq fun a z => by rw [ev, h, u]⟩
  have e2 : ∀ P : G → F' → k, PrimitiveOfCoeffDegree δ (finsetPolynomial G fun α => finsetPolynomial F' (P α)) ↔ ∃ (p q : ι → k) (A : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k),
      (∀ s, ∑ α, w α * evalFinsetPolynomial F' (P α) (fun i => p i + q i * s) = s ^ δ + ∑ j, ρ j * s ^ j.1) ∧
        ∀ s, ∑ α, (∑ j, A α j * s ^ j.1) * evalFinsetPolynomial F' (P α) (fun i => p i + q i * s) = 1 := fun P => by
    have d : ∀ α, ((finsetPolynomial G fun α => finsetPolynomial F' (P α)).coeff α).totalDegree ≤ δ := fun α => by
      by_cases m : α ∈ G
      · exact (congrArg totalDegree (coeff_monomial_sum_of_mem _ ⟨α, m⟩)).trans_le (total_degree_monomial_sum_le _ fun β => (hFSpec β).1)
      · simp [coeff_monomial_sum_of_not_mem _ m]
    refine (lin k ι τ δ _).trans ((and_iff_right d).trans (exists₂_congr fun p q => (bezout_bounded_iff_linear (G := G)
      (fun α m => by_contra fun u => mem_support_iff.1 m (coeff_monomial_sum_of_not_mem _ u)) (fun α m => by rw [notMem_support_iff.1 m, map_zero]) fun α =>
        (aeval_natDegree_le _ (d α) _ (n := 1) fun i => by
          rw [add_comm]
          exact Polynomial.natDegree_linear_le).trans_eq (mul_one δ)).trans ?_))
    simp only [eval_aeval_line, coeff_monomial_sum_of_mem, eval_two_monomial_sum, RingHom.id_apply]
  constructor
  · rintro ⟨c, u, P, p, q, A, w, ρ, a, b, h⟩
    refine ⟨finsetPolynomial F c, fun z => one_ne_zero (b.symm.trans (Finset.sum_eq_zero fun β _ => ?_)), _, (e2 P).2 ⟨p, q, A, w, ρ, h⟩, (e1 c P).2 a⟩
    rw [← coeff_monomial_sum_of_mem c β, z]
    simp
  · rintro ⟨c, c0, P, pr, u⟩
    have P0 : P ≠ 0 := fun z => not_isUnit_zero (pr.1 0 fun α => by simp [z])
    obtain ⟨α, m⟩ := support_nonempty.2 P0
    have s1 : c.support ⊆ F := fun β b => (f2 β).2 ((le_totalDegree b).trans ((Nat.le_add_right _ _).trans (dg t c P c0 u α m).2))
    have s2 : (finsetPolynomial G fun α => finsetPolynomial F' fun β => (P.coeff α).coeff β) = P :=
      (congrArg (finsetPolynomial G) (funext fun α => monomial_sum_coeff_eq_self fun β b => (hFSpec β).2 ((le_totalDegree b).trans (((lin k ι τ δ P).1 pr).1 α)))).trans
        (monomial_sum_coeff_eq_self fun α m => (g2 α).2 (dg t c P c0 u α m).1)
    obtain ⟨β, b⟩ := support_nonempty.2 c0
    obtain ⟨p, q, A, w, ρ, h⟩ := (e2 fun α β => (P.coeff α).coeff β).1 (s2.symm ▸ pr)
    classical
    refine ⟨fun β => c.coeff β, Pi.single ⟨β, s1 b⟩ (c.coeff β)⁻¹, _, p, q, A, w, ρ, (e1 _ _).1 (by rw [s2, monomial_sum_coeff_eq_self s1, u]), ?_, h⟩
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact inv_mul_cancel₀ (mem_support_iff.1 b)

end UniformPoints2.PolynomialFactorConditions.W
