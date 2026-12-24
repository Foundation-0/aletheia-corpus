/- Reading edition
Uses the Kähler and shift identities to establish differential recurrences, geometric
graph norm decay and a first-order norm identity for perturbation terms.
-/

import P.Hypersurfaces.L.LadderOperatorsAndPerturbationBounds

set_option autoImplicit false
open scoped InnerProductSpace

namespace SmoothHypersurfaces2.OperatorModel

theorem series_bound : HarmonicTermRecurrenceAndBounds := by
  intro S _ _ h h₁ P P' x x' A A' δ N β hβ
  have K := N.kahler
  have T := N.shift
  have ap : ∀ {X Y : Module.End ℂ S}, X * Y = 0 → ∀ u, X (Y u) = 0 := fun e u => LinearMap.congr_fun e u
  have cm : ∀ {X Y : Module.End ℂ S}, Commute X Y → ∀ u, X (Y u) = Y (X u) := fun e u => LinearMap.congr_fun e.eq u
  have hAnticomm : ∀ {X Y : Module.End ℂ S}, X * Y + Y * X = 0 → ∀ u, Y (X u) = -X (Y u) := fun e u =>
    eq_neg_of_add_eq_zero_right (LinearMap.congr_fun e u)
  have c0 : ∀ {X Y : Module.End ℂ S}, X * X = 0 → Commute X (X * Y + Y * X) := fun {X Y} e => by
    change X * _ = _ * X
    rw [mul_add, add_mul, ← mul_assoc, e, mul_assoc Y, e, zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  have hCommP := h.comm P (K.hAnticommEq ▸ c0 K.hSquare)
  have hCommPPrime := h.comm P' (K.hAnticommEq ▸ add_comm (P' * P) (P * P') ▸ c0 K.hPSqPrime)
  have hCommD := h.comm h.D (c0 h.sq)
  have sp : ∀ u, h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := fun u => LinearMap.congr_fun h.split u
  have lp : ∀ u, P (P' u) + P' (P u) = h.D (h.D' u) + h.D' (h.D u) := fun u => LinearMap.congr_fun K.hAnticommEq u
  have HasProjectiveHeight : ∀ u, P (h.H u) = 0 ∧ P' (h.H u) = 0 := fun u => by
    have e := congrArg (fun v => RCLike.re ⟪h.H u, v⟫_ℂ) (lp (h.H u))
    simp only [ap h.pairMap3, ap h.pairEq, map_zero, add_zero, inner_zero_right, inner_add_right, ← K.adjoints (h.H u),
      ← K.adjoints.symm (h.H u), map_add, inner_self_eq_norm_sq] at e
    exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖P (h.H u)‖, sq_nonneg ‖P' (h.H u)‖])),
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖P (h.H u)‖, sq_nonneg ‖P' (h.H u)‖]))⟩
  have HP : ∀ u, h.H (P u) = 0 := fun u => (cm hCommP.1 u).symm.trans (HasProjectiveHeight u).1
  have eA : ∀ u, A u = P (x u) - x (P u) := fun u => LinearMap.congr_fun T.hACommutator u
  have hDBeta : h.D β = 0 := hβ ▸ ap h.pairMap3 β
  have hDPrimeBeta : h.D' β = 0 := hβ ▸ ap h.pairEq β
  have hPBeta : P β = 0 := hβ ▸ (HasProjectiveHeight β).1
  have hPPrimeBeta : P' β = 0 := hβ ▸ (HasProjectiveHeight β).2
  have st : ∀ u, P u = 0 → A (h.D u) = 0 → h.D (h.D' (h.G (A u))) = A u ∧ P (h.D' (h.G (A u))) = 0 := fun u p a => by
    have e : A u = P (x u) := by rw [eA, p, map_zero, sub_zero]
    have d : h.D (A u) = 0 := by
      rw [eA, hAnticomm K.hAnticommDP, p, map_zero, neg_zero, map_zero, sub_zero, ← cm T.hCommDX, hAnticomm K.hAnticommDP, neg_eq_zero, ← e] at a
      exact a
    have s := sp (A u)
    rw [cm hCommD.2, d, map_zero, map_zero, add_zero, (congrArg h.H e).trans (HP _), zero_add] at s
    refine ⟨s, ?_⟩
    rw [hAnticomm K.hDPrimeP, cm hCommP.2, e, ap K.hSquare, map_zero, map_zero, neg_zero]
  have t1 : ∀ k, h.term A (k + 1) β = -h.D' (h.G (A (h.term A k β))) := fun k => by
    rw [HodgeData.term, pow_succ']
    rfl
  have hTermProp : ∀ k, P (h.term A k β) = 0 ∧ A (h.D (h.term A k β)) = 0 := fun k => by
    induction k with
    | zero => exact ⟨hPBeta, (congrArg A hDBeta).trans (map_zero A)⟩
    | succ k ih =>
      obtain ⟨a, b⟩ := st _ ih.1 ih.2
      rw [t1, map_neg, map_neg, map_neg, a, b, ap T.hASq, neg_zero]
      exact ⟨rfl, rfl⟩
  have r1 : ∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) := fun k => by rw [t1, map_neg, (st _ (hTermProp k).1 (hTermProp k).2).1]
  have r2 : ∀ k, h.D' (h.term A (k + 1) β) = 0 := fun k => by rw [t1, map_neg, ap h.sq', neg_zero]
  have hHTerm : ∀ k, h.H (h.term A (k + 1) β) = 0 := fun k => by rw [t1, map_neg, ap h.hHD, neg_zero]
  refine ⟨fun k => ⟨r1 k, ?_, hHTerm k, ?_⟩, ?_⟩
  · cases k with
    | zero => exact hDPrimeBeta
    | succ k => exact r2 k
  · induction k with
    | zero =>
      change graphNorm h.D h.D' β ≤ _
      simp [graphNorm, hDBeta, hDPrimeBeta]
    | succ k ih =>
      have g := h.remainderBound (h.term A (k + 1) β)
      have b := N.bound (h.term A k β)
      have m := mul_le_mul_of_nonneg_left ih N.nonneg
      rw [r1, r2, hHTerm, sub_zero, norm_neg, norm_zero] at g
      rw [graphNorm, r1, r2, norm_neg, norm_zero, pow_succ']
      linarith
  obtain ⟨y, hy⟩ : ∃ y, y = x β - h.H (x β) := ⟨_, rfl⟩
  have hHy : h.H y = 0 := by
    have := congrArg h.H (sp (x β))
    rw [map_add, map_add, ap h.HD, ap h.hHD, add_zero, add_zero] at this
    rw [hy, map_sub, this, sub_self]
  have y2 : P' y = 0 := by rw [hy, map_sub, cm T.hCommPPrimeX, hPPrimeBeta, map_zero, (HasProjectiveHeight _).2, sub_zero]
  have hABeta : A β = P y := by rw [hy, map_sub, eA, hPBeta, map_zero, (HasProjectiveHeight _).1]
  have hSpY := sp y
  rw [hHy, zero_add, ← lp, cm hCommPPrime.2, y2, map_zero, map_zero, zero_add] at hSpY
  have s := (st β hPBeta ((congrArg A hDBeta).trans (map_zero A))).1
  have n : ⟪h.D' (h.G (A β)), h.D' (h.G (A β))⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [h.adj.symm, s, hABeta, ← cm hCommP.2, ← K.adjoints.symm, hSpY]
  have n' := congrArg RCLike.re n
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at n'
  have o := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) y (h.H (x β)) (by
    rw [← h.eigen, hHy, inner_zero_left])
  rw [show y + h.H (x β) = x β by rw [hy, sub_add_cancel]] at o
  have t : h.term A 1 β = -h.D' (h.G (A β)) := t1 0
  rw [t, norm_neg, n']
  linarith

end SmoothHypersurfaces2.OperatorModel
