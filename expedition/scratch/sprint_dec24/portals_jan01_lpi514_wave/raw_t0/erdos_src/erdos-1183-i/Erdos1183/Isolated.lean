import Erdos1183.CorrectBounds

/-! A high digit separated by sufficiently long raw gaps from all other
varying digits. The outer coordinates are changed only by projection
through additive rank relations. -/
namespace Erdos1183.Terminal.Correction
open Finset
open scoped Classical
noncomputable section

variable {S : Finset ℕ} {k N : ℕ} {f g : ℕ → ℤ} {x y : ℕ} {c : ℕ → Fin k → ℤ}
    {M W : ℤ} {Q : Quad} {P : Correction S k N}


structure Isolated (S : Finset ℕ) (c : ℕ → Fin k → ℤ) (N D r : ℕ)
    (g : ℕ → ℤ) where
  base : Fin k → ℤ
  lo : ℕ → ℤ
  hi : ℕ → ℤ
  R : ℤ
  U : ℤ
  dpos : 0 < D
  rpos : 0 < r
  below : 4*(N:ℤ)*U < D
  above : 4*(N:ℤ) < R
  small : ∀ x ∈ S, |lo x| ≤ U
  digit : ∀ x ∈ S, |g x| ≤ (r:ℤ)
  split : ∀ x ∈ S, (x:ℤ) - base ⬝ᵥ c x = lo x + D*(g x + (r*R)*hi x)

variable {D r : ℕ}

theorem Isolated.decompose (I : Isolated S c N D r g) (P : Correction S k N) (hx : x ∈ S) :
    (P.d:ℤ)*x - I.base ⬝ᵥ P.apply c x =
      P.apply I.lo x + D*(P.apply g x + (r*I.R)*P.apply I.hi x) := by
  have h := P.apply_congr (f := fun y => (y:ℤ) - I.base ⬝ᵥ c y)
    (g := fun y => I.lo y + D*(g y + (r*I.R)*I.hi y)) hx I.split
  rw [minus,identity,linear,plus,scale,plus,scale] at h
  exact h

theorem digits_zero {a b d u v : ℤ} (hu : |a| < u) (hv : |b| < v)
    (he : a + u*(b+v*d) = 0) : b = 0 := by
  have hz : a = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd _ hu
    exact ⟨-(b+v*d),by rw [mul_neg]; omega⟩
  rw [hz,zero_add,mul_eq_zero] at he
  have hh := he.resolve_left (lt_of_le_of_lt (abs_nonneg a) hu).ne'
  apply Int.eq_zero_of_abs_lt_dvd _ hv
  exact ⟨-d,by rw [mul_neg]; omega⟩

theorem Isolated.preserves (I : Isolated S c N D r g) (P : Correction S k N)
    (hc : Preserves S (P.apply c)) : Preserves S (P.apply g) := by
  intro Q hq
  have hh := hc Q hq
  have hb : I.base ⬝ᵥ P.apply c Q.x + I.base ⬝ᵥ P.apply c Q.t -
      (I.base ⬝ᵥ P.apply c Q.y+I.base ⬝ᵥ P.apply c Q.z) = 0 := by
    rw [← dotProduct_add,← dotProduct_add,← dotProduct_sub,← Quad.eval,hh,dotProduct_zero]
  have hm : (Q.x:ℤ)+Q.t = (Q.y:ℤ)+Q.z := by exact_mod_cast hq.2.2.2.2
  have hlo : |Q.eval (P.apply I.lo)| < (D:ℤ) :=
    (eval_bound hq (P.bounded I.small)).trans_lt (by rw [← mul_assoc]; exact I.below)
  have hhi : |Q.eval (P.apply g)| < (r:ℤ)*I.R :=
    (eval_bound hq (P.bounded I.digit)).trans_lt (by
      rw [← mul_assoc,mul_comm _ I.R]
      exact mul_lt_mul_of_pos_right I.above (by exact_mod_cast I.rpos))
  refine digits_zero (d := Q.eval (P.apply I.hi)) hlo hhi ?_
  unfold Quad.eval
  linarith only [hb,congrArg (fun v : ℤ => (P.d:ℤ)*v) hm,
    I.decompose P hq.1,I.decompose P hq.2.1,I.decompose P hq.2.2.1,I.decompose P hq.2.2.2.1]

end
end Erdos1183.Terminal.Correction
