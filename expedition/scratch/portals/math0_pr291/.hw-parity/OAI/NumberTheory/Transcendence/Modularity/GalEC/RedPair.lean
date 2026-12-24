/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import OAI.NumberTheory.RankCircuits.Analytic.HW.Reduction

/-!
# Euler pairs read from residue equations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open WeierstrassCurve Polynomial

section
variable {R S : Type} [CommRing R] [CommRing S]

/-- Tangent cone polynomial detecting split multiplicative reduction. -/
def tangentPoly (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

lemma tangentPoly_map (W : WeierstrassCurve R) (i : R →+* S) :
    tangentPoly (W.map i) = (tangentPoly W).map i := by
  simp [tangentPoly, map_ofNat]

def slope (v : VariableChange R) (r : R) : R :=
  (v.u⁻¹ : Rˣ) * (r - v.s)

lemma tangentPoly_eval_change (W : WeierstrassCurve R) (v : VariableChange R) (r : R) :
    (tangentPoly (v • W)).eval (slope v r) =
      ((v.u⁻¹ : Rˣ) : R)^6 * (tangentPoly W).eval r := by
  simp only [tangentPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    slope, variableChange_c₄, variableChange_a₁, variableChange_a₂,
    variableChange_b₆, variableChange_b₄, variableChange_b₂]
  unfold c₄
  ring

lemma slope_bijective (v : VariableChange R) : Function.Bijective (slope v) :=
  (Units.mulLeft_bijective v.u⁻¹).comp (Equiv.subRight v.s).bijective

end

section
variable {k k' : Type} [Field k] [Field k'] (W : WeierstrassCurve k)

lemma tangentPoly_splits (h : W.c₄ ≠ 0) :
    (tangentPoly W).Splits ↔ ∃ r, (tangentPoly W).eval r = 0 := by
  have hd : (tangentPoly W).natDegree = 2 := by
    rw [tangentPoly, sub_eq_add_neg, ← map_neg]
    exact natDegree_quadratic h
  exact ⟨fun hs => hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by simp [hd])),
    fun ⟨_,h'⟩ => .of_natDegree_eq_two hd h'⟩

open Classical in
/-- Local parameter pair (linear trace, quadratic determinant) for a reduction equation. -/
def redPair : ℤ × ℤ :=
  if W.Δ ≠ 0 then
    ((Nat.card k : ℤ) + 1 - Nat.card W.toAffine.Point, Nat.card k)
  else if W.c₄ ≠ 0 then
    ((if (tangentPoly W).Splits then 1 else -1), 0)
  else (0, 0)

lemma redPair_change (v : VariableChange k) :
    redPair (v • W) = redPair W := by
  classical
  have hΔ : (v • W).Δ ≠ 0 ↔ W.Δ ≠ 0 := by simp [variableChange_Δ]
  have hc : (v • W).c₄ ≠ 0 ↔ W.c₄ ≠ 0 := by simp [variableChange_c₄]
  unfold redPair
  simp only [hΔ, hc]
  split
  · rename_i h
    have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr h⟩
    rw [Nat.card_congr (Equiv.ofBijective _ (RankCircuits.HW.VC.bij_point W v))]
  split
  · rename_i h
    have : (tangentPoly (v • W)).Splits ↔ (tangentPoly W).Splits := by
      rw [tangentPoly_splits _ (hc.mpr h), tangentPoly_splits _ h,
        (slope_bijective v).surjective.exists]
      simp [tangentPoly_eval_change]
    simp only [this]
  · rfl

lemma redPair_equiv (i : k ≃+* k') :
    redPair (W.map i.toRingHom) = redPair W := by
  classical
  have hs : (tangentPoly (W.map i.toRingHom)).Splits ↔ (tangentPoly W).Splits := by
    rw [tangentPoly_map]
    exact ⟨fun h => h.of_splits_map_of_injective i.injective (fun x _ => i.surjective x),
      fun h => h.map _⟩
  unfold redPair
  simp only [hs, map_Δ, map_c₄, ne_eq, map_eq_zero]
  split
  · rw [← RankCircuits.HW.VC.point_card_congr i W, Nat.card_congr i.toEquiv]
  · rfl

end

end OAI.NumberTheory.Transcendence.Modularity.EC
