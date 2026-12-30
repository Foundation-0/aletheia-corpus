import AbcConjecture.NumberFields.RelativeDiscriminant.ProductFormula
import AbcConjecture.NumberFields.Vojta.AlgebraicLemmas
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.BalancedElement
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.IdealCovering
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.SmallRemainder
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.SmallDifferent
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.Denominators
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.DominantSum
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.CommonPlace
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.LatticeShortMultiples
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.StagesAlgebraExplicit
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.MergingPlacesExplicit
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.StagesAlgebraBound
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.MergingPlacesBound

noncomputable section
namespace AbcNumberFields.Relative
open AbcNumberFields.V.Four AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta

namespace FieldLeaves

theorem mul_pow_le_pow_hundred {y c i j : ℕ} (hy : 2 ≤ y) (hc : c ≤ 2 ^ j) (hij : i + j ≤ 100) :
    c * y ^ i ≤ y ^ 100 :=
  calc c * y ^ i ≤ y ^ j * y ^ i := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hy j))
    _ = y ^ (j + i) := (pow_add y j i).symm
    _ ≤ y ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)

theorem pow_hundred_le {a : ℕ} {G G' : ℕ → ℕ} (hs : Step a G G') (b : ℕ) : (b + 2) ^ 100 ≤ G' b := by
  obtain ⟨⟨hmono, hfair⟩, hiter⟩ := hs
  have hid : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      (by omega : x + 2 ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
    have h2 := hfair x
    unfold fair at h2
    show x ≤ G x
    omega
  have hfb : (b + 2) ^ 100 ≤ G b := by
    have h2 := hfair b
    unfold fair at h2
    have h3 : 100 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2).trans' (by norm_num)
    calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
      _ ≤ G b := h2
  calc (b + 2) ^ 100 ≤ G b := hfb
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le hid 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := hiter b

theorem sixteen_mul_le {a : ℕ} {G G' : ℕ → ℕ} (hs : Step a G G') (b : ℕ) : 16 * (b + 4) ^ 4 ≤ G' b := by
  have h1 : (b + 4) ^ 4 ≤ (2 * (b + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : 16 * (2 * (b + 2)) ^ 4 = 256 * (b + 2) ^ 4 := by ring
  have h3 : 256 * (b + 2) ^ 4 ≤ (b + 2) ^ 100 := mul_pow_le_pow_hundred (j := 8) (by omega) (by norm_num) (by norm_num)
  have h4 := pow_hundred_le hs b
  have h5 : 16 * (b + 4) ^ 4 ≤ 16 * (2 * (b + 2)) ^ 4 := Nat.mul_le_mul_left 16 h1
  omega

theorem hundred_mul_le {a : ℕ} {G G' : ℕ → ℕ} (hs : Step a G G') (b : ℕ) : 100 * (b + 2) ^ 4 ≤ G' b :=
  (mul_pow_le_pow_hundred (j := 7) (by omega) (by norm_num) (by norm_num)).trans (pow_hundred_le hs b)

theorem twenty_mul_le {a : ℕ} {G G' : ℕ → ℕ} (hs : Step a G G') (b : ℕ) : 20 * (b + 1) ≤ G' b := by
  have h1 : 32 * (b + 2) ^ 1 ≤ (b + 2) ^ 100 := mul_pow_le_pow_hundred (j := 5) (by omega) (by norm_num) (by norm_num)
  have h2 := pow_hundred_le hs b
  have h3 : 20 * (b + 1) ≤ 32 * (b + 2) ^ 1 := by rw [pow_one]; omega
  omega

end FieldLeaves

open FieldLeaves Extra.AllPoints Extra.AllPoints.StagesAlgebraBound Extra.AllPoints.MergeBound in
theorem fieldLeaves : FieldLeaves := by
  have short := shortMultiplesWithOf (smallDifferentOf balancedElement) smallRemainder
  have stages := stagesAlgebraExplicitOf V.rational_retraction_taylor_denominators
  have merge := mergeWithOf (denominatorsOf balancedElement) (dominantSumOf idealCovering)
    (commonPlaceOf idealCovering balancedElement)
  refine ⟨fun a G G' hs => ?_, fun a G G' hs => ?_, fun a G G' hs => ?_⟩
  · intro μ _ _
    refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, short μ⟩
    exact_mod_cast twenty_mul_le hs (Fintype.card μ)
  · intro N n k a' a'' κ E hn
    refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a'' + 1) + a' + k,
      (constant_le N k a' a'' κ E _ (by omega)).trans (sixteen_mul_le hs _),
      fun Γ k' hk' => stages N n k a' a'' κ E hn Γ k' ?_⟩
    exact (degree_le N k a' a'' κ E Γ _ (by omega)).trans ((sixteen_mul_le hs _).trans hk')
  · intro ζ φ _ _ A g C hcard hC
    exact ⟨mergeConstant ζ φ A C, (mergeConstant_le ζ φ A g C hcard hC).trans (hundred_mul_le hs g),
      merge ζ φ A C⟩

end AbcNumberFields.Relative
