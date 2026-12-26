/- Reading edition
Extracts a nonsingular integer matrix from a set spanning the rational dual and derives
polynomial height bounds for integer generators of projected subspaces.
-/

import P.PureShimura.Z.ZilberPinkReductionStatements
import P.PureShimura.P.PolynomialHeightBoundsForSubspaces

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords.Ingredients
open Matrix PureShimura2.L
open PureShimura2.LinearGroup.HeightBoundedSubspaces hiding CutOutInWeight2

theorem exists_nonsingular_matrix_rows {n : ℕ} (T : Set (Vec2 n ℤ)) (h : ∀ b : Vec2 n ℚ, (∀ t ∈ T, b ⬝ᵥ matrixCentralizer t = 0) → b = 0) : ∃ A : SquareMatrix n ℤ, (∀ i, A i ∈ T) ∧ A.det ≠ 0 := by
  obtain ⟨s, a, e, i⟩ := exists_linearIndependent ℚ (matrixCentralizer '' T)
  have t : ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : s → _)) := top_le_iff.2 (by_contra fun n => by
    obtain ⟨f, hfNeZero, l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    rw [Subtype.range_val, e] at l
    refine hfNeZero ((Pi.basisFun ℚ _).ext (congrFun (h _ fun t m => Eq.trans ?_ (l (Submodule.subset_span ⟨t, m, rfl⟩)))))
    rw [← congrArg f ((Pi.basisFun ℚ _).sum_repr (matrixCentralizer t)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_comm]; rfl)
  let ε := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk i t)
  choose A m k using fun j => a (ε j).2
  have u : IsUnit ((Int.castRingHom ℚ).mapMatrix (of A)) := linearIndependent_rows_iff_isUnit.1
    ((funext k : (fun j => matrixCentralizer (A j)) = _) ▸ i.comp ε ε.injective : LinearIndependent ℚ fun j => matrixCentralizer (A j))
  exact ⟨of A, m, fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero (by rw [← RingHom.map_det, z, map_zero])⟩
open Polynomial in
theorem boundedDenominator_holds : BoundedDenominatorProperty := fun D D' E e _ => by
  obtain ⟨a, ha⟩ := cut2 E.n
  obtain ⟨b, hb⟩ := nsmul_eq_zero_of_mem_kernel D'.n
  obtain ⟨κ, hk⟩ := Finite.exists_le fun p : _ × _ => (killingMatrix2 D'.L ℤ p.1 p.2).natAbs
  obtain ⟨c, hc⟩ := exists_eval_le_pow (C D'.n.factorial * ((X + C 2) ^ a + C D'.n * (C κ * ((X + C 2) ^ a + C 2) ^ b)) ^ D'.n)
  refine ⟨c, fun G x s n => ?_⟩
  obtain ⟨S, s1, s2⟩ := ha G x s
  have dt : ∀ u v t, LinearGroup.prob e u v ⬝ᵥ matrixCentralizer t = u ⬝ᵥ matrixCentralizer (t ∘ e ∘ .inl) + v ⬝ᵥ matrixCentralizer (t ∘ e ∘ .inr) := fun u v t =>
    (comp_equiv_symm_dotProduct ..).trans (Fintype.sum_sum_type _)
  let K : RationalSubspace D'.n := ⨅ t ∈ S, LinearMap.ker ((dotProductBilin ℚ ℚ).flip (matrixCentralizer (t ∘ e ∘ .inr)))
  have hMemKIff : ∀ z, z ∈ K ↔ ∀ t ∈ S, z ⬝ᵥ matrixCentralizer (t ∘ e ∘ .inr) = 0 := fun z => by simp only [K, Submodule.mem_iInf]; rfl
  have hZeroPairMemGIff : ∀ z, LinearGroup.prob e 0 z ∈ G ↔ z ∈ K := fun z => by simp only [s2, hMemKIff, dt, zero_dotProduct, zero_add]
  have hKBound := hb K _ ⟨(· ∘ e ∘ .inr) '' S, Set.forall_mem_image.2 fun t m i => s1 t m _, fun z => (hMemKIff z).trans
    ⟨fun h => Set.forall_mem_image.2 h, fun h t m => h _ ⟨t, m, rfl⟩⟩⟩
  have hDotMulVec : ∀ v z, v ⬝ᵥ matrixCentralizer (killingMatrix2 D'.L ℤ *ᵥ z) = LinearGroup.bounded_generated_field_properties D' v (matrixCentralizer z) := fun v z =>
    congrArg _ (funext fun i => (Int.castRingHom ℚ).map_mulVec _ z i)
  obtain ⟨A, a1, a2⟩ := exists_nonsingular_matrix_rows ((· ∘ e ∘ .inr) '' S ∪ (killingMatrix2 D'.L ℤ *ᵥ ·) '' {z | matrixCentralizer z ∈ K ∧ ∀ i, |z i| ≤ (((x + 2) ^ a + 2) ^ b : ℕ)}) fun v h =>
    have m := (hMemKIff v).2 fun t m => h _ (.inl ⟨t, m, rfl⟩)
    n v ((hZeroPairMemGIff v).2 m) (indicator2 (W := (ofReal_dotProduct v).comap (killingMatrix2 D'.L ℚ).mulVecLin) hKBound (fun z p q => (hDotMulVec v z).symm.trans (h _ (.inr ⟨z, ⟨p, q⟩, rfl⟩))) m)
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 a2, le_trans ?_ (hc x), fun u v m o => ?_⟩
  · have := det_le (A := A) (abv := AbsoluteValue.abs) (x := (((x + 2) ^ a + D'.n * (κ * ((x + 2) ^ a + 2) ^ b) : ℕ) : ℤ)) fun i j => by
      obtain ⟨t, m, r⟩ | ⟨z, m, r⟩ := a1 i <;> rw [← r]
      · exact (s1 t m _).trans (Int.ofNat_le.2 (Nat.le_add_right ..))
      · exact (rowSchedule (fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hk (j, l)))) m.2).trans (Int.ofNat_le.2 (Nat.le_add_left ..))
    simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  choose r hr using fun i => show ∃ r : ℤ, v ⬝ᵥ matrixCentralizer (A i) = r by
    obtain ⟨t, p, r⟩ | ⟨z, p, r⟩ := a1 i <;> rw [← r]
    · exact ⟨-(u ⬝ᵥ t ∘ e ∘ .inl), (eq_neg_of_add_eq_zero_right ((dt ..).symm.trans ((s2 _).1 m t p))).trans (by simp [dotProduct, matrixCentralizer])⟩
    · exact ⟨0, (hDotMulVec v z).trans (o _ ((hZeroPairMemGIff _).2 p.1))⟩
  have q := congrArg (fun B => (Int.castRingHom ℚ).mapMatrix B *ᵥ v) (adjugate_mul A)
  simp only [map_mul, map_zsmul, map_one, ← mulVec_mulVec, smul_mulVec, one_mulVec] at q
  rw [show (Int.castRingHom ℚ).mapMatrix A *ᵥ v = matrixCentralizer r from funext fun i => (dotProduct_comm ..).trans (hr i)] at q
  refine ⟨A.det.sign • A.adjugate *ᵥ r, ?_⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_smul_eq_zsmul, mul_smul, ← q]
  exact funext fun i => by simp [matrixCentralizer, mulVec, dotProduct]

end PureShimura2.FiniteCoords.Ingredients
