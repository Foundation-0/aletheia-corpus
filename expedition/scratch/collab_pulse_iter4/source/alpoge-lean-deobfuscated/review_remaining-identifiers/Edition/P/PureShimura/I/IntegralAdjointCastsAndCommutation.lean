/- Reading edition
Relates integer and real adjoint matrices through casting and basis expansion, transfers
commutation from integer to real adjoints and to the Hodge metric, and assembles a special
point statement.
-/

import P.PureShimura.C.CongruenceReductionOfIntegerMatrices
import P.PureShimura.K.KillingProjectionsAndAnalyticLines

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.IntegralAdjointCasts
open Matrix PureShimura2.L
variable {D : Datum2}

theorem intMatrixToRat_mul {n : ℕ} (A : SquareMatrix n ℤ) (a : Vec2 n ℤ) : countable_algebraicClosure_rat (matrixCentralizer (A *ᵥ a)) = frameZeroSet A *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) := funext fun i => by
  simp [countable_algebraicClosure_rat, matrixCentralizer, mulVec, dotProduct]
theorem cast_ad_int (g : Vec2 D.n ℤ) : frameZeroSet (ad D.L ℤ g) = ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer g)) := Matrix.ext fun i j => by
  simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    Int.cast_id, eq_intCast, countable_algebraicClosure_rat, matrixCentralizer, Rat.cast_intCast]
theorem ad_real_eq_sum_basis (t : Vec2 D.n ℝ) : ad D.L ℝ t = ∑ i, t i • frameZeroSet (ad D.L ℤ (Pi.single i 1)) := by
  rw [congrArg (ad D.L ℝ) (pi_eq_sum_univ' t), ad_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ad_smul, cast_ad_int, cast_single_eq_single]
    exact congrArg (t i • ad D.L ℝ ·) (funext fun j => by simp [countable_algebraicClosure_rat, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])
theorem commute_ad_real_of_int {z : SquareMatrix D.n ℤ} (h : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) (t : Vec2 D.n ℝ) :
    frameZeroSet z * ad D.L ℝ t = ad D.L ℝ t * frameZeroSet z := by
  simp only [ad_real_eq_sum_basis t, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul, h]
theorem transpose_hodge_commute {z : SquareMatrix D.n ℝ} (h : ∀ t, z * ad D.L ℝ t = ad D.L ℝ t * z) (y : Vec2 D.n ℝ) :
    zᵀ * extendModuli D.L y = extendModuli D.L y * z := by
  have e : ∀ t, ad D.L ℝ (z *ᵥ t) = z * ad D.L ℝ t := fun t => ext_iff_mulVec.2 fun w => by
    rw [ad_mul_vec_antisymm, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm t, mulVec_neg]
  have k : zᵀ * killingMatrix2 D.L ℝ = killingMatrix2 D.L ℝ * z := matrix_ext_of_dot_mul_vec fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, e, e, h a, mul_assoc]
  simp only [extendModuli, twistMatrix, two_smul]
  linear_combination (norm := noncomm_ring) -(2 * (killingMatrix2 D.L ℝ * (h y * ad D.L ℝ y + ad D.L ℝ y * h y))) -
    k * (1 + 2 * ad D.L ℝ y ^ 2)
theorem exists_multiple_mem {x : Vec2 D.n ℝ} (c : D.IsSpecialPoint x) (I : Submodule ℤ (Vec2 D.n ℤ)) (h1 : ∀ a, IsKilledByAd D x (matrixCentralizer a) → a ∈ I)
    (h2 : ∀ g, ∀ a ∈ I, ad D.L ℤ g *ᵥ a ∈ I) (a : Vec2 D.n ℤ) : ∃ t : ℤ, t ≠ 0 ∧ t • a ∈ I := by
  let ι : Vec2 D.n ℤ →ₗ[ℤ] Vec2 D.n ℚ := ((Int.castAddHom ℚ).compLeft (Fin D.n)).toIntLinearMap
  obtain ⟨V, hV⟩ : ∃ V : RationalSubspace D.n, V = Submodule.span ℚ (I.map ι : Set _) := ⟨_, rfl⟩
  have m : ∀ a ∈ I, matrixCentralizer a ∈ V := fun a k => hV ▸ Submodule.subset_span ⟨a, k, rfl⟩
  have hCastRatSmul : ∀ (r : ℚ) (w : Vec2 D.n ℚ), countable_algebraicClosure_rat (r • w) = (r : ℝ) • countable_algebraicClosure_rat w := fun r w => funext fun i => Rat.cast_mul _ _
  have hd : ∀ w, IsKilledByAd D x w → w ∈ V := fun w k => by
    obtain ⟨⟨d, d0⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) w
    choose A e using e
    replace e : matrixCentralizer A = (d : ℚ) • w := funext fun i => (e i).trans (zsmul_eq_mul _ _)
    exact (V.smul_mem_iff (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0))).1 (e ▸ m A (h1 A (by
      rw [IsKilledByAd, e, hCastRatSmul, mulVec_smul, k, smul_zero])))
  have id : ∀ t, ∀ w ∈ V, ad D.L ℝ t *ᵥ countable_algebraicClosure_rat w ∈ project2 V := fun t w k => by
    rw [hV] at k
    induction k using Submodule.span_induction with
    | mem w k =>
      obtain ⟨a, k, rfl⟩ := k
      rw [ad_real_eq_sum_basis, sum_mulVec]
      refine sum_mem fun i _ => ?_
      rw [smul_mulVec]
      exact (project2 V).smul_mem _ ((congrArg (· ∈ project2 V) (intMatrixToRat_mul _ a)).mp (cast_mem_realSpan (m _ (h2 _ a k))))
    | zero => rw [show countable_algebraicClosure_rat (0 : Vec2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]; exact zero_mem _
    | add v w _ _ a b => rw [ratCast_add, mulVec_add]; exact add_mem a b
    | smul r w _ a => rw [hCastRatSmul, mulVec_smul]; exact (project2 V).smul_mem _ a
  have M := admissible_minimal_subspace c.1
  have x1 : x ∈ project2 V := realSpan_le_realSpan_iff.2 (fun w k => hd w (ad_eq_zero_of_shift_bot c.2 x M.2.2 _ (cast_mem_realSpan k))) M.2.2
  have z : ∀ w, (∀ v ∈ V, w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ v = 0) → w = 0 := fun w k => funext fun j => Rat.cast_eq_zero.1 (congrFun
    (killing_nondegenerate_on_real_span ⟨c.1, fun a _ b e => cast_mem_realSpan_iff.1 (ad_cast_mulVec_cast a b ▸ id _ b e), id x⟩ _ (cast_mem_realSpan (hd w (killing_nondegenerate_on_real_span (U := ⊤)
      ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩ _ mem_realSpan_top fun t _ => by
        rw [killing_ad_mulVec_left, ad_mul_vec_antisymm, mulVec_neg, dotProduct_neg, neg_neg, killing_orthogonal_extends_to_real_span k _ (ad_mulVec_mem_of_generators (id t) x x1)]))) (killing_orthogonal_extends_to_real_span k)) j)
  obtain ⟨b, hBMem, hBRelation⟩ := exists_killing_orthogonal_projection V (fun w _ => z w) (matrixCentralizer a)
  rw [← sub_eq_zero.1 (z _ hBRelation), hV] at hBMem
  obtain ⟨⟨t, t0⟩, e⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ hBMem
  rw [Submodule.span_eq] at e
  obtain ⟨A, k, e⟩ := e
  exact ⟨t, nonZeroDivisors.ne_zero t0, (show A = t • a from funext fun i => Int.cast_injective (α := ℚ)
    ((congrFun e i).trans (congrFun (ι.map_smul t a) i).symm)) ▸ k⟩

theorem special_point_assembly (hCombined3 : IntegralScalingHeightBound) (m0 : FrobeniusNorm) (hIgnore : Transfer4) (pc : hasSizeBound) (reduction_main2 : ChartVariationExists) (frameworkInput : F.SpecialPointCountabilityAndDensity) : CorrespondenceCommutesWithCentralizer := by
  intro D C σ y y' u h z hz N p
  have hTransportModel : ∀ σ x x' v a, C.GaloisCompatibleData σ x x' v → IsKilledByAd D x (matrixCentralizer a) → ∃ a', IsKilledByAd D x' (matrixCentralizer a') ∧
      ∀ N, 0 < N → height_mul2 N (v N) *ᵥ reduceMod3 N a = reduceMod3 N a' := fun σ x x' v a k H => by
    obtain ⟨v', w, -⟩ := (m0 D (correspondenceOfDatum C) σ x x' v k).1
    obtain ⟨a', H', l⟩ := reduction_main2 D (correspondenceOfDatum C) σ x x' v _ (pc D D C C) k H
    obtain ⟨a', rfl, e⟩ := ((hIgnore D v v' w).1 _ _ l).2.2.2.2.2 a rfl
    exact ⟨a', H', fun N p => reduce_mulVec2.symm.trans (forall_dvd_iff_reduce_eq.1 (e N p))⟩
  obtain ⟨x, -, c⟩ := closure_nonempty_iff.1 ⟨y, (frameworkInput D).2.2 ⊤ y ⟨(C.wf _ _ _ _ h).1, fun _ _ _ _ => trivial, mem_realSpan_top⟩⟩
  have q : 0 < 3 * N := by omega
  obtain ⟨x', v, k, e⟩ := (correspondenceOfDatum C).tot _ σ y y' u q (dvd_mul_right _ _) h x c.1
  obtain ⟨v', w, k', -⟩ := (m0 D (correspondenceOfDatum C) σ x x' v k).1
  have hMapInvFirst := fun N p => congr_iff_limMatrix_eq.1 (w.inv N p).1
  have hMapInvSecond := fun N p => congr_iff_limMatrix_eq.1 (w.inv N p).2
  simp only [map_mul, map_one] at hMapInvFirst hMapInvSecond
  have st : ∀ z ∈ {z : SquareMatrix D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, (frameZeroSet z)ᵀ * extendModuli D.L x = extendModuli D.L x * frameZeroSet z ∧
      ∃ z' ∈ {z : SquareMatrix D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, ConsistentWithZero v' z z' := fun z hz => by
    have cm : ∀ N, 0 < N → ∀ g, height_mul2 N (v' N * z * v N) * height_mul2 N (ad D.L ℤ g) = height_mul2 N (ad D.L ℤ g) * height_mul2 N (v' N * z * v N) :=
      fun N p g => by
        have a := congr_iff_limMatrix_eq.1 (w.monoElt N p g).1
        have b := congrArg (height_mul2 N) (hz (v N *ᵥ g))
        have hInvFirstAt := hMapInvFirst N p
        have hInvSecondAt := hMapInvSecond N p
        simp only [map_mul] at a b ⊢
        generalize height_mul2 N (v N) = V, height_mul2 N (v' N) = V', height_mul2 N z = Z, height_mul2 N (ad D.L ℤ g) = G,
          height_mul2 N (ad D.L ℤ (v N *ᵥ g)) = G' at a b hInvFirstAt hInvSecondAt ⊢
        linear_combination (norm := noncomm_ring) V' * Z * a + V' * b * V - V' * G' * hInvSecondAt * Z * V - V' * a * V' * Z * V +
          hInvFirstAt * G * V' * Z * V
    let I : Submodule ℤ (Vec2 D.n ℤ) := AddSubgroup.toIntSubmodule
      { carrier := {a | ∃ b, ∀ N, 0 < N → height_mul2 N (v' N * z * v N) *ᵥ reduceMod3 N a = reduceMod3 N b}
        add_mem' := fun ⟨a, s⟩ ⟨b, t⟩ => ⟨a + b, fun N p => by rw [map_add, map_add, mulVec_add, s N p, t N p]⟩
        zero_mem' := ⟨0, fun N p => by rw [map_zero, mulVec_zero]⟩
        neg_mem' := fun ⟨a, s⟩ => ⟨-a, fun N p => by rw [map_neg, map_neg, mulVec_neg, s N p]⟩ }
    have s : ∀ i j, ∃ c, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ (v' N * z * v N) i j - c := fun i j => by
      obtain ⟨t, t0, b, hb⟩ := exists_multiple_mem c I (fun a H => by
        obtain ⟨a', H', s⟩ := hTransportModel _ _ _ _ a k H
        obtain ⟨b, -, t⟩ := hTransportModel _ _ _ _ (z *ᵥ a') k' (by
          rw [IsKilledByAd, intMatrixToRat_mul, mulVec_mulVec, ← commute_ad_real_of_int hz, ← mulVec_mulVec, H', mulVec_zero])
        exact ⟨b, fun N p => by rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, s N p, ← t N p, reduce_mulVec2]⟩)
        (fun g a ⟨b, s⟩ => ⟨ad D.L ℤ g *ᵥ b, fun N p => by
          rw [reduce_mulVec2, reduce_mulVec2, mulVec_mulVec, cm N p, ← mulVec_mulVec, s N p]⟩) (Pi.single j 1)
      exact (hom_isSaturated (f := fun N => (v' N * z * v N) i j) (c := b i) (fun N N' p d => (congr_iff_limMatrix_eq.2 (by
        simp only [map_mul, congr_iff_limMatrix_eq.1 (w.action_entry_compatible N N' p d).1, congr_iff_limMatrix_eq.1 (w.action_entry_compatible N N' p d).2]) :
          sameValueAt N (v' N * z * v N) (v' N' * z * v N')) i j) t0 fun N p => by
            have := forall_dvd_iff_reduce_eq.2 (reduce_mulVec2.trans (hb N p)) i
            rwa [mulVec_smul, mulVec_single_one] at this).imp fun _ => And.right
    choose z' s using s
    replace s : ∀ N, 0 < N → height_mul2 N (v' N * z * v N) = height_mul2 N (of z') := fun N p => congr_iff_limMatrix_eq.1 fun i j => s i j N p
    exact ⟨transpose_hodge_commute (commute_ad_real_of_int hz) x, of z', fun g => eq_of_forall_reduce_eq fun N p => by rw [map_mul, map_mul, ← s N p, cm N p],
      fun N p => by rw [← s N p, map_mul, map_mul, mul_assoc _ (height_mul2 N (v N)), hMapInvSecond N p, mul_one]⟩
  obtain ⟨z', -, r⟩ := (st z hz).2
  obtain rfl := eq_of_consistent hCombined3 (hodgeMetric_posDef2 (connectedComponentIn_subset _ _ c.1)) (fun N N' p d => (w.action_entry_compatible N N' p d).2)
    (fun N p => (w.inv N p).1) (C.wf _ _ _ _ k').2.2.1 _ st z hz z' r
  have d := dvd_mul_left N 3
  rw [congr_iff_limMatrix_eq, map_mul, map_mul, congr_iff_limMatrix_eq.1 ((C.wf _ _ _ _ h).2.2.2.1 N _ q d),
    ← congr_iff_limMatrix_eq.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (e i j), ← congr_iff_limMatrix_eq.1 (w.action_entry_compatible N _ q d).1]
  linear_combination (norm := noncomm_ring) hMapInvSecond N p * height_mul2 N z' * height_mul2 N (v N) - height_mul2 N (v N) * r N p * height_mul2 N (v N) -
    height_mul2 N (v N) * height_mul2 N z' * hMapInvFirst N p

end PureShimura2.LinearGroup.IntegralAdjointCasts
