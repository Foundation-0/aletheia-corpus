/- Reading edition
Derives the dual direction between equation bounds and spanning bounds, bounds bilinear
forms by entry sizes, and finds small integer vectors orthogonal under the Killing form,
yielding small points avoiding a polynomial.
-/

import P.SpecialPoints.K.KillingMatrixAndReductionCoverBounds
import P.PureShimura.B.BasisSelectionForReductionBound

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.LinearGroup.HeightBoundedSubspaces
open Matrix PureShimura2.L PureShimura2.Datum2
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat)
open ThetaMatrixArithmetic (queryKey)
theorem span_to_cutout_of_cutout_to_span {n c : ℕ} (H : ∀ (W : RationalSubspace n) X, CutOutInWeight2 W X → SpannedByBounded W ((X + 2) ^ c)) : ∀ (V : RationalSubspace n) X, SpannedByBounded V X → CutOutInWeight2 V ((X + 2) ^ c) := by
  intro V X h
  have m : ∀ w, w ∈ ⨅ x ∈ V, ofReal_dotProduct x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | matrixCentralizer a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (indicator2 (W := ofReal_dotProduct w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (matrixCentralizer a ∈ ⨅ x ∈ V, ofReal_dotProduct x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (indicator2 (W := ofReal_dotProduct x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
end PureShimura2.LinearGroup.HeightBoundedSubspaces
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.HeightBoundedSubspaces
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat)
attribute [local irreducible] PureShimuraBounds2.A
set_option maxSynthPendingDepth 3
variable {D : Datum2}
theorem norm_toBilin_le_of_entry_bound {n s : ℕ} {M : SquareMatrix n ℝ} (h : ∀ i j, |M i j| ≤ s) (u x : Vec2 n ℝ) : ‖toBilin' M u x‖ ≤ (n * (n * s) : ℕ) * ‖u‖ * ‖x‖ := by
  have a : ∀ (f g : Fin n → ℝ) (a b : ℝ), (∀ i, |f i| ≤ a) → (∀ i, |g i| ≤ b) → |f ⬝ᵥ g| ≤ n * (a * b) := fun f g a b p q =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) ((abs_nonneg _).trans (p i)))).trans_eq (by simp))
  rw [toBilin'_apply', Real.norm_eq_abs]
  exact (a u (M *ᵥ x) ‖u‖ _ (fun i => norm_le_pi_norm u i) fun i => a (M i) x s ‖x‖ (h i) fun j => norm_le_pi_norm x j).trans_eq
    (by push_cast; ring)
open Polynomial in
theorem exists_small_projection_vector (ke : PureShimuraBounds2.EffectiveStabilizerBounds.AuxiliaryDimensionWitnessBound) {sizeBound11 : ℕ} (hSpecialLinear4 : PureShimuraBounds2.ScaleAtLeast65536 sizeBound11) (sz : PureShimuraBounds2.Setup6.SizeAtMost2 D sizeBound11) (t₀ : Vec2 D.n ℤ) (ht : ∀ i, |t₀ i| ≤ sizeBound11) :
    ∃ c ≤ PureShimuraBounds2.A 35 sizeBound11, ∀ V y (B : ℕ), D.TorsionMatrixCompatibility V y → SpannedByBounded V B → ∃ (l : ℤ) (w : Vec2 D.n ℤ), 0 < l ∧ matrixCentralizer w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • matrixCentralizer t₀ - matrixCentralizer w) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  have hn := sz.1
  obtain ⟨a, _, ha⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (ke (D.n + 1) (PureShimuraBounds2.A 1 sizeBound11) (PureShimuraBounds2.Setup6.hundred_le_lam hSpecialLinear4) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hSpecialLinear4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSpecialLinear4 | apply PureShimuraBounds2.Setup6.segmentProfile hSpecialLinear4 | apply PureShimuraBounds2.Setup6.scale2 hSpecialLinear4 | apply PureShimuraBounds2.Setup6.toPoint2 hSpecialLinear4)) (i := 21)
  obtain ⟨b, _, hb⟩ := ke D.n sizeBound11 hSpecialLinear4 hn
  replace hb := span_to_cutout_of_cutout_to_span hb
  obtain ⟨K, _, hK⟩ : ∃ K ≤ PureShimuraBounds2.A 3 sizeBound11, ∀ p : Fin D.n × Fin D.n, max (killingMatrix2 D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs ≤ K :=
    (PureShimuraBounds2.EffectiveStabilizerBounds.B.exists_killing_entry_bound hSpecialLinear4 sz).elim fun _ k => ⟨_, le_rfl, fun p => max_le ((k.2 p).trans k.1)
      (PureShimuraBounds2.Setup6.standardProductBasis (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (ht _))))⟩
  have K1 : ∀ i j, |killingMatrix2 D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H', H⟩ := PureShimuraBounds2.Setup6.exists_eval_shifted_power_bound (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hSpecialLinear4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSpecialLinear4 | apply PureShimuraBounds2.Setup6.segmentProfile hSpecialLinear4 | apply PureShimuraBounds2.Setup6.scale2 hSpecialLinear4 | apply PureShimuraBounds2.Setup6.toPoint2 hSpecialLinear4), fun V y B h sp => ?_⟩
  obtain ⟨S, s1, s2⟩ := hb V B sp
  obtain ⟨W, m⟩ : ∃ W : RationalSubspace (D.n + 1), ∀ p, p ∈ W ↔ p ∘ Fin.succ ∈ V ∧
      ∀ x ∈ V, (p 0 • matrixCentralizer t₀ - p ∘ Fin.succ) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0 :=
    ⟨V.comap (LinearMap.funLeft ℚ ℚ Fin.succ) ⊓ ⨅ x ∈ V, (ofReal_dotProduct (killingMatrix2 D.L ℚ *ᵥ x)).comap
      ((LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ).smulRight (matrixCentralizer t₀) - LinearMap.funLeft ℚ ℚ Fin.succ), fun p => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]
        exact and_congr Iff.rfl (forall₂_congr fun x _ => Eq.congr_left (dotProduct_comm (killingMatrix2 D.L ℚ *ᵥ x) (p 0 • matrixCentralizer t₀ - p ∘ Fin.succ)))⟩
  have e0 : ∀ (p : Vec2 (D.n + 1) ℚ) (r : ℤ) (s : Vec2 D.n ℤ), p ⬝ᵥ matrixCentralizer (Fin.cons r s) = p 0 * r + (p ∘ Fin.succ) ⬝ᵥ matrixCentralizer s :=
    fun p r s => Fin.sum_univ_succ _
  have hCastNeg : ∀ {n} (u : Vec2 n ℤ), matrixCentralizer (-u) = -matrixCentralizer u := fun u => funext fun _ => Int.cast_neg _
  have e2 : ∀ (p : Vec2 (D.n + 1) ℚ) (s : Vec2 D.n ℤ), p ⬝ᵥ matrixCentralizer (Fin.cons (t₀ ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ s) (-(killingMatrix2 D.L ℤ *ᵥ s))) =
      (p 0 • matrixCentralizer t₀ - p ∘ Fin.succ) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ matrixCentralizer s := fun p s => by
    have hKillingMulVecCast : killingMatrix2 D.L ℚ *ᵥ matrixCentralizer s = matrixCentralizer (killingMatrix2 D.L ℤ *ᵥ s) := (PrimeFiltrationFamily.int_cast_mulVec_rat _ _).symm
    have hCastDotProduct : ∀ u : Vec2 D.n ℤ, ((t₀ ⬝ᵥ u : ℤ) : ℚ) = matrixCentralizer t₀ ⬝ᵥ matrixCentralizer u := fun u => by simp [dotProduct, matrixCentralizer]
    rw [e0, hKillingMulVecCast, hCastDotProduct, hCastNeg, dotProduct_neg, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_add_neg]
  have hMonotoneBound := mono (ha W ((B + 2) ^ b + D.n * (K * B) + D.n * (K * (D.n * (K * B)))) ⟨(fun s => Fin.cons 0 s) '' S ∪
    (fun s => Fin.cons (t₀ ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ s) (-(killingMatrix2 D.L ℤ *ᵥ s))) '' {a | matrixCentralizer a ∈ V ∧ ∀ i, |a i| ≤ B}, ?_, fun p => ?_⟩) (H B)
  rotate_left
  · rintro _ (⟨s, q, rfl⟩ | ⟨s, q, rfl⟩)
    · exact Fin.cases (abs_zero.trans_le (Int.natCast_nonneg _)) fun i => (s1 s q i).trans (Int.ofNat_le.2 (by omega))
    · have k : ∀ i, |(killingMatrix2 D.L ℤ *ᵥ s) i| ≤ (D.n * (K * B) : ℕ) := fun i => rowSchedule (K1 i) q.2
      exact Fin.cases ((rowSchedule K2 k).trans (Int.ofNat_le.2 (by omega))) fun i => (abs_neg _).trans_le ((k i).trans (Int.ofNat_le.2 (by omega)))
  · rw [m, s2, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_image]
    simp only [e2]
    simp only [e0, Int.cast_zero, mul_zero, zero_add]
    exact and_congr Iff.rfl ⟨fun k s q => k _ q.1, fun k x q =>
      indicator2 (W := (ofReal_dotProduct (p 0 • matrixCentralizer t₀ - p ∘ Fin.succ)).comap (killingMatrix2 D.L ℚ).mulVecLin) sp (fun a u v => k ⟨u, v⟩) q⟩
  obtain ⟨⟨N, hNSpec, d⟩, -⟩ := overflow_le_bucket_capacity D V y h
  obtain ⟨u, u1, hUSpec⟩ := d t₀
  obtain ⟨p, p1, p2, hPZeroNeZero⟩ : ∃ p : Vec2 (D.n + 1) ℤ, matrixCentralizer p ∈ W ∧ (∀ i, |p i| ≤ ((B + 2) ^ c : ℕ)) ∧ p 0 ≠ 0 := by
    by_contra! z
    exact (Nat.cast_ne_zero.2 hNSpec.ne' : (N : ℚ) ≠ 0) (indicator2 (W := LinearMap.ker (LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ)) hMonotoneBound
      (fun a u v => Int.cast_eq_zero.2 (z a u v)) ((m (Fin.cons N (matrixCentralizer u))).2 ⟨u1, hUSpec⟩))
  wlog l : 0 < p 0 generalizing p
  · exact this (-p) (by rw [hCastNeg]; exact neg_mem p1) (fun i => (abs_neg _).trans_le (p2 i)) (neg_ne_zero.2 hPZeroNeZero)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 l) hPZeroNeZero))
  exact ⟨p 0, p ∘ Fin.succ, l, ((m _).1 p1).1, ((m _).1 p1).2, fun i => p2 _⟩
end PureShimura2.GeometricPointStabilizers.bigN
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.HeightBoundedSubspaces
attribute [local irreducible] PureShimuraBounds2.A
set_option maxSynthPendingDepth 3
open Polynomial in
theorem small_nonvanishing_point_exists : PureShimuraBounds2.EffectiveStabilizerBounds.reductionStabilizerBound := fun ke D sizeBound11 hSpecialLinear4 sz pt => by
  obtain ⟨t₀, ht, h0⟩ := pt
  replace h0 : ∀ x ∈ D.X, ‖x‖ ≤ -bounded_generated_field_properties D (countable_algebraicClosure_rat (matrixCentralizer t₀)) x := h0
  have hn := sz.1
  obtain ⟨c₁, _, pj⟩ := exists_small_projection_vector ke hSpecialLinear4 sz t₀ ht
  obtain ⟨s₀, _, hs⟩ := PureShimuraBounds2.EffectiveStabilizerBounds.B.exists_killing_entry_bound hSpecialLinear4 sz
  obtain ⟨K, _, hA⟩ : ∃ K ≤ PureShimuraBounds2.A 5 sizeBound11, ∀ u x, ‖toBilin' (killingMatrix2 D.L ℝ) u x‖ ≤ (K : ℝ) * ‖u‖ * ‖x‖ := ⟨D.n * (D.n * s₀), by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hSpecialLinear4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSpecialLinear4 | apply PureShimuraBounds2.Setup6.segmentProfile hSpecialLinear4 | apply PureShimuraBounds2.Setup6.scale2 hSpecialLinear4 | apply PureShimuraBounds2.Setup6.toPoint2 hSpecialLinear4,
    norm_toBilin_le_of_entry_bound fun i j => by
      rw [show killingMatrix2 D.L ℝ i j = (killingMatrix2 D.L ℤ i j : ℤ) by simp [killingMatrix2], ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hs (i, j)⟩
  have hK := le_refl (K : ℝ)
  obtain ⟨c, H', H⟩ := PureShimuraBounds2.Setup6.exists_eval_shifted_power_bound ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hSpecialLinear4 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSpecialLinear4 | apply PureShimuraBounds2.Setup6.segmentProfile hSpecialLinear4 | apply PureShimuraBounds2.Setup6.scale2 hSpecialLinear4 | apply PureShimuraBounds2.Setup6.toPoint2 hSpecialLinear4), fun V y B κ P h sp hBound ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace hBound := hBound.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp hBound ⊢
  obtain ⟨l, w, hOneLeL, hWidthBound, hDistBound, hWeights⟩ := pj V y Y h sp
  obtain ⟨m, g, hDimBound, g1, -, g2⟩ := right_independent_of_basis_change (fun a => matrixCentralizer a ∈ V ∧ ∀ i, |a i| ≤ Y) (indicator2 sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, hZEq⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← hZEq] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) hWidthBound)))
  obtain ⟨ν, n1, hNuSpec⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • matrixCentralizer w + ∑ l, (ν l : ℚ) • matrixCentralizer (g l)) P ≠ 0 := by
    by_contra! z
    have := eq_zero_of_vanish_on_grid3 _ _ hBound z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : Vec2 D.n ℤ, ∑ l, (ν l : ℚ) • matrixCentralizer (g l) = matrixCentralizer s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [matrixCentralizer, Finset.sum_apply], fun i =>
      (rowSchedule (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (hZEq ▸ Nat.mul_le_mul_right _ hDimBound))⟩
  have hsMemV : matrixCentralizer s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at hNuSpec
  have e : ∀ (k : ℤ) (u : Vec2 D.n ℤ), matrixCentralizer (k • u + s) = (k : ℚ) • matrixCentralizer u + matrixCentralizer s := fun k u => funext fun i => by simp [matrixCentralizer]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -bounded_generated_field_properties D (countable_algebraicClosure_rat (matrixCentralizer (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : countable_algebraicClosure_rat (matrixCentralizer (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • countable_algebraicClosure_rat (matrixCentralizer t₀) + countable_algebraicClosure_rat (matrixCentralizer s) :=
      funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer]
    have hAAtS := hA (countable_algebraicClosure_rat (matrixCentralizer s)) x
    have hNormSLeZ : ‖countable_algebraicClosure_rat (matrixCentralizer s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, countable_algebraicClosure_rat, matrixCentralizer, Rat.cast_intCast]; exact_mod_cast s2 i
    have hNormProductLe := mul_le_mul_of_nonneg_right (mul_le_mul hK hNormSLeZ (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have hNormXBound := h0 x hx
    have hScaledNormBound := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast hOneLeL : (1 : ℝ) ≤ l) hNormXBound (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at hAAtS
    rw [bounded_generated_field_properties] at hScaledNormBound
    rw [e', bounded_generated_field_properties, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (countable_algebraicClosure_rat (matrixCentralizer s) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, hxSpec⟩ := exists_point3 (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ hWidthBound) hsMemV) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, hDistBound x hx, smul_zero]
  · refine ⟨_, x, x1, hxSpec, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (hWeights i) (Int.natCast_nonneg _)
end PureShimura2.GeometricPointStabilizers.bigN
