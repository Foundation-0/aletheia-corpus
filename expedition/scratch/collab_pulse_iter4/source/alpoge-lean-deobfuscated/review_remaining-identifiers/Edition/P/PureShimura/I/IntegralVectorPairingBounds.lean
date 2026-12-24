/- Reading edition
Produces points attached to integral vectors from Killing orthogonality conditions and
finds bounded integral vectors approximating a fixed vector up to Killing orthogonality.
-/

import P.PureShimura.P.PolynomialHeightBoundsForSubspaces
import P.PureShimura.P.PositiveDefiniteNormComparisons
import P.PureShimura.C.ComplexStructureProjectors
import P.PureShimura.D.DomainCayleySurjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.HeightBoundedSubspaces
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat)
variable {D : Datum2}

theorem overflow_le_bucket_capacity : F.SpecialLieStructure := polynomial_perturbation_bounds_hold cayley_param_bijection lie_domain_chart_structure bounded_frobenius_prime_holds domain_automorphism_properties3
theorem exists_point3 {V : RationalSubspace D.n} {y : Vec2 D.n ℝ} {t t' : Vec2 D.n ℤ} (pr : ∀ x ∈ D.X, ‖x‖ ≤ -bounded_generated_field_properties D (countable_algebraicClosure_rat (matrixCentralizer t')) x) (h : D.TorsionMatrixCompatibility V y)
    (m : matrixCentralizer t ∈ V) (o : ∀ x ∈ V, (matrixCentralizer t' - matrixCentralizer t) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) : ∃ x ∈ D.subspaceSlice V y, RationalSlTwoFrame D V t x := by
  obtain ⟨⟨N, d⟩, e, -⟩ := overflow_le_bucket_capacity D V y h
  obtain ⟨v, pj⟩ := (e N).1 d
  obtain ⟨x, hx, -, p⟩ := DomainOrbitGeometry.zilber_pink_main D t' V y N v pr h pj
  have k : (N : ℚ) • matrixCentralizer t = matrixCentralizer (v *ᵥ t') := sub_eq_zero.1 (PrimeFiltrationFamily.trace_form_nondegenerate h (sub_mem (V.smul_mem _ m) (pj.2 t').1) fun a ha => by
    have a1 := (pj.2 t').2 a ha
    have a2 := o a ha
    rw [sub_dotProduct, sub_eq_zero] at a2
    rwa [sub_dotProduct, smul_dotProduct, a2, ← smul_dotProduct, ← sub_dotProduct] at a1)
  exact ⟨x, hx, m, fun a ha z => p a ha (by rw [← k, mulVec_smul, z, smul_zero])⟩

open Polynomial in
theorem consequence_of_common_and_shared (t₀ : Vec2 D.n ℤ) : ∃ c : ℕ, ∀ V y (B : ℕ), D.TorsionMatrixCompatibility V y → SpannedByBounded V B → ∃ (l : ℤ) (w : Vec2 D.n ℤ), 0 < l ∧ matrixCentralizer w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • matrixCentralizer t₀ - matrixCentralizer w) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  obtain ⟨a, ha⟩ := nsmul_eq_zero_of_mem_kernel (D.n + 1)
  obtain ⟨b, hb⟩ := cut2 D.n
  obtain ⟨K, hK⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => max (killingMatrix2 D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs
  have K1 : ∀ i j, |killingMatrix2 D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H⟩ := exists_eval_le_pow (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun V y B h sp => ?_⟩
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
    have hMulVecCast : killingMatrix2 D.L ℚ *ᵥ matrixCentralizer s = matrixCentralizer (killingMatrix2 D.L ℤ *ᵥ s) := (int_cast_mulVec_rat _ _).symm
    have hCastDotProduct : ∀ u : Vec2 D.n ℤ, ((t₀ ⬝ᵥ u : ℤ) : ℚ) = matrixCentralizer t₀ ⬝ᵥ matrixCentralizer u := fun u => by simp [dotProduct, matrixCentralizer]
    rw [e0, hMulVecCast, hCastDotProduct, hCastNeg, dotProduct_neg, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_add_neg]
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
