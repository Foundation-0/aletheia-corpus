/- Reading edition
Bounds denominators of Killing-orthogonal projections onto rational subspaces using Gram
determinants, idempotent eigen-decompositions with bounded integer eigenvalues and
adjugate formulas, then derives a bound on center level.
-/

import Mathlib
import P.PureShimura.L.LadicLieAlgebraTorsionBoundStatements

set_option autoImplicit false

noncomputable section
namespace PureShimura2.BinaryPolynomial2
open Matrix

section
variable {n : ℕ} (L : LieLattice2 n)

theorem trace_structure_const_cast (R : Type) [CommRing R] (i j : Fin n) :
    trace ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) =
      (((L.c i * L.c j).trace : ℤ) : R) := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem killingMatrix_mulVec_apply (R : Type) [CommRing R] (x : Vec2 n R) (k : Fin n) :
    (killingMatrix2 L R *ᵥ x) k = trace ((L.c k).map (Int.cast : ℤ → R) * ad L R x) := by
  have : ad L R x = ∑ j, x j • (L.c j).map (Int.cast : ℤ → R) := rfl
  rw [this, Finset.mul_sum, Matrix.trace_sum]
  simp only [mulVec, dotProduct, killingMatrix2, Matrix.of_apply, Matrix.mul_smul, Matrix.trace_smul, trace_structure_const_cast, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem killing_dot_eq_trace (R : Type) [CommRing R] (x y : Vec2 n R) :
    x ⬝ᵥ killingMatrix2 L R *ᵥ y = trace (ad L R x * ad L R y) := by
  have : ad L R x = ∑ k, x k • (L.c k).map (Int.cast : ℤ → R) := rfl
  rw [this, Finset.sum_mul, Matrix.trace_sum]
  simp only [dotProduct, killingMatrix_mulVec_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem killingMatrix_eq_map_int (R : Type) [CommRing R] : killingMatrix2 L R = (killingMatrix2 L ℤ).map (Int.castRingHom R) := by
  ext i j; simp [killingMatrix2]

theorem killing_det_ne_zero5 (J : Vec2 n ℝ) (hIndexJ : J ∈ periodPoints2 L) : (killingMatrix2 L ℤ).det ≠ 0 := by
  intro h0
  have h1 : (killingMatrix2 L ℝ).det = 0 := by
    rw [killingMatrix_eq_map_int, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have h2 := hIndexJ.2.det_pos
  rw [det_neg, det_mul, h1] at h2
  simp at h2

theorem killing_det_complex_eq_cast (hdk : (killingMatrix2 L ℤ).det ≠ 0) : (killingMatrix2 L ℂ).det = ((killingMatrix2 L ℤ).det : ℂ) := by
  rw [killingMatrix_eq_map_int, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp

theorem eq_zero_of_ad_eq_zero4 (hdk : (killingMatrix2 L ℤ).det ≠ 0) (x : Vec2 n ℂ) (hx : ad L ℂ x = 0) : x = 0 := by
  have hk : (killingMatrix2 L ℂ).det ≠ 0 := by rw [killing_det_complex_eq_cast L hdk]; exact_mod_cast hdk
  apply Matrix.eq_zero_of_mulVec_eq_zero hk
  funext k; simp [killingMatrix_mulVec_apply, hx]

def adLinear3 (R : Type) [CommRing R] : Vec2 n R →ₗ[R] SquareMatrix n R where
  toFun := ad L R
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' s x := by simp [ad, Finset.smul_sum, smul_smul]

theorem det_smul_eq_adjugate_killing (x : Vec2 n ℂ) :
    ((killingMatrix2 L ℤ).det : ℂ) • x = ((killingMatrix2 L ℤ).adjugate.map (Int.castRingHom ℂ)) *ᵥ (killingMatrix2 L ℂ *ᵥ x) := by
  have h1 : ((killingMatrix2 L ℤ).adjugate.map (Int.castRingHom ℂ)) * killingMatrix2 L ℂ = ((killingMatrix2 L ℤ).det : ℂ) • (1 : SquareMatrix n ℂ) := by
    rw [killingMatrix_eq_map_int L ℂ, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
      Matrix.adjugate_mul, ← RingHom.map_det]; simp
  rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]

end

theorem idempotent_mul_aeval {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → SquareMatrix n ℂ}
    (he : CompleteOrthogonalIdempotents e) (t : ι → ℂ) (χ : ι) (q : Polynomial ℤ) :
    e χ * Polynomial.aeval (∑ ψ, t ψ • e ψ) q = Polynomial.aeval (t χ) q • e χ := by
  have hA : e χ * (∑ ψ, t ψ • e ψ) = t χ • e χ := by
    simp [Finset.mul_sum, mul_smul_comm, he.toOrthogonalIdempotents.mul_eq]
  induction q using Polynomial.induction_on with
  | C a =>
    have h1 : Polynomial.aeval (∑ ψ, t ψ • e ψ) (Polynomial.C a) = (a : SquareMatrix n ℂ) := by simp
    have h2 : Polynomial.aeval (t χ) (Polynomial.C a) = (a : ℂ) := by simp
    rw [h1, h2, ← zsmul_eq_mul', Int.cast_smul_eq_zsmul]
  | add p q hp hq => rw [map_add, map_add, mul_add, hp, hq, add_smul]
  | monomial m a ih =>
    have e1 : Polynomial.C a * Polynomial.X ^ (m + 1) = (Polynomial.C a * Polynomial.X ^ m) * Polynomial.X := by ring
    rw [e1, map_mul (Polynomial.aeval (∑ ψ, t ψ • e ψ)) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X,
      map_mul (Polynomial.aeval (t χ)) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X, ← mul_assoc, ih, Polynomial.aeval_X, Polynomial.aeval_X, smul_mul_assoc, hA, smul_smul]

theorem exists_int_coeffs_of_bounded_eigen {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → SquareMatrix n ℂ}
    (he : CompleteOrthogonalIdempotents e) (c : ℕ) (A : SquareMatrix n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range e))
    (hDataZ : residualTerm2 c A) : ∃ a : ι → ℤ, A = ∑ χ, (a χ : ℂ) • e χ ∧ ∀ χ, |a χ| ≤ c := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hA
  unfold residualTerm2 at hDataZ
  have key : ∀ χ, ∃ a : ℤ, |a| ≤ c ∧ t χ • e χ = (a : ℂ) • e χ := by
    intro χ
    by_cases h0 : e χ = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    have h1 := idempotent_mul_aeval he t χ (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i))
    rw [hDataZ, mul_zero, eq_comm, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_int_eq, eq_intCast, map_intCast] at h1
      obtain ⟨i, hi, hFactorZero⟩ := Finset.prod_eq_zero_iff.1 h1
      exact ⟨i, abs_le.2 (Finset.mem_Icc.1 hi), by rw [sub_eq_zero.1 hFactorZero]⟩
    · exact absurd h1 h0
  choose a ha using key
  exact ⟨a, Finset.sum_congr rfl fun χ _ => (ha χ).2, fun χ => (ha χ).1⟩

theorem trace_idempotent_eq_nat {n : ℕ} {e : SquareMatrix n ℂ} (h : IsIdempotentElem e) :
    ∃ r : ℕ, trace e = r ∧ (r = 0 → e = 0) := by
  have hi : IsIdempotentElem (Matrix.toLin' e) := by
    unfold IsIdempotentElem; rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h.eq]
  refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' e)), ?_, fun h0 => ?_⟩
  · rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace]
  · rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact Matrix.toLin'.map_eq_zero_iff.1 h0

theorem exists_int_of_padicNorm_le_one (q : ℚ) (h : ∀ (l : ℕ) [Fact l.Prime], padicNorm l q ≤ 1) : ∃ z : ℤ, q = z := by
  by_contra hq
  have hd : q.den ≠ 1 := fun h1 => hq ⟨q.num, (Rat.coe_int_num_of_den_eq_one h1).symm⟩
  obtain ⟨l, hl, hLDvd⟩ := Nat.exists_prime_and_dvd hd
  haveI := Fact.mk hl
  have h2 : padicNorm l (q.num : ℚ) < 1 := by
    rw [← Rat.mul_den_eq_num, padicNorm.mul]
    calc padicNorm l q * padicNorm l (q.den : ℚ) ≤ 1 * padicNorm l (q.den : ℚ) :=
          mul_le_mul_of_nonneg_right (h l) (padicNorm.nonneg _)
      _ < 1 := by rw [one_mul]; exact (padicNorm.nat_lt_one_iff _).2 hLDvd
  have h3 := (padicNorm.int_lt_one_iff _).1 h2
  have h4 : l ∣ q.num.natAbs := Int.natCast_dvd.1 h3
  exact hl.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h4 q.reduced) hLDvd)

section
variable {n : ℕ} (L : LieLattice2 n)

theorem killing_eq_weighted_coeff_sum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {e : ι → SquareMatrix n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ)
    (w : κ → Vec2 n ℂ) (a : κ → ι → ℤ) (ha : ∀ i, ad L ℂ (w i) = ∑ χ, (a i χ : ℂ) • e χ) (i j : κ) :
    w i ⬝ᵥ killingMatrix2 L ℂ *ᵥ w j = ((∑ χ, a i χ * a j χ * (r χ : ℤ) : ℤ) : ℂ) := by
  have hmul : ∀ χ ψ, trace (e χ * e ψ) = if χ = ψ then (r χ : ℂ) else 0 := by
    intro χ ψ; rw [he.toOrthogonalIdempotents.mul_eq]; split_ifs <;> simp [hr]
  rw [killing_dot_eq_trace, ha, ha, Finset.sum_mul, Matrix.trace_sum]
  push_cast
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, hmul, smul_eq_mul]
  simp [mul_comm, mul_left_comm, mul_assoc]

theorem sum_idempotent_ranks_eq {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → SquareMatrix n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ) : ∑ χ, r χ = n := by
  have : ((∑ χ, r χ : ℕ) : ℂ) = n := by
    push_cast; simp_rw [← hr]; rw [← Matrix.trace_sum, he.complete, Matrix.trace_one]; simp
  exact_mod_cast this

theorem abs_weighted_coeff_sum_le {ι κ : Type} [Fintype ι] [DecidableEq ι] {e : ι → SquareMatrix n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ)
    (c : ℕ) (a : κ → ι → ℤ) (hac : ∀ i χ, |a i χ| ≤ c) (i j : κ) :
    |∑ χ, a i χ * a j χ * (r χ : ℤ)| ≤ ((c ^ 2 * n : ℕ) : ℤ) := by
  calc |∑ χ, a i χ * a j χ * (r χ : ℤ)| ≤ ∑ χ, |a i χ * a j χ * (r χ : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ χ, (c : ℤ) ^ 2 * (r χ : ℤ) := Finset.sum_le_sum fun χ _ => by
        rw [abs_mul, abs_mul, Nat.abs_cast, pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hac i χ) (hac j χ) (abs_nonneg _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ = ((c ^ 2 * n : ℕ) : ℤ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, sum_idempotent_ranks_eq he r hr]; push_cast; ring

theorem gram_det_ne_zero (hdk : (killingMatrix2 L ℤ).det ≠ 0) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {e : ι → SquareMatrix n ℂ} (r : ι → ℕ) (hr0 : ∀ χ, r χ = 0 → e χ = 0)
    (w : κ → Vec2 n ℂ) (hw : LinearIndependent ℂ w) (a : κ → ι → ℤ)
    (ha : ∀ i, ad L ℂ (w i) = ∑ χ, (a i χ : ℂ) • e χ) :
    (Matrix.of fun i j : κ => ∑ χ, a i χ * a j χ * (r χ : ℤ)).det ≠ 0 := by
  intro h0
  set G := Matrix.of fun i j : κ => ∑ χ, a i χ * a j χ * (r χ : ℤ) with hG
  have hq : (G.map (Int.castRingHom ℚ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨v, hVNeZero, hWitness⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hq
  have hsq : ∑ χ, (r χ : ℚ) * (∑ i, v i * a i χ) ^ 2 = 0 := by
    have h1 : v ⬝ᵥ (G.map (Int.castRingHom ℚ)) *ᵥ v = 0 := by rw [hWitness, dotProduct_zero]
    rw [← h1]
    simp only [dotProduct, mulVec, Matrix.map_apply, hG, Matrix.of_apply, pow_two, Finset.mul_sum, Finset.sum_mul,
      eq_intCast, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun χ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).1 hsq
  have hAdZero : ad L ℂ (∑ i, (v i : ℂ) • w i) = 0 := by
    have h2 : ad L ℂ (∑ i, (v i : ℂ) • w i) = ∑ i, (v i : ℂ) • ad L ℂ (w i) := by
      change adLinear3 L ℂ (∑ i, (v i : ℂ) • w i) = ∑ i, (v i : ℂ) • adLinear3 L ℂ (w i)
      rw [map_sum]; simp only [map_smul]
    rw [h2]
    simp only [ha, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [← Finset.sum_smul]
    rcases mul_eq_zero.1 (hz χ (Finset.mem_univ _)) with h3 | h3
    · rw [hr0 χ (by exact_mod_cast h3), smul_zero]
    · have h4 : (∑ i, (v i : ℂ) * (a i χ : ℂ)) = ((∑ i, v i * a i χ : ℚ) : ℂ) := by push_cast; rfl
      rw [h4, pow_eq_zero_iff (by norm_num) |>.1 h3, Rat.cast_zero, zero_smul]
  have h5 := Fintype.linearIndependent_iff.1 hw (fun i => (v i : ℂ)) (eq_zero_of_ad_eq_zero4 L hdk _ hAdZero)
  exact hVNeZero (funext fun i => by exact_mod_cast h5 i)

theorem exists_killing_orthogonal_projection3 (V : RationalSubspace n) (hnd : ∀ v ∈ V, (∀ x ∈ V, v ⬝ᵥ killingMatrix2 L ℚ *ᵥ x = 0) → v = 0) (a : Vec2 n ℚ) :
    ∃ p ∈ V, ∀ x ∈ V, (a - p) ⬝ᵥ killingMatrix2 L ℚ *ᵥ x = 0 := by
  let B : V →ₗ[ℚ] Module.Dual ℚ V := LinearMap.mk₂ ℚ (fun v x : V => (v : Vec2 n ℚ) ⬝ᵥ killingMatrix2 L ℚ *ᵥ (x : Vec2 n ℚ))
    (fun _ _ _ => by simp [add_dotProduct]) (fun _ _ _ => by simp [smul_dotProduct])
    (fun _ _ _ => by simp [mulVec_add, dotProduct_add]) (fun _ _ _ => by simp [mulVec_smul, dotProduct_smul])
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hWitness
    exact (Submodule.coe_eq_zero).1 (hnd v v.2 fun x hx => by simpa [B] using LinearMap.congr_fun hWitness ⟨x, hx⟩)
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hinj
  let φ : Module.Dual ℚ V :=
    { toFun := fun x => a ⬝ᵥ killingMatrix2 L ℚ *ᵥ (x : Vec2 n ℚ)
      map_add' := fun _ _ => by simp [mulVec_add, dotProduct_add]
      map_smul' := fun _ _ => by simp [mulVec_smul, dotProduct_smul] }
  obtain ⟨p, hp⟩ := hsurj φ
  refine ⟨p, p.2, fun x hx => ?_⟩
  have h1 := LinearMap.congr_fun hp ⟨x, hx⟩
  simp only [B, φ, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [sub_dotProduct, h1, sub_self]

theorem killing_cast_rat (u x : Vec2 n ℚ) :
    permutationTags (countable_algebraicClosure_rat u) ⬝ᵥ killingMatrix2 L ℂ *ᵥ permutationTags (countable_algebraicClosure_rat x) = ((u ⬝ᵥ killingMatrix2 L ℚ *ᵥ x : ℚ) : ℂ) := by
  simp [dotProduct, mulVec, killingMatrix2, permutationTags, countable_algebraicClosure_rat]

theorem killing_cast_orthogonal (V : RationalSubspace n) (u : Vec2 n ℚ) (hu : ∀ x ∈ V, u ⬝ᵥ killingMatrix2 L ℚ *ᵥ x = 0) :
    ∀ z ∈ degreeBlock V, permutationTags (countable_algebraicClosure_rat u) ⬝ᵥ killingMatrix2 L ℂ *ᵥ z = 0 := by
  intro z hz
  unfold degreeBlock at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [killing_cast_rat, hu x hx, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add, dotProduct_add, hx, hy, add_zero]
  | smul s x _ hx => rw [mulVec_smul, dotProduct_smul, hx, smul_zero]

theorem gram_det_smul_eq_adjugate_sum {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → Vec2 n ℂ) (u : Vec2 n ℂ)
    (hu : u ∈ Submodule.span ℂ (Set.range w)) :
    (Matrix.of fun i j => w i ⬝ᵥ killingMatrix2 L ℂ *ᵥ w j).det • u =
      ∑ j, (((Matrix.of fun i j => w i ⬝ᵥ killingMatrix2 L ℂ *ᵥ w j)ᵀ).adjugate *ᵥ
        fun i => u ⬝ᵥ killingMatrix2 L ℂ *ᵥ w i) j • w j := by
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
  set G := Matrix.of fun i j => w i ⬝ᵥ killingMatrix2 L ℂ *ᵥ w j with hG
  have hg : (fun i => (∑ j, s j • w j) ⬝ᵥ killingMatrix2 L ℂ *ᵥ w i) = Gᵀ *ᵥ s := by
    funext i
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    simp only [mulVec, dotProduct, Matrix.transpose_apply, hG, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
    Matrix.one_mulVec, Finset.smul_sum]
  simp [smul_smul]

end

def projectionDenominatorBound {n : ℕ} (L : LieLattice2 n) (c : ℕ) : ℕ := n.factorial * (c ^ 2 * n + 1) ^ n * (killingMatrix2 L ℤ).det.natAbs

section
variable {n : ℕ} (L : LieLattice2 n)

theorem scaled_projection_coord_integral (hdk : (killingMatrix2 L ℤ).det ≠ 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    (w : κ → Vec2 n ℂ) (gramMatrix3 : Matrix κ κ ℤ)
    (hG : (Matrix.of fun i j => w i ⬝ᵥ killingMatrix2 L ℂ *ᵥ w j) = gramMatrix3.map (Int.castRingHom ℂ))
    (V : RationalSubspace n) (hSpanEq12 : Submodule.span ℂ (Set.range w) = degreeBlock V) (hwV : ∀ i, w i ∈ degreeBlock V)
    (c : ℕ) (hAdBound : ∀ i, residualTerm2 c (ad L ℂ (w i))) (b : ℕ) (O : ValuationSubring ℂ) (e : Fin n → SquareMatrix n ℂ)
    (he : CompleteOrthogonalIdempotents e) (hIntegral61 : ∀ χ, IsIntegralMatrix2 O ((b : ℂ) • e χ))
    (hMinRank : ∀ s ∈ degreeBlock V, ad L ℂ s ∈ Submodule.span ℂ (Set.range e))
    (a0 : Vec2 n ℤ) (p : Vec2 n ℚ) (hpV : p ∈ V) (hp : ∀ x ∈ V, (matrixCentralizer a0 - p) ⬝ᵥ killingMatrix2 L ℚ *ᵥ x = 0) (k : Fin n) :
    ((((gramMatrix3.det * (killingMatrix2 L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) * p k : ℚ) : ℂ) ∈ O := by
  choose a ha _ using fun i => exists_int_coeffs_of_bounded_eigen he c _ (hMinRank _ (hwV i)) (hAdBound i)
  have hAdMemO : ∀ i r s, (b : ℂ) * ad L ℂ (w i) r s ∈ O := by
    intro i r s
    rw [ha i]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_mem fun χ _ => ?_
    have h1 := hIntegral61 χ r s
    simp only [Matrix.smul_apply, smul_eq_mul] at h1
    rw [mul_left_comm]
    exact mul_mem (intCast_mem _ _) h1
  have hScaledMem : ∀ i m, (b : ℂ) * (killingMatrix2 L ℂ *ᵥ w i) m ∈ O := by
    intro i m
    rw [killingMatrix_mulVec_apply]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine sum_mem fun r _ => sum_mem fun s _ => ?_
    rw [mul_left_comm]
    exact mul_mem (by simp only [Matrix.map_apply]; exact intCast_mem _ _) (hAdMemO i s r)
  have hDetScaledMem : ∀ i m, ((b : ℂ) * (killingMatrix2 L ℤ).det) * w i m ∈ O := by
    intro i m
    have h1 := congr_fun (det_smul_eq_adjugate_killing L (w i)) m
    set kw := killingMatrix2 L ℂ *ᵥ w i with hWeightAux2
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply, eq_intCast] at h1
    rw [mul_assoc, h1, Finset.mul_sum]
    refine sum_mem fun t _ => ?_
    rw [mul_left_comm]
    exact mul_mem (intCast_mem _ _) (hScaledMem i t)
  have hu : permutationTags (countable_algebraicClosure_rat p) ∈ Submodule.span ℂ (Set.range w) := by
    rw [hSpanEq12]; exact Submodule.subset_span ⟨p, hpV, rfl⟩
  have h1 := gram_det_smul_eq_adjugate_sum L w (permutationTags (countable_algebraicClosure_rat p)) hu
  have hDetMap : (gramMatrix3.map (Int.castRingHom ℂ)).det = (gramMatrix3.det : ℂ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hadj : ((gramMatrix3.map (Int.castRingHom ℂ))ᵀ).adjugate = (gramMatrix3ᵀ.adjugate).map (Int.castRingHom ℂ) := by
    rw [← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
  rw [hG, hDetMap, hadj] at h1
  set g := fun i => permutationTags (countable_algebraicClosure_rat p) ⬝ᵥ killingMatrix2 L ℂ *ᵥ w i with hgDef
  have hScaledG : ∀ i, (b : ℂ) * g i ∈ O := by
    intro i
    have h1 := killing_cast_orthogonal L V (matrixCentralizer a0 - p) hp (w i) (hwV i)
    have h2 : permutationTags (countable_algebraicClosure_rat (matrixCentralizer a0 - p)) = permutationTags (countable_algebraicClosure_rat (matrixCentralizer a0)) - permutationTags (countable_algebraicClosure_rat p) := by funext m; simp [permutationTags, countable_algebraicClosure_rat]
    rw [h2, sub_dotProduct, sub_eq_zero] at h1
    simp only [hgDef]
    rw [← h1]
    simp only [dotProduct, Finset.mul_sum]
    refine sum_mem fun m _ => ?_
    have h3 : permutationTags (countable_algebraicClosure_rat (matrixCentralizer a0)) m = (a0 m : ℂ) := by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer]
    rw [h3, mul_left_comm]
    exact mul_mem (intCast_mem _ _) (hScaledMem i m)
  have h2 := congr_fun h1 k
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mulVec, dotProduct, Matrix.map_apply, eq_intCast] at h2
  have hp' : permutationTags (countable_algebraicClosure_rat p) k = (p k : ℂ) := by simp [permutationTags, countable_algebraicClosure_rat]
  rw [hp'] at h2
  have h3 : ((((gramMatrix3.det * (killingMatrix2 L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) * p k : ℚ) : ℂ) =
      ∑ j, ∑ i, ((gramMatrix3ᵀ.adjugate j i : ℤ) : ℂ) * ((b : ℂ) * g i) * (((b : ℂ) * (killingMatrix2 L ℤ).det) * w j k) := by
    calc _ = ((killingMatrix2 L ℤ).det : ℂ) * (b : ℂ) ^ 2 * ((gramMatrix3.det : ℂ) * (p k : ℂ)) := by
          clear * -
          generalize gramMatrix3.det = x
          generalize (killingMatrix2 L ℤ).det = y
          push_cast
          ring
      _ = _ := by
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [h3]
  exact sum_mem fun j _ => sum_mem fun i _ => mul_mem (mul_mem (intCast_mem _ _) (hScaledG i)) (hDetScaledMem j k)

theorem cast_mul_natAbs_sq (x : ℤ) (b b' : ℕ) :
    (((x * x).natAbs * b ^ 2 * b' ^ 2 : ℕ) : ℚ) = ((x * (b : ℤ) ^ 2 : ℤ) : ℚ) * ((x * (b' : ℤ) ^ 2 : ℤ) : ℚ) := by
  have h := Int.natAbs_of_nonneg (mul_self_nonneg x)
  have h2 : (((x * x).natAbs : ℕ) : ℚ) = (x : ℚ) * x := by
    rw [← Int.cast_natCast, h]; push_cast; ring
  push_cast; rw [h2]; ring

theorem exists_bounded_projection_scale (hdk : (killingMatrix2 L ℤ).det ≠ 0) (V : RationalSubspace n) (c : ℕ)
    (hV : degreeBlock V ≤ Submodule.span ℂ {z | z ∈ degreeBlock V ∧ residualTerm2 c (ad L ℂ z)}) (b₁ b₂ : ℕ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hl : ∀ (l : ℕ) [Fact l.Prime], ∃ b, (b = b₁ ∨ b = b₂) ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin n → SquareMatrix n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, IsIntegralMatrix2 O ((b : ℂ) • e χ)) ∧ ∀ s ∈ degreeBlock V, ad L ℂ s ∈ Submodule.span ℂ (Set.range e)) :
    ∃ N : ℕ, 0 < N ∧ N ≤ projectionDenominatorBound L c ^ 2 * b₁ ^ 2 * b₂ ^ 2 ∧ ∀ a, ∃ b, matrixCentralizer b ∈ V ∧
      ∀ x ∈ V, ((N : ℚ) • matrixCentralizer a - matrixCentralizer b) ⬝ᵥ killingMatrix2 L ℚ *ᵥ x = 0 := by
  classical
  obtain ⟨B, hBt, hBSpan, hBLinIndep⟩ := exists_linearIndependent ℂ {z | z ∈ degreeBlock V ∧ residualTerm2 c (ad L ℂ z)}
  have hSpanEq : Submodule.span ℂ B = degreeBlock V := by
    rw [hBSpan]; exact le_antisymm (Submodule.span_le.2 fun z hz => hz.1) hV
  haveI : Fintype B := hBLinIndep.setFinite.fintype
  let w : B → Vec2 n ℂ := Subtype.val
  have hSpanEq12 : Submodule.span ℂ (Set.range w) = degreeBlock V := by rw [Subtype.range_coe]; exact hSpanEq
  have hwV : ∀ i, w i ∈ degreeBlock V := fun i => (hBt i.2).1
  have hAdBound : ∀ i, residualTerm2 c (ad L ℂ (w i)) := fun i => (hBt i.2).2
  have hcard : Fintype.card B ≤ n := by simpa using hBLinIndep.fintype_card_le_finrank
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, -, -, e0, he0, -, hE0Spec⟩ := hl 2
  choose a0 ha0 hSwapZero using fun i => exists_int_coeffs_of_bounded_eigen he0 c _ (hE0Spec _ (hwV i)) (hAdBound i)
  choose r hr hr0 using fun χ => trace_idempotent_eq_nat (he0.idem χ)
  set gramMatrix3 : Matrix B B ℤ := Matrix.of fun i j => ∑ χ, a0 i χ * a0 j χ * (r χ : ℤ) with hGZero2
  have hG : (Matrix.of fun i j => w i ⬝ᵥ killingMatrix2 L ℂ *ᵥ w j) = gramMatrix3.map (Int.castRingHom ℂ) := by
    ext i j; simp only [Matrix.of_apply, Matrix.map_apply, hGZero2, eq_intCast]; exact killing_eq_weighted_coeff_sum L he0 r hr w a0 ha0 i j
  have hDetNeZero : gramMatrix3.det ≠ 0 := gram_det_ne_zero L hdk r hr0 w hBLinIndep a0 ha0
  have hDetBound : gramMatrix3.det.natAbs ≤ n.factorial * (c ^ 2 * n + 1) ^ n := by
    have h1 := Matrix.det_le (abv := AbsoluteValue.abs) (A := gramMatrix3) (x := ((c ^ 2 * n : ℕ) : ℤ))
      fun i j => abs_weighted_coeff_sum_le he0 r hr c a0 hSwapZero i j
    have h2 : (Fintype.card B).factorial * (c ^ 2 * n) ^ Fintype.card B ≤ n.factorial * (c ^ 2 * n + 1) ^ n :=
      Nat.mul_le_mul (Nat.factorial_le hcard)
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard))
    have h3 : (gramMatrix3.det.natAbs : ℤ) ≤ ((Fintype.card B).factorial * (c ^ 2 * n) ^ Fintype.card B : ℕ) := by
      rw [Int.natCast_natAbs]; simpa [nsmul_eq_mul] using h1
    exact Int.ofNat_le.1 (h3.trans (Int.ofNat_le.2 h2))
  have hDetEq : (Matrix.of fun i j => w i ⬝ᵥ killingMatrix2 L ℂ *ᵥ w j).det = (gramMatrix3.det : ℂ) := by
    rw [hG, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hnd : ∀ v ∈ V, (∀ x ∈ V, v ⬝ᵥ killingMatrix2 L ℚ *ᵥ x = 0) → v = 0 := by
    intro v hWitness hvx
    have hu : permutationTags (countable_algebraicClosure_rat v) ∈ Submodule.span ℂ (Set.range w) := by
      rw [hSpanEq12]; exact Submodule.subset_span ⟨v, hWitness, rfl⟩
    have h1 := gram_det_smul_eq_adjugate_sum L w (permutationTags (countable_algebraicClosure_rat v)) hu
    have hz : (fun i => permutationTags (countable_algebraicClosure_rat v) ⬝ᵥ killingMatrix2 L ℂ *ᵥ w i) = 0 := funext fun i => killing_cast_orthogonal L V v hvx _ (hwV i)
    rw [hz, mulVec_zero, hDetEq] at h1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_eq_zero, Int.cast_eq_zero, hDetNeZero, false_or] at h1
    funext m
    have := congr_fun h1 m
    simpa [permutationTags, countable_algebraicClosure_rat] using this
  have hx0 : gramMatrix3.det * (killingMatrix2 L ℤ).det ≠ 0 := mul_ne_zero hDetNeZero hdk
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (gramMatrix3.det * (killingMatrix2 L ℤ).det * (gramMatrix3.det * (killingMatrix2 L ℤ).det)).natAbs * b₁ ^ 2 * b₂ ^ 2 :=
    ⟨_, rfl⟩
  refine ⟨N, ?_, ?_, fun a => ?_⟩
  · have : 0 < (gramMatrix3.det * (killingMatrix2 L ℤ).det * (gramMatrix3.det * (killingMatrix2 L ℤ).det)).natAbs := Int.natAbs_pos.2 (mul_ne_zero hx0 hx0)
    rw [hN]; positivity
  · rw [hN]; unfold projectionDenominatorBound
    rw [Int.natAbs_mul, Int.natAbs_mul]
    calc _ = (gramMatrix3.det.natAbs * (killingMatrix2 L ℤ).det.natAbs) ^ 2 * b₁ ^ 2 * b₂ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨p, hpV, hp⟩ := exists_killing_orthogonal_projection3 L V hnd (matrixCentralizer a)
    have hIntegral : ∀ k, ∃ z : ℤ, (N : ℚ) * p k = z := by
      intro k
      apply exists_int_of_padicNorm_le_one
      intro l _
      obtain ⟨b, hb, O, hO, e, he, hIntegral61, hMinRank⟩ := hl l
      have h1 := hO _ (scaled_projection_coord_integral L hdk w gramMatrix3 hG V hSpanEq12 hwV c hAdBound b O e he hIntegral61 hMinRank a p hpV hp k)
      have h2 : ∃ b' : ℕ, (N : ℚ) = ((gramMatrix3.det * (killingMatrix2 L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) *
          ((gramMatrix3.det * (killingMatrix2 L ℤ).det * (b' : ℤ) ^ 2 : ℤ) : ℚ) := by
        rw [hN]
        rcases hb with rfl | rfl
        · exact ⟨b₂, cast_mul_natAbs_sq _ _ _⟩
        · exact ⟨b₁, by rw [cast_mul_natAbs_sq, mul_comm]⟩
      obtain ⟨b', hb'⟩ := h2
      rw [hb', mul_right_comm, padicNorm.mul]
      calc _ ≤ (1 : ℚ) * 1 := mul_le_mul h1 (padicNorm.of_int _) (padicNorm.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    choose z hz using hIntegral
    have hcz : matrixCentralizer z = (N : ℚ) • p := funext fun k => by simp [matrixCentralizer, ← hz k]
    refine ⟨z, ?_, fun x hx => ?_⟩
    · rw [hcz]; exact V.smul_mem _ hpV
    · rw [hcz, ← smul_sub, smul_dotProduct, hp x hx, smul_zero]

end

theorem valuation_center_count_bound (S : Scheme2) : ValuationCenterFromZeroFree S := by
  intro hInput exists_base_constant hTorsionBound D U₀ hRep
  obtain ⟨c0, hc0⟩ := exists_base_constant D
  obtain ⟨torsionConst, hct⟩ := hTorsionBound D U₀ hRep
  have hdk := killing_det_ne_zero5 D.L D.y₀ D.mem
  refine ⟨2 * projectionDenominatorBound D.L c0 + 4 * torsionConst, fun y hy k η hEtaProp hEtaBound => ?_⟩
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η hEtaProp hEtaBound 1
  obtain ⟨p', b', s', hp', hpp', hb', hBSpec, -, hP'⟩ := hct y hy k η hEtaProp hEtaBound p
  have hV := (hc0 y hEtaProp.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ wronskianProductTerm, (wronskianProductTerm = b ∨ wronskianProductTerm = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → SquareMatrix D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, IsIntegralMatrix2 O ((wronskianProductTerm : ℂ) • e χ)) ∧ ∀ s ∈ degreeBlock (traceOrthogonalCenter y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (hInput l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases hLEqP : l = p
    · obtain ⟨e, ⟨he, hIntegral61, 𝔱, -, -, hMinRank⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans hLEqP))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, hIntegral61, fun s hs => hMinRank s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, hIntegral61, 𝔱, -, -, hMinRank⟩, -⟩ := hP l P hLEqP
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, hIntegral61, fun s hs => hMinRank s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, hNPos, hNBound2, hNSpec⟩ := exists_bounded_projection_scale D.L hdk (traceOrthogonalCenter y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨hNPos, hNSpec⟩, ?_⟩
  have hη : 0 ≤ η := hEtaBound.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have hPrimeBound : ∀ (q wronskianProductTerm : ℕ), q.Prime → (q : ℝ) * wronskianProductTerm ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ torsionConst →
      (wronskianProductTerm : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ torsionConst := by
    intro q wronskianProductTerm hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) wronskianProductTerm]
  have hK : (projectionDenominatorBound D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ projectionDenominatorBound D.L c0 := by
    calc (projectionDenominatorBound D.L c0 : ℝ) ≤ 2 ^ projectionDenominatorBound D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (projectionDenominatorBound D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast hNBound2
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ projectionDenominatorBound D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ torsionConst) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ torsionConst) ^ 2 := by
        gcongr
        · exact hPrimeBound p b hp (by exact_mod_cast hpb)
        · exact hPrimeBound p' b' hp' (by exact_mod_cast hBSpec)
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * projectionDenominatorBound D.L c0 + 4 * torsionConst) := by ring

end PureShimura2.BinaryPolynomial2
