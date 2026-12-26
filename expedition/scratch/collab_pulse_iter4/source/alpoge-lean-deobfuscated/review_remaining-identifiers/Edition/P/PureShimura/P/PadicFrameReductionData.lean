/- Reading edition
Develops entrywise supported matrices, ℤ[1/ℓ] rationals, structure-constant data preserved
by automorphisms, and frames with bounded entries, yielding rational ℓ-integral
automorphisms near powers of quadratic-form-preserving ℓ-adic automorphisms.
-/

import P.PureShimura.P.PadicExponentialNearIdentity
import P.PureShimura.S.StructureMatrixOrbitFiniteness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E.TorsionApproximation
open Matrix Filter Topology IsUltrametricDist PureShimura2.L
open PureShimura2.R (mulSpec isHom_iff_structureMatrix)
open Siegel2 (intMatrixToReal2 LaurentPoly)
open scoped Kronecker
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ}

section
variable {R R' : Type} [CommRing R] [CommRing R'] {S : Subring R} {ι κ μ : Type}
variable (S) in
def Support2 (A : Matrix ι κ R) : Prop := ∀ i j, A i j ∈ S
theorem Support2.mul [Fintype κ] {A : Matrix ι κ R} {B : Matrix κ μ R} (h : Support2 S A) (h' : Support2 S B) : Support2 S (A * B) := fun i j =>
  S.sum_mem fun k _ => S.mul_mem (h i k) (h' k j)
theorem Support2.translateWitt {A : Matrix ι κ R} (h : Support2 S A) : Support2 S Aᵀ := fun i j => h j i
theorem Support2.smul {A : Matrix ι κ R} (h : Support2 S A) {c : R} (m : c ∈ S) : Support2 S (c • A) := fun i j => S.mul_mem m (h i j)
theorem Support2.int (A : Matrix ι κ ℤ) : Support2 S (A.map (Int.cast : ℤ → R)) := fun _ _ => intCast_mem S _
variable (R) in
abbrev domainActionMatrix : SquareMatrix n ℤ →+* SquareMatrix n R := (Int.castRingHom R).mapMatrix
theorem map_zsmul2 (d : ℤ) (A : SquareMatrix n ℤ) : domainActionMatrix R (d • A) = (d : R) • domainActionMatrix R A :=
  (map_zsmul _ d A).trans (Int.cast_smul_eq_zsmul R d _).symm
variable (L) in
def chartData2 (T : Vec2 n ℤ) (e e' : SquareMatrix n R) : (Fin n × Fin n × Fin n) ⊕ Fin n → R :=
  Sum.elim (fun p => (e' * mulSpec L R * (e ⊗ₖ e)) p.1 p.2) (e' *ᵥ fun i => (T i : R))
variable {T : Vec2 n ℤ} {e e' g g' : SquareMatrix n R}
theorem structureData_mem_of_supported (h : Support2 S e) (h' : Support2 S e') (p) : chartData2 L T e e' p ∈ S := by
  rcases p with p | p
  · exact ((h'.mul (B := mulSpec L R) fun _ _ => intCast_mem S _).mul (B := e ⊗ₖ e) fun _ _ => S.mul_mem (h _ _) (h _ _)) _ _
  · show ∑ k, e' p k * (T k : R) ∈ S
    exact S.sum_mem fun k _ => S.mul_mem (h' p k) (intCast_mem S _)
theorem map_structureData (f : R →+* R') (p) : f (chartData2 L T e e' p) = chartData2 L T (f.mapMatrix e) (f.mapMatrix e') p := by
  rcases p with p | p <;> simp [chartData2, mul_apply, mulSpec, mulVec, dotProduct]
theorem structureData_invariant_of_aut (a : harm L g) (i : g' * g = 1) (t : (g *ᵥ fun i => (T i : R)) = fun i => (T i : R)) :
    chartData2 L T (g * e) (e' * g') = chartData2 L T e e' := by
  have t' : (g' *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
    conv_lhs => rw [← t, mulVec_mulVec, i, one_mulVec]
  rw [chartData2, chartData2, mul_kronecker_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (e' * g'), ← isHom_iff_structureMatrix.1 a, ← Matrix.mul_assoc,
    Matrix.mul_assoc e' g', i, Matrix.mul_one, ← mulVec_mulVec, t']
theorem isAut_of_structureData_eq (i : e * e' = 1) (i' : g * g' = 1) (h : chartData2 L T e e' = chartData2 L T g g') :
    harm L (g * e') ∧ ((g * e') *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
  have h1 : e' * mulSpec L R * (e ⊗ₖ e) = g' * mulSpec L R * (g ⊗ₖ g) := Matrix.ext fun p q => congrFun h (.inl (p, q))
  have h2 : (e' *ᵥ fun i => (T i : R)) = g' *ᵥ fun i => (T i : R) := funext fun p => congrFun h (.inr p)
  refine ⟨isHom_iff_structureMatrix.2 ?_, by rw [← mulVec_mulVec, h2, mulVec_mulVec, i', one_mulVec]⟩
  have h3 := congrArg (fun X => g * (X * (e' ⊗ₖ e'))) h1
  simp only [Matrix.mul_assoc, ← mul_kronecker_mul, i, one_kronecker_one, Matrix.mul_one] at h3
  rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, i', Matrix.one_mul]
theorem isAut_map_ringHom (f : R →+* R') (h : harm L g) : harm L (f.mapMatrix g) := isHom_iff_structureMatrix.2 (by
  ext k p; simpa [mul_apply, mulSpec] using congrArg f (congrFun (congrFun (isHom_iff_structureMatrix.1 h) k) p))
theorem isAut_pow (h : harm L g) (k : ℕ) : harm L (g ^ k) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem pow_mulVec_eq_of_fixed {x : Vec2 n R} (h : g *ᵥ x = x) (k : ℕ) : g ^ k *ᵥ x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
theorem inv_pow' {Q : SquareMatrix n R} (h : gᵀ * Q * g = Q) (k : ℕ) : (g ^ k)ᵀ * Q * g ^ k = Q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, transpose_mul, ← mul_assoc, mul_assoc gᵀ, mul_assoc gᵀ, ih, h]
end

theorem exists_matrix_gcd_factorization (X : SquareMatrix n ℤ) {d : ℤ} (h : d ≠ 0) : ∃ E P P' R S : SquareMatrix n ℤ, E = X * P + d • P' ∧ X = E * R ∧ d • 1 = E * S := by
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ (Vec2 n ℤ), ∀ x, x ∈ N ↔ ∃ a b, x = X *ᵥ a + d • b :=
    ⟨LinearMap.range (X.mulVecLin.coprod (d • LinearMap.id)), fun x =>
      ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e.symm.trans (by simp)⟩, fun ⟨a, b, e⟩ => ⟨(a, b), by simp [e]⟩⟩⟩
  have r : Module.finrank ℤ N = n := by
    refine le_antisymm (N.finrank_le.trans_eq (by simp)) (le_of_eq_of_le (by simp) (LinearMap.finrank_le_finrank_of_injective
      (f := (d • (LinearMap.id : Vec2 n ℤ →ₗ[ℤ] Vec2 n ℤ)).codRestrict N fun x => (hN _).2 ⟨0, x, by simp⟩) fun x y e => ?_))
    exact smul_right_injective _ h (congrArg Subtype.val e)
  let b := Module.finBasisOfFinrankEq ℤ N r
  have k : ∀ Y : SquareMatrix n ℤ, (∀ j, (fun i => Y i j) ∈ N) → ∃ R, Y = (of fun i j => (b j).1 i) * R := fun Y m =>
    ⟨of fun i j => b.repr ⟨_, m j⟩ i, Matrix.ext fun i j => by
      have := congrArg (LinearMap.proj i ∘ₗ N.subtype) (b.sum_repr ⟨_, m j⟩)
      rw [map_sum] at this
      exact this.symm.trans (Finset.sum_congr rfl fun k _ => mul_comm (b.repr ⟨_, m j⟩ k) ((b k).1 i))⟩
  obtain ⟨R, hR⟩ := k X fun j => (hN _).2 ⟨Pi.single j 1, 0, by ext i; simp⟩
  obtain ⟨S, hS⟩ := k (d • 1) fun j => (hN _).2 ⟨0, Pi.single j 1, by ext i; simp [one_apply, Pi.single_apply]⟩
  choose p p' hp using fun j => (hN _).1 (b j).2
  exact ⟨_, of fun i j => p j i, of fun i j => p' j i, R, S, Matrix.ext fun i j => congrFun (hp j) i, hR, hS⟩

variable (l) in
def integersAwayFrom : Subring ℚ where
  carrier := {x | ∃ (j : ℕ) (z : ℤ), (l : ℚ) ^ j * x = z}
  mul_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', z * z', by push_cast; rw [← e, ← e']; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', l ^ j' * z + l ^ j * z', by push_cast; rw [← e, ← e']; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨j, z, e⟩
    exact ⟨j, -z, by push_cast; rw [← e]; ring⟩

def ExpansionTermIndex : Subring (ℕ → ℚ) where
  carrier := {f | ∃ C : ℝ, ∀ k, |(f k : ℝ)| ≤ C}
  mul_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C * C', fun k => by
      rw [Pi.mul_apply, Rat.cast_mul, abs_mul]; exact mul_le_mul (e k) (e' k) (abs_nonneg _) ((abs_nonneg _).trans (e k))⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C + C', fun k => by rw [Pi.add_apply, Rat.cast_add]; exact (abs_add_le _ _).trans (add_le_add (e k) (e' k))⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨C, e⟩
    exact ⟨C, by simpa using e⟩

abbrev ratMatrixCastHom (K : Type) [Field K] [CharZero K] : SquareMatrix n ℚ →+* SquareMatrix n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem ratCast_intCast_matrix (A : SquareMatrix n ℤ) : ratMatrixCastHom K (domainActionMatrix ℚ A) = domainActionMatrix K A := by ext i j; simp
theorem cast_matrix_smul (c : ℚ) (A : SquareMatrix n ℚ) : ratMatrixCastHom K (c • A) = (c : K) • ratMatrixCastHom K A := by ext i j; simp
theorem ratCast_transpose2 (A : SquareMatrix n ℚ) : ratMatrixCastHom K Aᵀ = (ratMatrixCastHom K A)ᵀ := rfl
end

theorem pow_bound_le_counting_bound {G H : SquareMatrix n ℝ} {c d : ℝ} {χ : Fin n → ℝ} (hc : 0 < c) (w : LaurentPoly c G χ) (d0 : d ≠ 0) (e : G * H = d • 1)
    (h1 : ∀ i, G i i ≠ 0 → 1 ≤ |G i i|) (h2 : ∀ i, H i i ≠ 0 → 1 ≤ |H i i|) (i : Fin n) :
    c ≤ χ i ∧ c * (c * G i i) ≤ |d| := by
  obtain ⟨-, hWidthBound, hGeodesic, hWeights⟩ := w
  have k : ∀ (m : Fin n → ℝ) j, c * (χ j * m j ^ 2) ≤ m ⬝ᵥ G *ᵥ m := fun m j => le_trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => χ j * m j ^ 2) (fun j _ => mul_nonneg (hWidthBound j).le (sq_nonneg _)) (Finset.mem_univ j))
    hc.le) (hWeights m)
  have a1 : c * χ i ≤ G i i := by simpa using k (Pi.single i 1) i
  have a2 := h1 i ((mul_pos hc (hWidthBound i)).trans_le a1).ne'
  have a3 := hGeodesic i i
  have hMulVecCol : (G *ᵥ fun j => H j i) = fun j => (d • (1 : SquareMatrix n ℝ)) j i := funext fun j => congrFun (congrFun e j) i
  have hEntryBound : ∀ j, c * (χ j * H j i ^ 2) ≤ H i i * d := fun j => by
    have := k (fun j => H j i) j
    rw [hMulVecCol] at this
    simpa [dotProduct, one_apply] using this
  have hDiagNeZero : H i i ≠ 0 := fun z => d0 (by
    have : (fun j => H j i) = 0 := funext fun j => by
      have := hEntryBound j
      rw [z, zero_mul, ← mul_assoc] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (nonpos_of_mul_nonpos_right this (mul_pos hc (hWidthBound j))) (sq_nonneg _))
    rw [this, mulVec_zero] at hMulVecCol
    simpa using (congrFun hMulVecCol i).symm)
  have hDiagBound := h2 i hDiagNeZero
  have hSqBound : c * χ i * |H i i| ^ 2 ≤ |d| * |H i i| ^ 2 := by
    have := (hEntryBound i).trans (le_abs_self _)
    rw [abs_mul, ← sq_abs] at this
    nlinarith [mul_le_mul_of_nonneg_left hDiagBound (mul_nonneg (abs_nonneg d) (abs_nonneg (H i i)))]
  have hAbsBound := le_of_mul_le_mul_right hSqBound (by positivity)
  refine ⟨by nlinarith, le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ a3) hc.le) hAbsBound⟩
  exact mul_le_mul_of_nonneg_left (le_abs_self _) hc.le

variable [Fact l.Prime]

theorem exists_int_of_norm_le_one {x : ℚ} (h : x ∈ integersAwayFrom l) (d : ‖(x : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, x = z := by
  obtain ⟨j, z, e⟩ := h
  have e1 : (z : ℚ_[l]) = (l : ℚ_[l]) ^ j * x := by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[l]) e.symm
  obtain ⟨w, rfl⟩ := coordWeight (l := l) (z := z) (j := j) (by
    rw [e1, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) d)
  refine ⟨w, mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) ?_⟩
  rw [e]; push_cast; rfl

theorem norm_le_one_iff_supported_padicInt {A : SquareMatrix n ℚ_[l]} : ‖A‖ ≤ 1 ↔ Support2 (PadicInt.subring l) A := matrix_norm_le_iff zero_le_one
theorem nz (A : SquareMatrix n ℤ) : ‖domainActionMatrix ℚ_[l] A‖ ≤ 1 := norm_le_one_iff_supported_padicInt.2 (Support2.int A)
theorem one_le_abs_of_ne_zero {A : SquareMatrix n ℚ} (h : Support2 (integersAwayFrom l) A) (d : ‖ratMatrixCastHom ℚ_[l] A‖ ≤ 1) (i : Fin n) (z : ratMatrixCastHom ℝ A i i ≠ 0) : 1 ≤ |ratMatrixCastHom ℝ A i i| := by
  obtain ⟨w, e⟩ := exists_int_of_norm_le_one (h i i) (norm_le_one_iff_supported_padicInt.1 d i i)
  have : ratMatrixCastHom ℝ A i i = w := by simp [e]
  rw [this] at z ⊢
  exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 z)

structure Frame2 (g g' : SquareMatrix n ℚ_[l]) (e e' : SquareMatrix n ℚ) : Prop where
  inv : e * e' = 1
  s : Support2 (integersAwayFrom l) e
  s' : Support2 (integersAwayFrom l) e'
  b : ‖g' * ratMatrixCastHom ℚ_[l] e‖ ≤ 1
  b' : ‖ratMatrixCastHom ℚ_[l] e' * g‖ ≤ 1

theorem localShiftPoint {g g' : SquareMatrix n ℚ_[l]} (i : g' * g = 1) : ∃ e e', Frame2 g g' e e' := by
  obtain ⟨m, h1, h2⟩ := ((eventually_norm_pow_mul_lt (l := l) ‖g‖ one_pos).and (eventually_norm_pow_mul_lt (l := l) ‖g'‖ one_pos)).exists
  rw [← norm_pow, ← norm_smul] at h1 h2
  obtain ⟨t, ht⟩ : ∃ t : ℚ_[l], t = (l : ℚ_[l]) ^ m := ⟨_, rfl⟩
  have t0 : t ≠ 0 := ht ▸ pow_ne_zero m relativeMass
  have q0 : (l : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hNormPos : 0 < ‖t * t‖ := norm_pos_iff.2 (mul_ne_zero t0 t0)
  rw [← ht] at h1 h2
  have ap : ∀ i j, ∃ z : ℤ, ‖(z : ℚ_[l]) - (t • g) i j‖ ≤ ‖t * t‖ := fun i j => by
    obtain ⟨z, hz⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, norm_le_one_iff_supported_padicInt.1 h1.le i j⟩ : ℤ_[l]) hNormPos
    refine ⟨z, ?_⟩
    have hz' : dist ((t • g) i j) ((z : ℤ_[l]) : ℚ_[l]) < ‖t * t‖ := hz
    rw [dist_comm, dist_eq_norm, PadicInt.coe_intCast] at hz'
    exact hz'.le
  choose X hX using ap
  obtain ⟨E, P, P', R, S, e1, e2, hFactor⟩ := exists_matrix_gcd_factorization (of X) (d := l ^ m * l ^ m) (by exact_mod_cast mul_ne_zero q0 q0)
  obtain ⟨Y, hYNorm, y2⟩ : ∃ Y : SquareMatrix n ℚ_[l], ‖Y‖ ≤ 1 ∧ domainActionMatrix ℚ_[l] (of X) = t • g + (t * t) • Y :=
    ⟨(t * t)⁻¹ • (domainActionMatrix ℚ_[l] (of X) - t • g), by
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ hNormPos, mul_one]
      exact (matrix_norm_le_iff hNormPos.le).2 hX, by rw [smul_inv_smul₀ (mul_ne_zero t0 t0), add_sub_cancel]⟩
  have hMulInv12 : (((l : ℚ) ^ m)⁻¹ • domainActionMatrix ℚ E) * (((l : ℚ) ^ m)⁻¹ • domainActionMatrix ℚ S) = 1 := by
    rw [smul_mul_smul_comm, ← map_mul, ← hFactor, map_zsmul2, map_one, smul_smul]
    push_cast
    rw [← mul_inv, inv_mul_cancel₀ (mul_ne_zero q0 q0), one_smul]
  have c : ∀ A : SquareMatrix n ℤ, ratMatrixCastHom ℚ_[l] (((l : ℚ) ^ m)⁻¹ • domainActionMatrix ℚ A) = t⁻¹ • domainActionMatrix ℚ_[l] A := fun A => by
    rw [cast_matrix_smul, ratCast_intCast_matrix, ht]; push_cast; rfl
  have mm : ((l : ℚ) ^ m)⁻¹ ∈ integersAwayFrom l := ⟨m, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩
  have hCongr := congrArg (ratMatrixCastHom ℚ_[l]) (mul_eq_one_comm.1 hMulInv12)
  rw [map_mul, c, c, map_one] at hCongr
  have f1 := congrArg (domainActionMatrix ℚ_[l]) e1
  have f2 := congrArg (domainActionMatrix ℚ_[l]) e2
  rw [map_add, map_mul, map_zsmul2, y2] at f1
  rw [map_mul, y2] at f2
  push_cast at f1
  rw [← ht] at f1
  refine ⟨_, _, hMulInv12, (Support2.int E).smul mm, (Support2.int S).smul mm, ?_, ?_⟩
  · have : g' * (t⁻¹ • domainActionMatrix ℚ_[l] E) = domainActionMatrix ℚ_[l] P + (t • g') * (Y * domainActionMatrix ℚ_[l] P + domainActionMatrix ℚ_[l] P') := by
      rw [f1]
      simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, i, one_mul,
        inv_mul_cancel₀ t0, one_smul, add_assoc]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((norm_mul_le_of_norm_le_one h2.le _).trans ((norm_add_le_max _ _).trans
      (max_le ((norm_mul_le_of_norm_le_one hYNorm _).trans (nz _)) (nz _)))))
  · have : (t⁻¹ • domainActionMatrix ℚ_[l] S) * g = domainActionMatrix ℚ_[l] R + -(domainActionMatrix ℚ_[l] S * Y) := by
      have hMulEq := congrArg (fun A => (t⁻¹ • domainActionMatrix ℚ_[l] S) * (t⁻¹ • A)) f2
      simp only [← smul_mul_assoc t⁻¹ (domainActionMatrix ℚ_[l] E), ← mul_assoc, hCongr, one_mul] at hMulEq
      rw [← hMulEq]
      simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, one_mul, inv_mul_cancel₀ t0,
        mul_inv_cancel₀ t0, one_smul, add_neg_cancel_right]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((norm_neg _).trans_le ((norm_mul_le_of_norm_le_one (nz _) _).trans hYNorm)))

def extendLie (n : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), LaurentPoly c ((intMatrixToReal2 P.1)ᵀ * Q * intMatrixToReal2 P.1) χ

theorem reduce2 (mk : extendLie n) {Q : SquareMatrix n ℤ} (hQ : (domainActionMatrix ℝ Q).PosDef) : ∃ C : ℝ, ∀ g g' : SquareMatrix n ℚ_[l], g' * g = 1 →
    gᵀ * domainActionMatrix ℚ_[l] Q * g = domainActionMatrix ℚ_[l] Q → ∃ e e', Frame2 g g' e e' ∧ ∀ i j, |(e i j : ℝ)| ≤ C ∧ |(e' i j : ℝ)| ≤ C := by
  obtain ⟨c, hc, H⟩ := mk
  obtain ⟨c₀, h0, H0⟩ := Siegel2.GaloisActionOnDomainPoints.posDef_quadratic_lower_bound hQ
  have d0 : Q.det ≠ 0 := fun z => hQ.det_pos.ne' (by rw [← RingHom.map_det, z, map_zero])
  have hMulAdjugate : ∀ (K : Type) [Field K], domainActionMatrix K Q * domainActionMatrix K Q.adjugate = (Q.det : K) • 1 := fun K _ => by
    rw [← map_mul, mul_adjugate, map_zsmul2, map_one]
  refine ⟨|(Q.det : ℝ)| / (c * c * c₀) + (∑ j, |domainActionMatrix ℝ Q j j|) / (c * c) + 1, fun g g' i q => ?_⟩
  obtain ⟨e, e', F, χ, w⟩ : ∃ e e', Frame2 g g' e e' ∧ ∃ χ, LaurentPoly c ((ratMatrixCastHom ℝ e)ᵀ * domainActionMatrix ℝ Q * ratMatrixCastHom ℝ e) χ := by
    obtain ⟨e, e', F⟩ := localShiftPoint i
    have hMulInv12 : ratMatrixCastHom ℝ e' * ratMatrixCastHom ℝ e = 1 := by rw [← map_mul, mul_eq_one_comm.1 F.inv, map_one]
    obtain ⟨P, χ, w⟩ := H ((ratMatrixCastHom ℝ e)ᵀ * domainActionMatrix ℝ Q * ratMatrixCastHom ℝ e) (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same (B := ratMatrixCastHom ℝ e)
        fun x y h => by simpa only [mulVec_mulVec, hMulInv12, one_mulVec] using congrArg (ratMatrixCastHom ℝ e' *ᵥ ·) h)
    refine ⟨e * domainActionMatrix ℚ P.1, domainActionMatrix ℚ P⁻¹.1 * e', ⟨?_, F.s.mul (Support2.int _), (Support2.int _).mul F.s', ?_, ?_⟩, χ, ?_⟩
    · rw [mul_assoc, ← mul_assoc (domainActionMatrix ℚ P.1), ← map_mul, P.mul_inv, map_one, one_mul, F.inv]
    · rw [map_mul, ← mul_assoc, ratCast_intCast_matrix]; exact (hProd5 (nz _) _).trans F.b
    · rw [map_mul, mul_assoc, ratCast_intCast_matrix]; exact (norm_mul_le_of_norm_le_one (nz _) _).trans F.b'
    · rw [map_mul, ratCast_intCast_matrix, transpose_mul]
      simp only [mul_assoc] at w ⊢
      exact w
  refine ⟨e, e', F, fun a b => ?_⟩
  have i' := mul_eq_one_comm.1 i
  have hMulInv12 : ∀ (K : Type) [Field K] [CharZero K], ratMatrixCastHom K e * ratMatrixCastHom K e' = 1 := fun K _ _ => by rw [← map_mul, F.inv, map_one]
  have hInvComm : ∀ (K : Type) [Field K] (u u' : SquareMatrix n K), u * u' = 1 →
      uᵀ * domainActionMatrix K Q * u * (u' * domainActionMatrix K Q.adjugate * u'ᵀ) = (Q.det : K) • 1 := fun K _ u u' z => by
    rw [mul_assoc, mul_assoc u', ← mul_assoc u, z, one_mul, mul_assoc, ← mul_assoc (domainActionMatrix K Q), hMulAdjugate, smul_mul_assoc, one_mul,
      mul_smul_comm, ← transpose_mul, mul_eq_one_comm.1 z, transpose_one]
  have u1 : (ratMatrixCastHom ℚ_[l] e)ᵀ * domainActionMatrix ℚ_[l] Q * ratMatrixCastHom ℚ_[l] e = (g' * ratMatrixCastHom ℚ_[l] e)ᵀ * domainActionMatrix ℚ_[l] Q * (g' * ratMatrixCastHom ℚ_[l] e) := by
    conv_rhs => rw [← q]
    rw [← mul_assoc (g' * _)ᵀ, ← mul_assoc (g' * _)ᵀ, ← transpose_mul, ← mul_assoc g, i', one_mul, mul_assoc _ g, ← mul_assoc g,
      i', one_mul]
  have hConjEq : ratMatrixCastHom ℚ_[l] e' * domainActionMatrix ℚ_[l] Q.adjugate * (ratMatrixCastHom ℚ_[l] e')ᵀ =
      (ratMatrixCastHom ℚ_[l] e' * g) * domainActionMatrix ℚ_[l] Q.adjugate * (ratMatrixCastHom ℚ_[l] e' * g)ᵀ := by
    have hEqA := hInvComm _ _ _ (hMulInv12 ℚ_[l])
    have hEqB := hInvComm _ (g' * ratMatrixCastHom ℚ_[l] e) (ratMatrixCastHom ℚ_[l] e' * g) (by rw [mul_assoc, ← mul_assoc (ratMatrixCastHom _ e), hMulInv12, one_mul, i])
    rw [← u1, ← hEqA] at hEqB
    have hScaledEq := congrArg (((Q.det : ℚ_[l]))⁻¹ • ·) hEqA
    simp only [← mul_smul_comm, inv_smul_smul₀ (show (Q.det : ℚ_[l]) ≠ 0 from Int.cast_ne_zero.2 d0)] at hScaledEq
    exact ((IsUnit.of_mul_eq_one _ hScaledEq).mul_left_cancel hEqB).symm
  have B := pow_bound_le_counting_bound hc w (Int.cast_ne_zero.2 d0) (hInvComm ℝ _ _ (hMulInv12 ℝ))
    (by simpa only [map_mul, ratCast_transpose2, ratCast_intCast_matrix] using one_le_abs_of_ne_zero ((F.s.translateWitt.mul (B := domainActionMatrix ℚ Q) (Support2.int Q)).mul F.s) (by
      rw [map_mul, map_mul, ratCast_transpose2, ratCast_intCast_matrix, u1]; exact norm_le_one_iff_supported_padicInt.2 (((norm_le_one_iff_supported_padicInt.1 F.b).translateWitt.mul (norm_le_one_iff_supported_padicInt.1 (nz Q))).mul (norm_le_one_iff_supported_padicInt.1 F.b))))
    (by simpa only [map_mul, ratCast_transpose2, ratCast_intCast_matrix] using one_le_abs_of_ne_zero ((F.s'.mul (B := domainActionMatrix ℚ Q.adjugate) (Support2.int _)).mul F.s'.translateWitt) (by
      rw [map_mul, map_mul, ratCast_transpose2, ratCast_intCast_matrix, hConjEq]; exact norm_le_one_iff_supported_padicInt.2 (((norm_le_one_iff_supported_padicInt.1 F.b').mul (norm_le_one_iff_supported_padicInt.1 (nz _))).mul (norm_le_one_iff_supported_padicInt.1 F.b').translateWitt)))
  have dg : ∀ (u G : SquareMatrix n ℝ) j, ((fun i => u i j) ⬝ᵥ G *ᵥ fun i => u i j) = (uᵀ * G * u) j j := fun u G j => by
    rw [mul_assoc]; rfl
  have sq : ∀ x : ℝ, |x| ≤ x ^ 2 + 1 := fun x => by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
  have p1 : 0 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by positivity
  have p2 : 0 ≤ (∑ j, |domainActionMatrix ℝ Q j j|) / (c * c) := by positivity
  constructor
  · have v1 := H0 fun i => ratMatrixCastHom ℝ e i b
    rw [dg] at v1
    have v2 : c₀ * (e a b : ℝ) ^ 2 ≤ c₀ * ∑ i, ratMatrixCastHom ℝ e i b ^ 2 := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => ratMatrixCastHom ℝ e i b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) h0.le
    have v3 : (e a b : ℝ) ^ 2 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by
      rw [le_div_iff₀ (by positivity)]
      have := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (v2.trans v1) hc.le) hc.le).trans (B b).2
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e a b)]
  · have v1 := w.2.2.2 fun i => ratMatrixCastHom ℝ e' i b
    rw [dg, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, hMulInv12, transpose_one, mul_one, one_mul] at v1
    have v2 : c * (e' a b : ℝ) ^ 2 ≤ ∑ i, χ i * ratMatrixCastHom ℝ e' i b ^ 2 := (mul_le_mul_of_nonneg_right (B a).1 (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun i => χ i * ratMatrixCastHom ℝ e' i b ^ 2) (fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))
        (Finset.mem_univ a))
    have v3 : (e' a b : ℝ) ^ 2 ≤ (∑ j, |domainActionMatrix ℝ Q j j|) / (c * c) := by
      rw [le_div_iff₀ (by positivity)]
      have := (((mul_le_mul_of_nonneg_left v2 hc.le).trans v1).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |domainActionMatrix ℝ Q j j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e' a b)]

theorem exists_rational_aut_approx_padic_pow (mk : extendLie n) {Q : SquareMatrix n ℤ} (hQ : (domainActionMatrix ℝ Q).PosDef) (T : Vec2 n ℤ) {s s' : SquareMatrix n ℚ_[l]} (i : s' * s = 1) (a : harm L s)
    (t : (s *ᵥ fun i => (T i : ℚ_[l])) = fun i => (T i : ℚ_[l])) (q : sᵀ * domainActionMatrix ℚ_[l] Q * s = domainActionMatrix ℚ_[l] Q) {ε : ℝ} (h : 0 < ε) :
    ∃ (τ τ' : SquareMatrix n ℚ) (k j : ℕ) (w : SquareMatrix n ℚ_[l]), 0 < j ∧ τ * τ' = 1 ∧ Support2 (integersAwayFrom l) τ ∧ Support2 (integersAwayFrom l) τ' ∧ harm L τ ∧
      ((τ *ᵥ fun i => (T i : ℚ)) = fun i => (T i : ℚ)) ∧ ‖w - 1‖ < ε ∧ w = s' ^ (k + j) * ratMatrixCastHom ℚ_[l] τ * s ^ k := by
  obtain ⟨C, H⟩ := reduce2 (l := l) mk hQ
  have hPowMulPow : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' F b using fun k : ℕ => H _ _ (hPowMulPow k) (inv_pow' q k)
  obtain ⟨X, -, φ, hPhiStrictMono, tt⟩ := (isCompact_closedBall (0 : SquareMatrix n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * ratMatrixCastHom ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (F k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using structureData_mem_of_supported (L := L) (T := T) (S := ExpansionTermIndex) (e := of fun i j k => e k i j) (e' := of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, chartData2 L T (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := exists_int_of_norm_le_one (structureData_mem_of_supported (L := L) (T := T) (F k).s (F k).s' p) (by
      have m := structureData_mem_of_supported (L := L) (T := T) (norm_le_one_iff_supported_padicInt.1 (F k).b) (norm_le_one_iff_supported_padicInt.1 (F k).b') p
      rw [← structureData_invariant_of_aut (isAut_pow a k) (hPowMulPow k) (pow_mulVec_eq_of_fixed t k), ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (hPowMulPow k), one_mul,
        mul_one, ← map_structureData] at m
      exact m)
    have v := hB p k
    rw [show chartData2 L T (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = chartData2 L T (e k) (e' k) p from
      map_structureData (Pi.evalRingHom (fun _ : ℕ => ℚ) k) p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => chartData2 L T (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (hPhiStrictMono (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  obtain ⟨a1, a2⟩ := isAut_of_structureData_eq (F k).inv (F k').inv eq
  refine ⟨e k' * e' k, e k * e' k', k, j + 1, _, j.succ_pos, ?_, (F k').s.mul (F k).s', (F k).s.mul (F k').s', a1, a2, ?_, rfl⟩
  · rw [mul_assoc, ← mul_assoc (e' k), mul_eq_one_comm.1 (F k).inv, one_mul, (F k').inv]
  · refine lt_of_eq_of_lt ?_ ((hProd5 (F k).b' _).trans_lt d)
    rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (ratMatrixCastHom _ (e k)), ← map_mul, (F k).inv, map_one, one_mul, hPowMulPow, ← add_assoc, ← hj,
      map_mul]
    simp only [mul_assoc]

end PureShimura2.E.TorsionApproximation
