/- Reading edition
Shows that Galois-conjugate sums over a reduction datum carry centralizer-commuting
matrices for one structure-constant Lie lattice to another. This yields a group
homomorphism and rational lifts, using the fact that rationals are exactly the
ℂ-automorphism-fixed numbers.
-/

import Mathlib
import P.PureShimura.A.ArithmeticGroupCellStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
open E (ComplexSubfield)

section DegreeEstimates4
variable {n n₁ : ℕ}

theorem ad_single_eq_structure_const (L : LieLattice2 n) (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply]

theorem mem_lieCenter_iff_commute_structure (L : LieLattice2 n) {R : Type} [Field R] {T : SquareMatrix n R} :
    T ∈ lieCenter L R ↔ ∀ i, T * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * T := by
  constructor
  · intro h i
    have h' : ∀ x, T * ad L R x = ad L R x * T := h
    have := h' (Pi.single i 1)
    rwa [ad_single_eq_structure_const] at this
  · intro h
    show ∀ x, T * ad L R x = ad L R x * T
    intro x
    simp only [ad, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]

theorem ad_mulVec_of_mem_lieCenter (L : LieLattice2 n) {R : Type} [Field R] {T : SquareMatrix n R} (hT : T ∈ lieCenter L R) (x : Vec2 n R) :
    ad L R (T *ᵥ x) = T * ad L R x := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  simp only [Matrix.toLin'_apply]
  calc ad L R (T *ᵥ x) *ᵥ y = -(ad L R y *ᵥ (T *ᵥ x)) := PureShimura2.L.ad_mul_vec_antisymm _ _
    _ = -((ad L R y * T) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = -((T * ad L R y) *ᵥ x) := by rw [hT' y]
    _ = -(T *ᵥ (ad L R y *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
    _ = -(T *ᵥ (-(ad L R x *ᵥ y))) := by rw [PureShimura2.L.ad_mul_vec_antisymm y x]
    _ = (T * ad L R x) *ᵥ y := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem lieCenter_mul_comm_of_period {L : LieLattice2 n} {J₀ : Vec2 n ℝ} (h : J₀ ∈ periodPoints2 L) {R : Type} [Field R] [CharZero R]
    {T S : SquareMatrix n R} (hT : T ∈ lieCenter L R) (hS : S ∈ lieCenter L R) : T * S = S * T := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  have hS' : ∀ y, S * ad L R y = ad L R y * S := hS
  have hT'' : ∀ y M, T * (ad L R y * M) = ad L R y * (T * M) := fun y M => by rw [← mul_assoc, hT', mul_assoc]
  have hS'' : ∀ y M, S * (ad L R y * M) = ad L R y * (S * M) := fun y M => by rw [← mul_assoc, hS', mul_assoc]
  have hD : T * S - S * T ∈ lieCenter L R := by
    show ∀ y, (T * S - S * T) * ad L R y = ad L R y * (T * S - S * T)
    intro y
    simp only [sub_mul, mul_sub, mul_assoc, hS', hT', hT'', hS'']
  have h0 : ∀ x, (T * S - S * T) *ᵥ x = 0 := fun x => PureShimura2.L.eq_zero_of_ad_eq_zero h (by
    rw [ad_mulVec_of_mem_lieCenter L hD, sub_mul, mul_assoc, hS' x, ← mul_assoc, ← ad_mulVec_of_mem_lieCenter L hT, mul_assoc, ← ad_mulVec_of_mem_lieCenter L hT, hS',
      sub_self])
  exact sub_eq_zero.1 (Matrix.toLin'.injective (LinearMap.ext fun x => by
    rw [Matrix.toLin'_apply, h0 x, map_zero, LinearMap.zero_apply]))

theorem map_ringEquiv_matrix_mul {a b c : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul (f := (σ : ℂ →+* ℂ))

theorem map_symm_map_eq_self {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A := by
  ext i j; simp

theorem map_ringEquiv_smul {a b : Type} (σ : ℂ ≃+* ℂ) (z : ℂ) (A : Matrix a b ℂ) : (z • A).map σ = σ z • A.map σ := by
  ext i j; simp

theorem ad_map_ringEquiv (L : LieLattice2 n) (σ : ℂ ≃+* ℂ) (x : Vec2 n ℂ) :
    (ad L ℂ x).map σ = ad L ℂ (fun i => σ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem intCast_map_ringEquiv {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℤ) : (height_mul2 ℂ A).map σ = height_mul2 ℂ A := by
  ext i j; simp [height_mul2]

theorem map_ringEquiv_mem_lieCenter (L : LieLattice2 n) (σ : ℂ ≃+* ℂ) {T : SquareMatrix n ℂ} (hT : T ∈ lieCenter L ℂ) : T.map σ ∈ lieCenter L ℂ := by
  have hT' : ∀ y, T * ad L ℂ y = ad L ℂ y * T := hT
  show ∀ x, T.map σ * ad L ℂ x = ad L ℂ x * T.map σ
  intro x
  have e : ad L ℂ x = (ad L ℂ (fun i => σ.symm (x i))).map σ := by rw [ad_map_ringEquiv]; simp
  rw [e, ← map_ringEquiv_matrix_mul, ← map_ringEquiv_matrix_mul, hT']

structure IdempotentFactorData (L : LieLattice2 n) (L₁ : LieLattice2 n₁) (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ)
    (ε : SquareMatrix n ℂ) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ lieCenter L₁ ℂ
  e : ∀ ω ∈ lieCenter L₁ ℂ, ∃ z : ℂ, ω * J = z • J
  f : ∀ x, ad L₁ ℂ (J *ᵥ x) = J * ad L ℂ x * J'
  g : ε ∈ lieCenter L ℂ

variable {L : LieLattice2 n} {L₁ : LieLattice2 n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ} {ε : SquareMatrix n ℂ}

theorem IdempotentFactorData.slotDegree (h : IdempotentFactorData L L₁ J J' ε) (σ : ℂ ≃+* ℂ) : IdempotentFactorData L L₁ (J.map σ) (J'.map σ) (ε.map σ) where
  a := by rw [← map_ringEquiv_matrix_mul, h.a]
  b := by rw [← map_ringEquiv_matrix_mul, h.b]
  c := by rw [← map_ringEquiv_matrix_mul, h.c]
  d := by rw [← map_ringEquiv_matrix_mul]; exact map_ringEquiv_mem_lieCenter L₁ σ h.d
  e ω hω := by
    obtain ⟨z, hz⟩ := h.e (ω.map σ.symm) (map_ringEquiv_mem_lieCenter L₁ σ.symm hω)
    refine ⟨σ z, ?_⟩
    have h1 := congrArg (fun M => M.map σ) hz
    simp only [map_ringEquiv_matrix_mul, map_symm_map_eq_self, map_ringEquiv_smul] at h1
    exact h1
  f x := by
    have h1 := congrArg (fun M => M.map σ) (h.f (fun i => σ.symm (x i)))
    simp only [map_ringEquiv_matrix_mul, ad_map_ringEquiv] at h1
    have e1 : (fun i => σ ((J *ᵥ fun i => σ.symm (x i)) i)) = J.map σ *ᵥ x := by
      ext i; simp [Matrix.mulVec, dotProduct, map_sum]
    have e2 : (fun i => σ (σ.symm (x i))) = x := by ext i; simp
    rw [e1, e2] at h1
    exact h1
  g := map_ringEquiv_mem_lieCenter L σ h.g

theorem IdempotentFactorData.jPrime_mul_proj (h : IdempotentFactorData L L₁ J J' ε) : J' * (J * J') = J' := by rw [← Matrix.mul_assoc, h.a, h.c]

theorem IdempotentFactorData.j_mul_jPrime_mul_j (h : IdempotentFactorData L L₁ J J' ε) : J * J' * J = J := by rw [Matrix.mul_assoc, h.a, h.b]

theorem IdempotentFactorData.hIdem4 (h : IdempotentFactorData L L₁ J J' ε) : ε * ε = ε := by
  calc ε * ε = (J' * J) * ε := by rw [h.a]
    _ = J' * (J * ε) := Matrix.mul_assoc _ _ _
    _ = ε := by rw [h.b, h.a]

theorem IdempotentFactorData.e' (h : IdempotentFactorData L L₁ J J' ε) {y₁ : Vec2 n₁ ℝ} (hL₁ : y₁ ∈ periodPoints2 L₁) {ω : SquareMatrix n₁ ℂ} (hω : ω ∈ lieCenter L₁ ℂ) {z : ℂ}
    (hz : ω * J = z • J) : J' * ω = z • J' := by
  calc J' * ω = (J' * (J * J')) * ω := by rw [h.jPrime_mul_proj]
    _ = J' * (ω * (J * J')) := by rw [Matrix.mul_assoc, lieCenter_mul_comm_of_period hL₁ h.d hω]
    _ = J' * ((ω * J) * J') := by rw [Matrix.mul_assoc ω]
    _ = z • (J' * (J * J')) := by rw [hz, Matrix.smul_mul, Matrix.mul_smul]
    _ = z • J' := by rw [h.jPrime_mul_proj]
end DegreeEstimates4

section MatrixPairing
variable {n n₁ : ℕ}

theorem ad_map_ringHom6 (L : LieLattice2 n) {K : Type} [Field K] (κ : K →+* ℂ) (x : Vec2 n K) :
    (ad L K x).map κ = ad L ℂ (fun i => κ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem map_ringHom_mem_lieCenter (L : LieLattice2 n) {K : Type} [Field K] (κ : K →+* ℂ) {T : SquareMatrix n K} (hT : T ∈ lieCenter L K) :
    T.map κ ∈ lieCenter L ℂ := by
  rw [mem_lieCenter_iff_commute_structure] at hT ⊢
  intro i
  have h1 := congrArg (fun M => M.map κ) (hT i)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1

theorem commute_of_commute_rational_center (L : LieLattice2 n) {T : SquareMatrix n ℂ} (hT : T ∈ lieCenter L ℂ) {M : SquareMatrix n ℂ}
    (hM : ∀ ω : SquareMatrix n ℚ, ω ∈ lieCenter L ℚ → M * ω.map (Rat.cast : ℚ → ℂ) = ω.map (Rat.cast : ℚ → ℂ) * M) : M * T = T * M := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  let f : Module.Basis.ofVectorSpaceIndex ℚ ℂ → SquareMatrix n ℚ := fun b => T.map (fun z => B.repr z b)
  have key : ∀ b (z : ℂ) (m : ℤ), B.repr (z * (m : ℂ)) b = B.repr z b * m := fun b z m => by
    have : z * (m : ℂ) = ((m : ℚ)) • z := by rw [Rat.smul_def]; push_cast; ring
    rw [this, map_smul]; simp [mul_comm]
  have hReprIntMul : ∀ b (z : ℂ) (m : ℤ), B.repr ((m : ℂ) * z) b = m * B.repr z b := fun b z m => by
    rw [mul_comm, key, mul_comm]
  have hf : ∀ b, f b ∈ lieCenter L ℚ := fun b => by
    rw [mem_lieCenter_iff_commute_structure] at hT ⊢
    intro i
    ext p q
    have h1 := congrArg (fun M : SquareMatrix n ℂ => B.repr (M p q) b) (hT i)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, key, hReprIntMul] at h1
    simpa [f, Matrix.mul_apply] using h1
  let S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ) := Finset.univ.biUnion fun p : Fin n × Fin n => (B.repr (T p.1 p.2)).support
  have hT' : T = ∑ b ∈ S, (B b : ℂ) • (f b).map (Rat.cast : ℚ → ℂ) := by
    ext p q
    have hsub : (B.repr (T p q)).support ⊆ S := fun b hb => Finset.mem_biUnion.2 ⟨(p, q), Finset.mem_univ _, hb⟩
    have h1 := B.linearCombination_repr (T p q)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub (fun i a => a • B i) (fun _ _ => zero_smul _ _)] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, f]
    conv_lhs => rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  rw [hT', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hM _ (hf b)]

theorem intCast_mem_lieCenter_of_bounded {D : Datum2} {O : SquareMatrix D.n ℤ} (h : E.boundedIntegralGeneratorData D ⊤ O) (R : Type) [Field R] : height_mul2 R O ∈ lieCenter D.L R := by
  have hOCommute : ∀ i, O * D.L.c i = D.L.c i * O := fun i => by
    ext p j
    have e0 : (D.L.c i).map (Int.cast : ℤ → ℤ) = D.L.c i := by ext; simp
    have h1 := (h (Pi.single i 1) Submodule.mem_top).2 (Pi.single j 1) Submodule.mem_top
    rw [ad_single_eq_structure_const, e0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h1
    have h2 := congrFun h1 p
    simpa [Matrix.col_apply, Matrix.transpose_apply] using h2
  rw [mem_lieCenter_iff_commute_structure]
  intro i
  have e : (O * D.L.c i).map (Int.castRingHom R) = (D.L.c i * O).map (Int.castRingHom R) := by rw [hOCommute i]
  rw [Matrix.map_mul, Matrix.map_mul] at e
  exact e

theorem intCast_matrix_mul3 {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    height_mul2 R (A * B) = height_mul2 R A * height_mul2 R B := Matrix.map_mul (f := Int.castRingHom R)

theorem mul_chain_commute (P O K' : SquareMatrix n₁ ℂ) (ι' iotaDoublePrime : Matrix (Fin n₁) (Fin n) ℂ) (k : SquareMatrix n ℂ) (X : Matrix (Fin n) (Fin n₁) ℂ)
    (z : ℂ) (hProdMem2 : P * O = O * P) (hPIota : P * ι' = iotaDoublePrime) (hz : O * iotaDoublePrime = z • iotaDoublePrime) (hK : K' * iotaDoublePrime = iotaDoublePrime * k) :
    P * (O * ι' * k * X) = K' * (P * (O * ι' * X)) := by
  calc P * (O * ι' * k * X) = (P * O) * ι' * k * X := by simp only [Matrix.mul_assoc]
    _ = O * (P * ι') * k * X := by rw [hProdMem2]; simp only [Matrix.mul_assoc]
    _ = (O * iotaDoublePrime) * k * X := by rw [hPIota]
    _ = z • (iotaDoublePrime * k * X) := by rw [hz]; simp only [Matrix.smul_mul]
    _ = z • (K' * iotaDoublePrime * X) := by rw [hK]
    _ = K' * ((O * iotaDoublePrime) * X) := by rw [hz]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = K' * (O * (P * ι') * X) := by rw [hPIota]
    _ = K' * (P * (O * ι' * X)) := by
        rw [show P * (O * ι' * X) = O * (P * ι') * X by
          rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P O, hProdMem2]; simp only [Matrix.mul_assoc]]
end MatrixPairing

section OppositeFlags
variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q)

theorem idempotentFactor_of_reduction (hε : ε ∈ lieCenter D.L ℂ) : IdempotentFactorData D.L D₁.L b.J b.J' ε :=
  ⟨b.conj_mul_eq2.1, b.conj_mul_eq2.2.1, b.conj_mul_eq2.2.2.1, b.conj_mul_eq2.2.2.2.2.1, b.conj_mul_eq2.2.2.2.2.2.1, b.conj_mul_eq2.2.2.2.2.2.2, hε⟩

theorem map_j_jPrime_iota (σ : ℂ ≃+* ℂ) : b.J.map σ * b.J'.map σ * height_mul2 ℂ b.ι = b.J.map σ := by
  have h1 := congrArg (fun M => M.map σ) b.conj_mul_eq2.2.2.2.1
  simp only [map_ringEquiv_matrix_mul, intCast_map_ringEquiv] at h1
  exact h1

theorem map_jPrime_iota_eq_eps (hε : ε ∈ lieCenter D.L ℂ) (σ : ℂ ≃+* ℂ) : b.J'.map σ * height_mul2 ℂ b.ι = ε.map σ := by
  have h := (idempotentFactor_of_reduction b hε).slotDegree σ
  calc b.J'.map σ * height_mul2 ℂ b.ι = (b.J'.map σ * (b.J.map σ * b.J'.map σ)) * height_mul2 ℂ b.ι := by rw [h.jPrime_mul_proj]
    _ = b.J'.map σ * (b.J.map σ * b.J'.map σ * height_mul2 ℂ b.ι) := by simp only [Matrix.mul_assoc]
    _ = ε.map σ := by rw [map_j_jPrime_iota, h.a]

theorem sum_conj_iota_eq_one_complex : ∑ i, height_mul2 ℂ (b.O i) * height_mul2 ℂ b.ι * height_mul2 ℂ (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → ℂ)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, height_mul2] at h2 ⊢
  push_cast at h2
  exact h2

theorem sum_conj_iota_eq_one (K : Type) [Field K] : ∑ i, height_mul2 K (b.O i * b.ι) * height_mul2 K (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → K)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, height_mul2] at h2 ⊢
  push_cast at h2 ⊢
  exact h2

theorem exists_unique_matching_embedding (ρ : ℂ ≃+* ℂ) : ∃ τ₀ ∈ b.s, IsRelated2 F ρ τ₀ ∧ (∀ t ∈ b.s, IsRelated2 F ρ t → t = τ₀) ∧ b.J.map ρ = b.J.map τ₀ ∧
    b.J'.map ρ = b.J'.map τ₀ ∧ ∀ τ ∈ b.s, τ ≠ τ₀ → b.J'.map ρ * b.J.map τ = 0 := by
  obtain ⟨τ₀, ⟨h0s, hTauSpec⟩, hu⟩ := (b.rat.2.2.2.2.1 ρ).2
  refine ⟨τ₀, h0s, hTauSpec, fun t ht ha => hu t ⟨ht, ha⟩, ?_, ?_, ?_⟩
  · ext i j; exact hTauSpec _ (b.rat.1 i j)
  · ext i j; exact hTauSpec _ (b.rat.2.1 i j)
  · intro τ hτ hNonzero
    have hna : ¬ IsRelated2 F (τ.trans ρ.symm) (.refl ℂ) := fun hConj => hNonzero (hu τ ⟨hτ, fun z hz => by
      have := hConj z hz
      simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at this
      rw [show ρ z = ρ (ρ.symm (τ z)) by rw [this], RingEquiv.apply_symm_apply]⟩)
    have h1 := congrArg (fun M => M.map ρ) ((b.rat.2.2.2.2.1 (τ.trans ρ.symm)).1 hna)
    simp only [map_ringEquiv_matrix_mul] at h1
    have e : (b.J.map (τ.trans ρ.symm)).map ρ = b.J.map τ := by ext; simp
    rw [e] at h1
    simpa using h1

theorem jPrime_mul_j_eq_zero_of_ne {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) : ∀ τ ∈ b.s, τ ≠ σ → b.J'.map σ * b.J.map τ = 0 := by
  obtain ⟨τ₀, _, -, hu, -, -, ho⟩ := exists_unique_matching_embedding b σ
  have e := hu σ hσ (fun _ _ => rfl)
  subst e
  exact ho
end OppositeFlags

section galoisConjSum
variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q)

def galoisConjSum (kf : (ℂ ≃+* ℂ) → SquareMatrix D.n ℂ) : SquareMatrix D₁.n ℂ := ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ

include b in
theorem eps_entries_mem_field : entriesInField F ε := fun i j => by
  rw [← b.conj_mul_eq2.1, Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _ (b.rat.2.1 i r) (b.rat.1 r j)

variable (hε : ε ∈ lieCenter D.L ℂ)
include hε

theorem ext_eq_galoisConjSum_const (k : SquareMatrix D.n ℂ) (hk : ∀ T ∈ lieCenter D.L ℂ, k * T = T * k) : b.ext ℂ k = galoisConjSum b fun _ => k := by
  have hs : ∑ σ ∈ b.s, (b.J * b.J').map σ = 1 := b.rat.2.2.2.2.2
  have hMapMul : ∀ σ ∈ b.s, (b.J * b.J').map σ * b.ext ℂ k = b.J.map σ * k * b.J'.map σ := by
    intro σ _
    have h := (idempotentFactor_of_reduction b hε).slotDegree σ
    have hP : (b.J * b.J').map σ = b.J.map σ * b.J'.map σ := map_ringEquiv_matrix_mul _ _ _
    have hK : b.J.map σ * k * b.J'.map σ * b.J.map σ = b.J.map σ * k := by
      rw [Matrix.mul_assoc (b.J.map σ * k), h.a, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    have hPIota := map_j_jPrime_iota b σ
    rw [hP]
    unfold GaloisTransferData.ext
    rw [Matrix.mul_sum]
    have term : ∀ i, b.J.map σ * b.J'.map σ * (height_mul2 ℂ (b.O i * b.ι) * k * height_mul2 ℂ (b.X i)) =
        b.J.map σ * k * b.J'.map σ * (b.J.map σ * b.J'.map σ * (height_mul2 ℂ (b.O i) * height_mul2 ℂ b.ι * height_mul2 ℂ (b.X i))) := fun i => by
      obtain ⟨z, hz⟩ := h.e _ (intCast_mem_lieCenter_of_bounded (b.one.2 i) ℂ)
      rw [intCast_matrix_mul3]
      exact mul_chain_commute _ _ _ _ _ k _ z (lieCenter_mul_comm_of_period D₁.mem h.d (intCast_mem_lieCenter_of_bounded (b.one.2 i) ℂ)) hPIota hz hK
    rw [Finset.sum_congr rfl fun i _ => term i, ← Matrix.mul_sum, ← Matrix.mul_sum, sum_conj_iota_eq_one_complex, Matrix.mul_one,
      ← Matrix.mul_assoc, hK]
  calc b.ext ℂ k = (∑ σ ∈ b.s, (b.J * b.J').map σ) * b.ext ℂ k := by rw [hs, Matrix.one_mul]
    _ = galoisConjSum b (fun _ => k) := by rw [Matrix.sum_mul]; exact Finset.sum_congr rfl hMapMul

variable (kf : (ℂ ≃+* ℂ) → SquareMatrix D.n ℂ)

theorem galoisConjSum_mul_j {τ : ℂ ≃+* ℂ} (hτ : τ ∈ b.s) : galoisConjSum b kf * b.J.map τ = b.J.map τ * kf τ * ε.map τ := by
  unfold galoisConjSum
  rw [Matrix.sum_mul, Finset.sum_eq_single τ]
  · rw [Matrix.mul_assoc (b.J.map τ * kf τ), ((idempotentFactor_of_reduction b hε).slotDegree τ).a]
  · intro σ hσ hNonzero
    rw [Matrix.mul_assoc (b.J.map σ * kf σ), jPrime_mul_j_eq_zero_of_ne b hσ τ hτ (Ne.symm hNonzero), Matrix.mul_zero]
  · intro h; exact absurd hτ h

theorem exists_jPrime_mul_galoisConjSum (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) (ρ : ℂ ≃+* ℂ) :
    ∃ τ₀ ∈ b.s, IsRelated2 F ρ τ₀ ∧ b.J'.map ρ * galoisConjSum b kf = kf τ₀ * b.J'.map ρ := by
  obtain ⟨τ₀, h0, ha, -, hIndexJ, hJ', ho⟩ := exists_unique_matching_embedding b ρ
  have h := (idempotentFactor_of_reduction b hε).slotDegree τ₀
  have hEpsEq : ε.map ρ = ε.map τ₀ := by ext i j; exact ha _ (eps_entries_mem_field b i j)
  refine ⟨τ₀, h0, ha, ?_⟩
  unfold galoisConjSum
  rw [Matrix.mul_sum, Finset.sum_eq_single τ₀]
  · rw [hJ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.a, ← hk _ h0, Matrix.mul_assoc, h.c]
  · intro σ hσ hNonzero
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ho σ hσ hNonzero, Matrix.zero_mul, Matrix.zero_mul]
  · intro h; exact absurd h0 h

theorem jPrime_mul_galoisConjSum (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) :
    b.J'.map σ * galoisConjSum b kf = kf σ * b.J'.map σ := by
  obtain ⟨τ₀, h0, ha, e⟩ := exists_jPrime_mul_galoisConjSum b hε kf hk σ
  obtain ⟨t, -, -, hu, -⟩ := exists_unique_matching_embedding b σ
  have e1 := hu σ hσ (fun _ _ => rfl)
  have e2 := hu τ₀ h0 ha
  rw [e, e2.trans e1.symm]

theorem galoisConjSum_commute_lieCenter {T : SquareMatrix D₁.n ℂ} (hT : T ∈ lieCenter D₁.L ℂ) : T * galoisConjSum b kf = galoisConjSum b kf * T := by
  unfold galoisConjSum
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := (idempotentFactor_of_reduction b hε).slotDegree σ
  obtain ⟨z, hz⟩ := h.e T hT
  have hz' := h.e' D₁.mem hT hz
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.mul_assoc (b.J.map σ * kf σ) (b.J'.map σ) T, hz']
  simp only [Matrix.smul_mul, Matrix.mul_smul]

theorem galoisConjSum_mul (kf' : (ℂ ≃+* ℂ) → SquareMatrix D.n ℂ) (hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ) :
    galoisConjSum b kf * galoisConjSum b kf' = galoisConjSum b (fun σ => kf σ * kf' σ) := by
  calc galoisConjSum b kf * galoisConjSum b kf' = ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ * galoisConjSum b kf' := Matrix.sum_mul _ _ _
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (b.J'.map σ * galoisConjSum b kf') := by simp only [Matrix.mul_assoc]
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (kf' σ * b.J'.map σ) :=
        Finset.sum_congr rfl fun σ hσ => by rw [jPrime_mul_galoisConjSum b hε kf' hk' hσ]
    _ = galoisConjSum b (fun σ => kf σ * kf' σ) := by unfold galoisConjSum; simp only [Matrix.mul_assoc]

theorem galoisConjSum_intertwines_ad (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ)
    (hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ) (y : Vec2 D₁.n ℂ) :
    galoisConjSum b kf * ad D₁.L ℂ y = ad D₁.L ℂ (galoisConjSum b kf *ᵥ y) * galoisConjSum b kf := by
  have hy : y = ∑ τ ∈ b.s, b.J.map τ *ᵥ (b.J'.map τ *ᵥ y) := by
    conv_lhs => rw [← Matrix.one_mulVec y, ← b.rat.2.2.2.2.2]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_ringEquiv_matrix_mul, ← Matrix.mulVec_mulVec]
  have one : ∀ τ ∈ b.s, ∀ a, galoisConjSum b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) =
      ad D₁.L ℂ (galoisConjSum b kf *ᵥ (b.J.map τ *ᵥ a)) * galoisConjSum b kf := by
    intro τ hτ a
    have h := (idempotentFactor_of_reduction b hε).slotDegree τ
    have hMulVecEq : galoisConjSum b kf *ᵥ (b.J.map τ *ᵥ a) = b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a)) := by
      rw [Matrix.mulVec_mulVec, galoisConjSum_mul_j b hε kf hτ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hMulVecEq]
    calc galoisConjSum b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) = b.J.map τ * kf τ * ε.map τ * ad D.L ℂ a * b.J'.map τ := by
          rw [h.f, ← Matrix.mul_assoc, ← Matrix.mul_assoc, galoisConjSum_mul_j b hε kf hτ]
      _ = b.J.map τ * (kf τ * ad D.L ℂ (ε.map τ *ᵥ a)) * b.J'.map τ := by
          simp only [ad_mulVec_of_mem_lieCenter D.L h.g, Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (kf τ * b.J'.map τ) := by
          rw [hH τ hτ]; simp only [Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (b.J'.map τ * galoisConjSum b kf) := by
          rw [jPrime_mul_galoisConjSum b hε kf hk hτ]
      _ = ad D₁.L ℂ (b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a))) * galoisConjSum b kf := by
          simp only [h.f, Matrix.mul_assoc]
  rw [hy, PureShimura2.L.ad_sum, Matrix.mulVec_sum, PureShimura2.L.ad_sum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun τ hτ => one τ hτ _

theorem galoisConjSum_const_mul_iota (k : SquareMatrix D.n ℂ) (hk : ∀ T ∈ lieCenter D.L ℂ, k * T = T * k) :
    galoisConjSum b (fun _ => k) * height_mul2 ℂ b.ι = height_mul2 ℂ b.ι * k := by
  calc galoisConjSum b (fun _ => k) * height_mul2 ℂ b.ι = ∑ σ ∈ b.s, b.J.map σ * k := by
        unfold galoisConjSum
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h := (idempotentFactor_of_reduction b hε).slotDegree σ
        rw [Matrix.mul_assoc (b.J.map σ * k), map_jPrime_iota_eq_eps b hε, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    _ = (∑ σ ∈ b.s, (b.J * b.J').map σ) * height_mul2 ℂ b.ι * k := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [map_ringEquiv_matrix_mul, map_j_jPrime_iota]
    _ = height_mul2 ℂ b.ι * k := by rw [b.rat.2.2.2.2.2, Matrix.one_mul]
end galoisConjSum

section pullbackExtend
variable {n n₁ : ℕ} {L : LieLattice2 n} {L₁ : LieLattice2 n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ}
  {ε : SquareMatrix n ℂ}

def pullbackExtend (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ) (ε : SquareMatrix n ℂ) (k : SquareMatrix n₁ ℂ) : SquareMatrix n ℂ :=
  J' * k * J + (1 - ε)

theorem IdempotentFactorData.hIndexJ (h : IdempotentFactorData L L₁ J J' ε) : J * (1 - ε) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h.b, sub_self]
theorem IdempotentFactorData.one_sub_eps_mul_jPrime (h : IdempotentFactorData L L₁ J J' ε) : (1 - ε) * J' = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.c, sub_self]
theorem IdempotentFactorData.one_sub_eps_idempotent (h : IdempotentFactorData L L₁ J J' ε) : (1 - ε) * (1 - ε) = 1 - ε := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h.hIdem4, sub_self, sub_zero]
theorem IdempotentFactorData.hEpsIdem (h : IdempotentFactorData L L₁ J J' ε) : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, h.hIdem4, sub_self]
theorem IdempotentFactorData.hDenPos (h : IdempotentFactorData L L₁ J J' ε) : ∀ x, (1 - ε) * ad L ℂ x = ad L ℂ x * (1 - ε) := fun x => by
  rw [sub_mul, mul_sub, one_mul, mul_one, (h.g : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε) x]

variable (h : IdempotentFactorData L L₁ J J' ε) {k : SquareMatrix n₁ ℂ} (hCommute20 : k * (J * J') = (J * J') * k)
include h

include hCommute20 in
theorem jPrime_mul_eq_pullback_mul : J' * k = pullbackExtend J J' ε k * J' := by
  calc J' * k = J' * (J * J') * k := by rw [h.jPrime_mul_proj]
    _ = J' * (k * (J * J')) := by rw [hCommute20]; simp only [Matrix.mul_assoc]
    _ = pullbackExtend J J' ε k * J' := by
        unfold pullbackExtend
        rw [Matrix.add_mul, h.one_sub_eps_mul_jPrime, add_zero]
        simp only [Matrix.mul_assoc]

theorem pullback_mul_one_sub_eps : pullbackExtend J J' ε k * (1 - ε) = 1 - ε := by
  unfold pullbackExtend
  rw [add_mul, Matrix.mul_assoc (J' * k) J (1 - ε), h.hIndexJ, Matrix.mul_zero, zero_add, h.one_sub_eps_idempotent]

include hCommute20 in
theorem pullbackExtend_mul (k' : SquareMatrix n₁ ℂ) : pullbackExtend J J' ε k * pullbackExtend J J' ε k' = pullbackExtend J J' ε (k * k') := by
  unfold pullbackExtend
  have e1 : J' * k * J * (J' * k' * J) = J' * (k * k') * J := by
    calc J' * k * J * (J' * k' * J) = J' * (k * (J * J')) * k' * J := by simp only [Matrix.mul_assoc]
      _ = J' * (J * J') * k * k' * J := by rw [hCommute20]; simp only [Matrix.mul_assoc]
      _ = J' * (k * k') * J := by rw [h.jPrime_mul_proj]; simp only [Matrix.mul_assoc]
  have hProdZero : J' * k * J * (1 - ε) = 0 := by rw [Matrix.mul_assoc (J' * k) J, h.hIndexJ, Matrix.mul_zero]
  have hz2 : (1 - ε) * (J' * k' * J) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.one_sub_eps_mul_jPrime, Matrix.zero_mul, Matrix.zero_mul]
  rw [add_mul, mul_add, mul_add, e1, hProdZero, hz2, h.one_sub_eps_idempotent, add_zero, zero_add]

theorem pullbackExtend_one : pullbackExtend J J' ε 1 = 1 := by
  unfold pullbackExtend
  rw [Matrix.mul_one, h.a, add_sub_cancel]

include hCommute20 in
theorem pullbackExtend_intertwines_ad (hH : ∀ a, k * ad L₁ ℂ a = ad L₁ ℂ (k *ᵥ a) * k) (a : Vec2 n ℂ) :
    pullbackExtend J J' ε k * ad L ℂ a = ad L ℂ (pullbackExtend J J' ε k *ᵥ a) * pullbackExtend J J' ε k := by
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have hDenPos : (1 - ε) ∈ lieCenter L ℂ := h.hDenPos
  set b' := J' *ᵥ (k *ᵥ (J *ᵥ a)) with hb'
  have hMulVecDecomp : pullbackExtend J J' ε k *ᵥ a = b' + (1 - ε) *ᵥ a := by
    unfold pullbackExtend
    rw [Matrix.add_mulVec, hb']
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hJMulVec : J *ᵥ b' = k *ᵥ (J *ᵥ a) := by
    have e : J * (J' * (k * J)) = k * J := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hCommute20, Matrix.mul_assoc, h.j_mul_jPrime_mul_j]
    rw [hb']
    simp only [Matrix.mulVec_mulVec, e]
  have hEpsFix : ε *ᵥ b' = b' := by
    rw [hb']
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.c]
  have hEpsilonFixesAd : ε * ad L ℂ b' = ad L ℂ b' := by rw [← ad_mulVec_of_mem_lieCenter L h.g, hEpsFix]
  have hAε : J * ad L ℂ a * ε = J * ad L ℂ a := by
    rw [Matrix.mul_assoc, ← hg a, ← Matrix.mul_assoc, h.b]
  have e1 : J * ad L ℂ b' * J' * k = k * J * ad L ℂ a * J' := by
    calc J * ad L ℂ b' * J' * k = ad L₁ ℂ (J *ᵥ b') * k := by rw [h.f]
      _ = ad L₁ ℂ (k *ᵥ (J *ᵥ a)) * k := by rw [hJMulVec]
      _ = k * ad L₁ ℂ (J *ᵥ a) := (hH _).symm
      _ = k * J * ad L ℂ a * J' := by rw [h.f]; simp only [Matrix.mul_assoc]
  have key : ad L ℂ b' * (J' * k * J) = J' * k * J * ad L ℂ a := by
    calc ad L ℂ b' * (J' * k * J) = ε * ad L ℂ b' * (J' * k * J) := by rw [hEpsilonFixesAd]
      _ = J' * (J * ad L ℂ b' * J' * k) * J := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * (k * J * ad L ℂ a * J') * J := by rw [e1]
      _ = J' * k * (J * ad L ℂ a * ε) := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * k * J * ad L ℂ a := by rw [hAε]; simp only [Matrix.mul_assoc]
  have hAdMulZero : ad L ℂ b' * (1 - ε) = 0 := by
    calc ad L ℂ b' * (1 - ε) = ε * ad L ℂ b' * (1 - ε) := by rw [hEpsilonFixesAd]
      _ = ad L ℂ b' * ε * (1 - ε) := by rw [hg b']
      _ = 0 := by rw [mul_assoc, h.hEpsIdem, mul_zero]
  have hLeftZero : (1 - ε) * ad L ℂ a * (J' * k * J) = 0 := by
    rw [h.hDenPos a, mul_assoc, ← Matrix.mul_assoc (1 - ε) (J' * k) J, ← Matrix.mul_assoc (1 - ε) J' k, h.one_sub_eps_mul_jPrime,
      Matrix.zero_mul, Matrix.zero_mul, mul_zero]
  have hCompress : (1 - ε) * ad L ℂ a * (1 - ε) = (1 - ε) * ad L ℂ a := by rw [h.hDenPos a, mul_assoc, h.one_sub_eps_idempotent]
  have hAdDecomposition : ad L ℂ (pullbackExtend J J' ε k *ᵥ a) = ad L ℂ b' + (1 - ε) * ad L ℂ a := by
    rw [hMulVecDecomp, PureShimura2.L.ad_add, ad_mulVec_of_mem_lieCenter L hDenPos]
  rw [hAdDecomposition]
  show (J' * k * J + (1 - ε)) * ad L ℂ a = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε))
  calc (J' * k * J + (1 - ε)) * ad L ℂ a = J' * k * J * ad L ℂ a + (1 - ε) * ad L ℂ a := add_mul _ _ _
    _ = ad L ℂ b' * (J' * k * J) + ad L ℂ b' * (1 - ε) +
        ((1 - ε) * ad L ℂ a * (J' * k * J) + (1 - ε) * ad L ℂ a * (1 - ε)) := by
        rw [key, hAdMulZero, hLeftZero, hCompress, add_zero, zero_add]
    _ = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε)) := by rw [add_mul, mul_add, mul_add]

theorem lieCenter_mul_eps_scalar {y₀ : Vec2 n ℝ} (hL : y₀ ∈ periodPoints2 L) {y₁ : Vec2 n₁ ℝ} (hL₁ : y₁ ∈ periodPoints2 L₁) {T : SquareMatrix n ℂ} (hT : T ∈ lieCenter L ℂ) :
    ∃ z : ℂ, T * ε = z • ε := by
  have hTRelation : T * ε = ε * T := lieCenter_mul_comm_of_period hL hT h.g
  have hT' : ∀ x, T * ad L ℂ x = ad L ℂ x * T := hT
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have hP : ∀ x, J * J' * ad L₁ ℂ x = ad L₁ ℂ x * (J * J') := h.d
  have hComplementMemCenter : (1 - J * J') ∈ lieCenter L₁ ℂ := fun x => by rw [sub_mul, mul_sub, one_mul, mul_one, hP x]
  have hComplementCommutesAd : ∀ x, (1 - J * J') * ad L₁ ℂ x = ad L₁ ℂ x * (1 - J * J') := hComplementMemCenter
  have hJTJMulComplement : J * T * J' * (1 - J * J') = 0 := by
    rw [mul_sub, mul_one, Matrix.mul_assoc (J * T) J' (J * J'), h.jPrime_mul_proj, sub_self]
  have hComplementMulJTJ : (1 - J * J') * (J * T * J') = 0 := by
    have e : J * J' * (J * T * J') = J * T * J' := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.j_mul_jPrime_mul_j]
    rw [sub_mul, one_mul, e, sub_self]
  have hc : ∀ c, J * T * J' * (J * ad L ℂ c * J') = J * ad L ℂ c * J' * (J * T * J') := fun c => by
    calc J * T * J' * (J * ad L ℂ c * J') = J * (T * (ε * ad L ℂ c)) * J' := by
          rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J * (ad L ℂ c * (ε * T)) * J' := by
          rw [hg c, ← mul_assoc, hT' c, mul_assoc, ← hTRelation, hTRelation]
      _ = J * ad L ℂ c * J' * (J * T * J') := by rw [← h.a]; simp only [Matrix.mul_assoc]
  have hT₁ : J * T * J' ∈ lieCenter L₁ ℂ := by
    show ∀ y, J * T * J' * ad L₁ ℂ y = ad L₁ ℂ y * (J * T * J')
    intro y
    have hy : ad L₁ ℂ y = J * ad L ℂ (J' *ᵥ y) * J' + (1 - J * J') * ad L₁ ℂ y := by
      rw [← h.f, ← ad_mulVec_of_mem_lieCenter L₁ hComplementMemCenter, ← PureShimura2.L.ad_add, Matrix.mulVec_mulVec, sub_mulVec, one_mulVec, add_sub_cancel]
    rw [hy, mul_add, add_mul, hc, ← mul_assoc, hJTJMulComplement, zero_mul, hComplementCommutesAd y, mul_assoc, hComplementMulJTJ, mul_zero]
  obtain ⟨z, hz⟩ := h.e _ hT₁
  refine ⟨z, ?_⟩
  have e2 : J' * (J * T * J' * J) = T * ε := by
    calc J' * (J * T * J' * J) = (J' * J) * T * (J' * J) := by simp only [Matrix.mul_assoc]
      _ = T * ε := by rw [h.a, ← hTRelation, mul_assoc, h.hIdem4]
  rw [← e2, hz, Matrix.mul_smul, h.a]

theorem lieCenter_commute_pullbackExtend {y₀ : Vec2 n ℝ} (hL : y₀ ∈ periodPoints2 L) {y₁ : Vec2 n₁ ℝ} (hL₁ : y₁ ∈ periodPoints2 L₁) {T : SquareMatrix n ℂ} (hT : T ∈ lieCenter L ℂ) :
    T * pullbackExtend J J' ε k = pullbackExtend J J' ε k * T := by
  obtain ⟨z, hz⟩ := lieCenter_mul_eps_scalar h hL hL₁ hT
  have hTRelation : T * ε = ε * T := lieCenter_mul_comm_of_period hL hT h.g
  have hTJPrimeEq : T * J' = z • J' := by rw [← h.c, ← Matrix.mul_assoc, hz, Matrix.smul_mul]
  have hJTEq : J * T = z • J := by rw [← h.b, Matrix.mul_assoc, ← hTRelation, hz, Matrix.mul_smul]
  unfold pullbackExtend
  rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hTRelation, ← Matrix.mul_assoc T (J' * k) J,
    ← Matrix.mul_assoc T J' k, hTJPrimeEq, Matrix.mul_assoc (J' * k) J T, hJTEq]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
end pullbackExtend

section AdjointDecomposition
variable {n : ℕ}

theorem homogeneous_iff_structure_const {L : LieLattice2 n} {R : Type} [CommRing R] {g : SquareMatrix n R} :
    PureShimura2.L.harm L g ↔ ∀ i, g * (L.c i).map (Int.cast : ℤ → R) = ad L R (g *ᵥ Pi.single i 1) * g := by
  constructor
  · intro h i
    have h' : ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g := h
    have := h' (Pi.single i 1)
    rwa [ad_single_eq_structure_const] at this
  · intro h
    show ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
    intro x
    have e1 : x = ∑ i, x i • (Pi.single i 1 : Fin n → R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc g * ad L R x = g * ad L R (∑ i, x i • Pi.single i 1) := by rw [← e1]
      _ = ∑ i, x i • (g * (L.c i).map (Int.cast : ℤ → R)) := by
          rw [PureShimura2.L.ad_sum, Finset.mul_sum]; simp only [PureShimura2.L.ad_smul, ad_single_eq_structure_const, Matrix.mul_smul]
      _ = ∑ i, x i • (ad L R (g *ᵥ Pi.single i 1) * g) := by simp only [h]
      _ = ad L R (g *ᵥ ∑ i, x i • Pi.single i 1) * g := by
          rw [Matrix.mulVec_sum, PureShimura2.L.ad_sum, Finset.sum_mul]
          simp only [Matrix.mulVec_smul, PureShimura2.L.ad_smul, Matrix.smul_mul]
      _ = ad L R (g *ᵥ x) * g := by rw [← e1]

theorem map_mulVec_single {K : Type} [Field K] (κ : K →+* ℂ) (g : SquareMatrix n K) (i : Fin n) :
    (fun j => κ ((g *ᵥ Pi.single i 1) j)) = g.map κ *ᵥ Pi.single i 1 := by
  ext j
  rw [RingHom.map_mulVec]
  congr 1
  ext m
  by_cases hm : m = i
  · subst hm; simp
  · simp [Pi.single_apply, hm]

theorem homogeneous_of_map_intertwines {L : LieLattice2 n} {K : Type} [Field K] (κ : K →+* ℂ) {g : SquareMatrix n K}
    (h : ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ) : PureShimura2.L.harm L g := by
  rw [homogeneous_iff_structure_const]
  intro i
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), ad_map_ringHom6]
  have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e1, map_mulVec_single, ← ad_single_eq_structure_const L ℂ i]
  exact h _

theorem map_intertwines_of_homogeneous {L : LieLattice2 n} {K : Type} [Field K] (κ : K →+* ℂ) {g : SquareMatrix n K} (h : PureShimura2.L.harm L g) :
    ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ := by
  have hC : PureShimura2.L.harm L (g.map κ) := by
    rw [homogeneous_iff_structure_const] at h ⊢
    intro i
    have h1 := congrArg (fun M => M.map κ) (h i)
    simp only [Matrix.map_mul (f := κ), ad_map_ringHom6] at h1
    have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
    rw [e1, map_mulVec_single] at h1
    exact h1
  exact hC

theorem commute_lieCenter_of_map {L : LieLattice2 n} {K : Type} [Field K] (κ : K →+* ℂ) {g : SquareMatrix n K}
    (h : ∀ T ∈ lieCenter L ℂ, T * g.map κ = g.map κ * T) : ∀ T ∈ lieCenter L K, T * g = g * T := fun T hT =>
  Matrix.map_injective κ.injective (by simp only [Matrix.map_mul (f := κ)]; exact h _ (map_ringHom_mem_lieCenter L κ hT))

theorem map_commute_lieCenter (L : LieLattice2 n) (K : Type) [Field K] (κ : K →+* ℂ) {k : SquareMatrix n K}
    (hk : ∀ T ∈ lieCenter L K, T * k = k * T) : ∀ T ∈ lieCenter L ℂ, k.map κ * T = T * k.map κ := by
  haveI : CharZero K := RingHom.charZero κ
  intro T hT
  refine commute_of_commute_rational_center L hT fun ω hω => ?_
  have hOmegaMapMemCenter : ω.map (Rat.cast : ℚ → K) ∈ lieCenter L K := by
    rw [mem_lieCenter_iff_commute_structure] at hω ⊢
    intro i
    have h1 := congrArg (fun M => M.map (Rat.castHom K)) (hω i)
    simp only [Matrix.map_mul (f := Rat.castHom K)] at h1
    have e : ((L.c i).map (Int.cast : ℤ → ℚ)).map (Rat.castHom K) = (L.c i).map (Int.cast : ℤ → K) := by ext; simp
    rw [e] at h1
    exact h1
  have h1 := congrArg (fun M => M.map κ) (hk _ hOmegaMapMemCenter)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : (ω.map (Rat.cast : ℚ → K)).map κ = ω.map (Rat.cast : ℚ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1.symm

theorem homogeneous_commute_of_mem_group {L : LieLattice2 n} {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) :
    PureShimura2.L.harm L (g : SquareMatrix n K) ∧ PureShimura2.L.harm L ((g⁻¹ : GL (Fin n) K) : SquareMatrix n K) ∧ (∀ T ∈ lieCenter L K, T * (g : SquareMatrix n K) = g * T) ∧
      ∀ T ∈ lieCenter L K, T * ((g⁻¹ : GL (Fin n) K) : SquareMatrix n K) = (g⁻¹ : GL (Fin n) K) * T := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a1, a2⟩ := (Submonoid.mem_units_iff _ _).1 h1
  obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a1, a2, Submonoid.mem_centralizer_iff.1 c1, Submonoid.mem_centralizer_iff.1 c2⟩

theorem mem_group_of_homogeneous_commute {L : LieLattice2 n} {K : Type} [Field K] (g : GL (Fin n) K) (a1 : PureShimura2.L.harm L (g : SquareMatrix n K))
    (a2 : PureShimura2.L.harm L ((g⁻¹ : GL (Fin n) K) : SquareMatrix n K)) (c1 : ∀ T ∈ lieCenter L K, T * (g : SquareMatrix n K) = g * T)
    (c2 : ∀ T ∈ lieCenter L K, T * ((g⁻¹ : GL (Fin n) K) : SquareMatrix n K) = (g⁻¹ : GL (Fin n) K) * T) : g ∈ G L K :=
  Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨a1, a2⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 c1, Submonoid.mem_centralizer_iff.2 c2⟩⟩
end AdjointDecomposition

section extGroupHom
variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q)

theorem ext_map_ringHom {K : Type} [Field K] (κ : K →+* ℂ) (k : SquareMatrix D.n K) : (b.ext K k).map κ = b.ext ℂ (k.map κ) := by
  ext p r
  simp only [GaloisTransferData.ext, Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, height_mul2, map_sum, map_mul, map_intCast]

theorem intCast_map_ringHom {K : Type} [Field K] (κ : K →+* ℂ) {a c : Type} (A : Matrix a c ℤ) : (height_mul2 K A).map κ = height_mul2 ℂ A := by
  ext; simp [height_mul2]

theorem ext_one (K : Type) [Field K] : b.ext K 1 = 1 := by
  unfold GaloisTransferData.ext
  simp only [Matrix.mul_one]
  exact sum_conj_iota_eq_one b K

variable (hε : ε ∈ lieCenter D.L ℂ) (K : Type) [Field K] (κ : K →+* ℂ)
include hε κ

theorem ext_mul2 {k k' : SquareMatrix D.n K} (hk : ∀ T ∈ lieCenter D.L K, T * k = k * T) (hk' : ∀ T ∈ lieCenter D.L K, T * k' = k' * T) :
    b.ext K k * b.ext K k' = b.ext K (k * k') := by
  have c1 := map_commute_lieCenter D.L K κ hk
  have c2 := map_commute_lieCenter D.L K κ hk'
  have hMappedProdCommutes : ∀ T ∈ lieCenter D.L ℂ, (k.map κ * k'.map κ) * T = T * (k.map κ * k'.map κ) := fun T hT => by
    rw [mul_assoc, c2 T hT, ← mul_assoc, c1 T hT, mul_assoc]
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), ext_map_ringHom]
  rw [ext_eq_galoisConjSum_const b hε _ c1, ext_eq_galoisConjSum_const b hε _ c2, ext_eq_galoisConjSum_const b hε _ hMappedProdCommutes,
    galoisConjSum_mul b hε _ _ (fun σ _ => c2 _ ((idempotentFactor_of_reduction b hε).slotDegree σ).g)]

theorem ext_homogeneous {k : SquareMatrix D.n K} (hk : ∀ T ∈ lieCenter D.L K, T * k = k * T) (hH : PureShimura2.L.harm D.L k) :
    PureShimura2.L.harm D₁.L (b.ext K k) :=
  homogeneous_of_map_intertwines κ (fun y => by
    have c1 := map_commute_lieCenter D.L K κ hk
    rw [ext_map_ringHom, ext_eq_galoisConjSum_const b hε _ c1]
    exact galoisConjSum_intertwines_ad b hε _ (fun σ _ => c1 _ ((idempotentFactor_of_reduction b hε).slotDegree σ).g) (fun σ _ => map_intertwines_of_homogeneous κ hH) y)

theorem ext_commute_lieCenter {k : SquareMatrix D.n K} (hk : ∀ T ∈ lieCenter D.L K, T * k = k * T) :
    ∀ T ∈ lieCenter D₁.L K, T * b.ext K k = b.ext K k * T :=
  commute_lieCenter_of_map κ (fun T hT => by
    rw [ext_map_ringHom, ext_eq_galoisConjSum_const b hε _ (map_commute_lieCenter D.L K κ hk)]
    exact galoisConjSum_commute_lieCenter b hε _ hT)

theorem ext_mul_iota {k : SquareMatrix D.n K} (hk : ∀ T ∈ lieCenter D.L K, T * k = k * T) :
    b.ext K k * height_mul2 K b.ι = height_mul2 K b.ι * k := by
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), ext_map_ringHom, intCast_map_ringHom]
  rw [ext_eq_galoisConjSum_const b hε _ (map_commute_lieCenter D.L K κ hk)]
  exact galoisConjSum_const_mul_iota b hε _ (map_commute_lieCenter D.L K κ hk)

theorem jPrime_mul_ext_map {k : SquareMatrix D.n K} (hk : ∀ T ∈ lieCenter D.L K, T * k = k * T) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (b.ext K k).map κ = k.map κ * b.J'.map σ := by
  have c1 := map_commute_lieCenter D.L K κ hk
  rw [ext_map_ringHom, ext_eq_galoisConjSum_const b hε _ c1]
  obtain ⟨τ₀, -, -, e⟩ := exists_jPrime_mul_galoisConjSum b hε (fun _ => k.map κ) (fun σ _ => c1 _ ((idempotentFactor_of_reduction b hε).slotDegree σ).g) σ
  exact e

def extGroupHom : G D.L K →* G D₁.L K where
  toFun k := ⟨⟨b.ext K k.1.1, b.ext K (k⁻¹).1.1,
      by
        have e : k.1.1 * (k⁻¹).1.1 = 1 := k.1.mul_inv
        rw [ext_mul2 b hε K κ (homogeneous_commute_of_mem_group k.2).2.2.1 (homogeneous_commute_of_mem_group k⁻¹.2).2.2.1, e, ext_one],
      by
        have e : (k⁻¹).1.1 * k.1.1 = 1 := k.1.inv_mul
        rw [ext_mul2 b hε K κ (homogeneous_commute_of_mem_group k⁻¹.2).2.2.1 (homogeneous_commute_of_mem_group k.2).2.2.1, e, ext_one]⟩,
    mem_group_of_homogeneous_commute _ (ext_homogeneous b hε K κ (homogeneous_commute_of_mem_group k.2).2.2.1 (homogeneous_commute_of_mem_group k.2).1)
      (ext_homogeneous b hε K κ (homogeneous_commute_of_mem_group k⁻¹.2).2.2.1 (homogeneous_commute_of_mem_group k⁻¹.2).1)
      (ext_commute_lieCenter b hε K κ (homogeneous_commute_of_mem_group k.2).2.2.1) (ext_commute_lieCenter b hε K κ (homogeneous_commute_of_mem_group k⁻¹.2).2.2.1)⟩
  map_one' := Subtype.ext (Units.ext (ext_one b K))
  map_mul' k k' := Subtype.ext (Units.ext (ext_mul2 b hε K κ (homogeneous_commute_of_mem_group k.2).2.2.1 (homogeneous_commute_of_mem_group k'.2).2.2.1).symm)

theorem exists_group_hom_ext : ∃ Φ : G D.L K →* G D₁.L K, ∀ k, (Φ k).1.1 = b.ext K k.1.1 ∧
    (Φ k).1.1 * height_mul2 K b.ι = height_mul2 K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ :=
  ⟨extGroupHom b hε K κ, fun k => ⟨rfl, ext_mul_iota b hε K κ (homogeneous_commute_of_mem_group k.2).2.2.1,
    fun σ => jPrime_mul_ext_map b hε K κ (homogeneous_commute_of_mem_group k.2).2.2.1 σ⟩⟩
end extGroupHom

section InvariantSubspaces
variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q) (hε : ε ∈ lieCenter D.L ℂ)
include hε

theorem exists_restricted_conj_element (σ : ℂ ≃+* ℂ) (k : GL (Fin D₁.n) ℂ) (hk : k ∈ G D₁.L ℂ) : ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ := by
  have h := (idempotentFactor_of_reduction b hε).slotDegree σ
  obtain ⟨a1, a2, c1, c2⟩ := homogeneous_commute_of_mem_group hk
  have hCommute20 : (k : SquareMatrix D₁.n ℂ) * (b.J.map σ * b.J'.map σ) = (b.J.map σ * b.J'.map σ) * (k : SquareMatrix D₁.n ℂ) :=
    (c1 _ h.d).symm
  have hkP' : ((k⁻¹ : GL (Fin D₁.n) ℂ) : SquareMatrix D₁.n ℂ) * (b.J.map σ * b.J'.map σ) =
      (b.J.map σ * b.J'.map σ) * ((k⁻¹ : GL (Fin D₁.n) ℂ) : SquareMatrix D₁.n ℂ) := (c2 _ h.d).symm
  let k₀ : GL (Fin D.n) ℂ := ⟨pullbackExtend (b.J.map σ) (b.J'.map σ) (ε.map σ) (k : SquareMatrix D₁.n ℂ),
    pullbackExtend (b.J.map σ) (b.J'.map σ) (ε.map σ) ((k⁻¹ : GL (Fin D₁.n) ℂ) : SquareMatrix D₁.n ℂ),
    by rw [pullbackExtend_mul h hCommute20, k.mul_inv, pullbackExtend_one h],
    by rw [pullbackExtend_mul h hkP', k.inv_mul, pullbackExtend_one h]⟩
  refine ⟨k₀, mem_group_of_homogeneous_commute _ (fun a => pullbackExtend_intertwines_ad h hCommute20 a1 a) (fun a => pullbackExtend_intertwines_ad h hkP' a2 a)
    (fun T hT => lieCenter_commute_pullbackExtend h D.mem D₁.mem hT) (fun T hT => lieCenter_commute_pullbackExtend h D.mem D₁.mem hT), jPrime_mul_eq_pullback_mul h hCommute20, pullback_mul_one_sub_eps h⟩
end InvariantSubspaces

section rational_of_fixed_by_all_autos
open IntermediateField

theorem exists_auto_extending_adjoin {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (e : Algebra.adjoin A (Set.range ((↑) : t → ℂ)) ≃+* Algebra.adjoin A (Set.range ((↑) : t → ℂ))) :
    ∃ σ : ℂ ≃+* ℂ, ∀ s, σ (algebraMap _ ℂ s) = algebraMap _ ℂ (e s) := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → ℂ) ht
  exact ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun s => IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e s⟩

theorem exists_auto_extending_base {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (α : A ≃+* A) : ∃ σ : ℂ ≃+* ℂ, ∀ a : A, σ (algebraMap A ℂ a) = algebraMap A ℂ (α a) := by
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv (↥t) α)).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := exists_auto_extending_adjoin ht e
  refine ⟨σ, fun a => ?_⟩
  have h1 := hσ (algebraMap A _ a)
  have e1 : e (algebraMap A _ a) = algebraMap A _ (α a) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    try rfl
  rw [e1, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h1
  exact h1

theorem exists_mvPolynomial_shift_equiv {ι : Type} (A : Type) [CommRing A] (i₀ : ι) :
    ∃ φ : MvPolynomial ι A ≃ₐ[A] MvPolynomial ι A, φ (MvPolynomial.X i₀) = MvPolynomial.X i₀ + 1 := by
  classical
  let f : ι → MvPolynomial ι A := fun i => MvPolynomial.X i + if i = i₀ then 1 else 0
  let g : ι → MvPolynomial ι A := fun i => MvPolynomial.X i - if i = i₀ then 1 else 0
  refine ⟨AlgEquiv.ofAlgHom (MvPolynomial.aeval f) (MvPolynomial.aeval g) ?_ ?_, ?_⟩
  · apply MvPolynomial.algHom_ext; intro i
    by_cases h : i = i₀ <;> simp [f, g, h]
  · apply MvPolynomial.algHom_ext; intro i
    by_cases h : i = i₀ <;> simp [f, g, h]
  · simp [f]

theorem exists_auto_shift_transcendental {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    {z : ℂ} (hz : z ∈ t) : ∃ σ : ℂ ≃+* ℂ, σ z = z + 1 := by
  obtain ⟨φ, hφ⟩ := exists_mvPolynomial_shift_equiv (ι := t) A ⟨z, hz⟩
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans φ.toRingEquiv).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := exists_auto_extending_adjoin ht e
  refine ⟨σ, ?_⟩
  have hX : algebraMap _ ℂ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = z := by
    rw [ht.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  have h1 := hσ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩))
  have e1 : e (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩ + 1) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply, hφ]
  rw [e1, hX] at h1
  simpa only [map_add, map_one, hX] using h1

theorem exists_auto_moving_algebraic2 {z : ℂ} (hz : IsAlgebraic ℚ z) (hr : ∀ r : ℚ, (r : ℂ) ≠ z) :
    ∃ α : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ,
      α ⟨z, mem_algebraicClosure_iff.2 hz⟩ ≠ ⟨z, mem_algebraicClosure_iff.2 hz⟩ := by
  classical
  set A := algebraicClosure ℚ ℂ
  set a : A := ⟨z, mem_algebraicClosure_iff.2 hz⟩
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hZIntegral : IsIntegral ℚ z := hz.isIntegral
  have hm : minpoly ℚ a = minpoly ℚ z :=
    (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ A ℂ) (algebraMap A ℂ).injective a).symm
  have hTwoLeMinpolyDegree : 2 ≤ (minpoly ℚ z).natDegree := by
    have h1 := minpoly.natDegree_pos hZIntegral
    have h2 : (minpoly ℚ z).natDegree ≠ 1 := fun h => by
      obtain ⟨r, hr'⟩ := minpoly.natDegree_eq_one_iff.1 h
      exact hr r (by rw [← hr']; simp)
    omega
  have hsep : (minpoly ℚ z).Separable := (minpoly.irreducible hZIntegral).separable
  have hMinpolySplits : ((minpoly ℚ z).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := ℂ) hsep hMinpolySplits
  have hZMemRootSet : z ∈ (minpoly ℚ z).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]; exact ⟨minpoly.ne_zero hZIntegral, minpoly.aeval ℚ z⟩
  obtain ⟨⟨z', hz'⟩, hNonzero⟩ := Fintype.exists_ne_of_one_lt_card
    (by convert (show 1 < Fintype.card ↥((minpoly ℚ z).rootSet ℂ) by rw [hcard]; omega))
    (⟨z, hZMemRootSet⟩ : ↥((minpoly ℚ z).rootSet ℂ))
  have hne' : z' ≠ z := fun h => hNonzero (Subtype.ext h)
  rw [Polynomial.mem_rootSet] at hz'
  have hZPrimeAlgebraic : IsAlgebraic ℚ z' := ⟨minpoly ℚ z, hz'.1, hz'.2⟩
  set a' : A := ⟨z', mem_algebraicClosure_iff.2 hZPrimeAlgebraic⟩
  have hAPrimeRoot : a' ∈ (minpoly ℚ a).aroots A := by
    rw [hm, Polynomial.mem_aroots]
    refine ⟨hz'.1, ?_⟩
    apply (algebraMap A ℂ).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hz'.2
  let ϕ : ℚ⟮a⟯ →ₐ[ℚ] A := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨a', hAPrimeRoot⟩
  let ψ : A →ₐ[ℚ] A := ϕ.liftNormal A
  have hψ : ψ a = a' := by
    have h1 := AlgHom.liftNormal_commutes ϕ A (AdjoinSimple.gen ℚ a)
    rw [AdjoinSimple.algebraMap_gen, algHomAdjoinIntegralEquiv_symm_apply_gen] at h1
    exact h1
  have hbij : Function.Bijective ψ := Algebra.IsAlgebraic.algHom_bijective ψ
  refine ⟨(AlgEquiv.ofBijective ψ hbij).toRingEquiv, ?_⟩
  show ψ a ≠ a
  rw [hψ]
  intro h
  exact hne' (congrArg Subtype.val h)

theorem rational_of_fixed_by_all_autos (z : ℂ) (hz : ∀ τ : ℂ ≃+* ℂ, τ z = z) : ∃ r : ℚ, (r : ℂ) = z := by
  by_contra hr
  push_neg at hr
  by_cases halg : IsAlgebraic ℚ z
  · obtain ⟨α, hα⟩ := exists_auto_moving_algebraic2 halg hr
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (algebraicClosure ℚ ℂ) ℂ
    obtain ⟨σ, hσ⟩ := exists_auto_extending_base ht α
    have h1 := hσ ⟨z, mem_algebraicClosure_iff.2 halg⟩
    have e0 : algebraMap (algebraicClosure ℚ ℂ) ℂ ⟨z, mem_algebraicClosure_iff.2 halg⟩ = z := rfl
    rw [e0, hz] at h1
    exact hα (Subtype.ext h1.symm)
  · have hT : Transcendental (algebraicClosure ℚ ℂ) z := Transcendental.algebraicClosure halg
    have hs : AlgebraicIndepOn (algebraicClosure ℚ ℂ) id ({z} : Set ℂ) :=
      (algebraicIndependent_singleton_iff (R := algebraicClosure ℚ ℂ)
        (x := fun i : ({z} : Set ℂ) => id (i : ℂ)) ⟨z, rfl⟩).2 hT
    obtain ⟨t, hzt, ht⟩ := exists_isTranscendenceBasis_superset hs
    obtain ⟨σ, hσ⟩ := exists_auto_shift_transcendental ht (hzt rfl)
    rw [hz] at hσ
    have h1 : (1 : ℂ) = 0 := by linear_combination -hσ
    exact one_ne_zero h1
end rational_of_fixed_by_all_autos

section AlgebraicConjugates
variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q)

noncomputable def matchingEmbedding (ρ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := Classical.choose (exists_unique_matching_embedding b ρ)

theorem matchingEmbedding_spec (ρ : ℂ ≃+* ℂ) : matchingEmbedding b ρ ∈ b.s ∧ IsRelated2 F ρ (matchingEmbedding b ρ) ∧ ∀ t ∈ b.s, IsRelated2 F ρ t → t = matchingEmbedding b ρ :=
  have h := Classical.choose_spec (exists_unique_matching_embedding b ρ)
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem galoisConjSum_map_invariant (M : SquareMatrix D₁.n ℂ) (hM : entriesInField F M) (τ : ℂ ≃+* ℂ) :
    (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map σ := by
  have e1 : (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map (σ.trans τ) := by
    ext p r; simp [Matrix.sum_apply, map_sum]
  rw [e1]
  refine Finset.sum_nbij' (fun σ => matchingEmbedding b (σ.trans τ)) (fun σ => matchingEmbedding b (σ.trans τ.symm))
    (fun σ _ => (matchingEmbedding_spec b _).1) (fun σ _ => (matchingEmbedding_spec b _).1) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := matchingEmbedding_spec b (σ.trans τ)
    obtain ⟨-, -, hu⟩ := matchingEmbedding_spec b ((matchingEmbedding b (σ.trans τ)).trans τ.symm)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := matchingEmbedding_spec b (σ.trans τ.symm)
    obtain ⟨-, -, hu⟩ := matchingEmbedding_spec b ((matchingEmbedding b (σ.trans τ.symm)).trans τ)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ _
    obtain ⟨-, ha, -⟩ := matchingEmbedding_spec b (σ.trans τ)
    ext p r
    exact ha _ (hM p r)

theorem field_entries_conj_product {A₀ : SquareMatrix D.n ℂ} (hA : entriesInField F A₀) : entriesInField F (b.J * A₀ * b.J') := fun i j => by
  simp only [Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _
    (IntermediateField.sum_mem _ fun t _ => IntermediateField.mul_mem _ (b.rat.1 i t) (hA t r)) (b.rat.2.1 r j)

theorem galoisConjSum_map_eq_sum (A₀ : SquareMatrix D.n ℂ) : galoisConjSum b (fun σ => A₀.map σ) = ∑ σ ∈ b.s, (b.J * A₀ * b.J').map σ := by
  unfold galoisConjSum; simp only [map_ringEquiv_matrix_mul]

theorem galoisConjSum_one : galoisConjSum b (fun _ => 1) = 1 := by
  unfold galoisConjSum
  rw [← b.rat.2.2.2.2.2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_one, map_ringEquiv_matrix_mul]

theorem rational_matrix_of_fixed {n : ℕ} (Y : SquareMatrix n ℂ) (hY : ∀ τ : ℂ ≃+* ℂ, Y.map τ = Y) :
    ∃ frobY : SquareMatrix n ℚ, frobY.map (Rat.cast : ℚ → ℂ) = Y := by
  choose f hf using fun p r => rational_of_fixed_by_all_autos (Y p r) (fun τ => congrFun (congrFun (hY τ) p) r)
  exact ⟨Matrix.of f, by ext p r; exact hf p r⟩

variable (hε : ε ∈ lieCenter D.L ℂ)
include hε

theorem exists_rational_lift (A₀ : GL (Fin D.n) ℂ) (hA₀ : A₀ ∈ G D.L ℂ) (hF : entriesInField F A₀.1) : ∃ A, b.Upper A A₀.1 := by
  obtain ⟨a1, a2, c1, c2⟩ := homogeneous_commute_of_mem_group hA₀
  set kf : (ℂ ≃+* ℂ) → SquareMatrix D.n ℂ := fun σ => A₀.1.map σ with hkf
  set kf' : (ℂ ≃+* ℂ) → SquareMatrix D.n ℂ := fun σ => (A₀⁻¹ : GL (Fin D.n) ℂ).1.map σ with hRewrite18
  have hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c1 ε hε)
    simp only [map_ringEquiv_matrix_mul] at this
    exact this.symm
  have hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c2 ε hε)
    simp only [map_ringEquiv_matrix_mul] at this
    exact this.symm
  have hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ := fun σ _ =>
    map_intertwines_of_homogeneous (σ : ℂ →+* ℂ) a1
  have hY : ∀ τ : ℂ ≃+* ℂ, (galoisConjSum b kf).map τ = galoisConjSum b kf := fun τ => by
    rw [hkf, galoisConjSum_map_eq_sum]; exact galoisConjSum_map_invariant b _ (field_entries_conj_product b hF) τ
  obtain ⟨frobY, hFrobYMap⟩ := rational_matrix_of_fixed _ hY
  have hFrobYMapEq : frobY.map (Rat.castHom ℂ) = galoisConjSum b kf := hFrobYMap
  have hFrobMulInv : galoisConjSum b kf * galoisConjSum b kf' = 1 := by
    rw [galoisConjSum_mul b hε kf kf' hk']
    have e : (fun σ => kf σ * kf' σ) = fun _ => (1 : SquareMatrix D.n ℂ) := by
      funext σ
      rw [hkf, hRewrite18]
      simp only
      rw [← map_ringEquiv_matrix_mul, show (A₀ : SquareMatrix D.n ℂ) * (A₀⁻¹ : GL (Fin D.n) ℂ) = 1 from A₀.mul_inv]
      ext i j; simp [Matrix.one_apply]
    rw [e, galoisConjSum_one]
  have hFrobYDetUnit : IsUnit frobY.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congrArg Matrix.det hFrobMulInv
    have hd : (frobY.map (Rat.castHom ℂ)).det = (Rat.castHom ℂ) frobY.det := (RingHom.map_det (Rat.castHom ℂ) frobY).symm
    rw [Matrix.det_mul, Matrix.det_one, ← hFrobYMapEq, hd, h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have hFrobYSpec : PureShimura2.L.harm D₁.L frobY := homogeneous_of_map_intertwines (Rat.castHom ℂ) (fun y => by
    rw [hFrobYMapEq]; exact galoisConjSum_intertwines_ad b hε kf hk hH y)
  have hCenterCommutesFrobY : ∀ T ∈ lieCenter D₁.L ℚ, T * frobY = frobY * T := commute_lieCenter_of_map (Rat.castHom ℂ) (fun T hT => by
    rw [hFrobYMapEq]; exact galoisConjSum_commute_lieCenter b hε kf hT)
  refine ⟨Matrix.nonsingInvUnit frobY hFrobYDetUnit, mem_group_of_homogeneous_commute _ hFrobYSpec (PureShimura2.L.harm.inv2 hFrobYSpec (Matrix.mul_nonsing_inv frobY hFrobYDetUnit)) hCenterCommutesFrobY
    (fun T hT => ?_), ?_⟩
  · show T * frobY⁻¹ = frobY⁻¹ * T
    calc T * frobY⁻¹ = frobY⁻¹ * (frobY * T) * frobY⁻¹ := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hFrobYDetUnit, one_mul]
      _ = frobY⁻¹ * (T * frobY) * frobY⁻¹ := by rw [hCenterCommutesFrobY T   hT]
      _ = frobY⁻¹ * T := by rw [mul_assoc, mul_assoc,               Matrix.mul_nonsing_inv _ hFrobYDetUnit, mul_one]
  · show b.J' * frobY.map (Rat.cast : ℚ → ℂ) = A₀.1 * b.J'
    rw [hFrobYMap]
    obtain ⟨τ₀, -, ha, e⟩ := exists_jPrime_mul_galoisConjSum b hε kf hk (RingEquiv.refl ℂ)
    have e1 : b.J'.map (RingEquiv.refl ℂ) = b.J' := by ext; simp
    have e2 : kf τ₀ = A₀.1 := by ext i j; exact (ha _ (hF i j)).symm
    rw [e1, e2] at e
    exact e
end AlgebraicConjugates

theorem reduction_extension_holds : ResiduePowerLifting := by
  unfold ResiduePowerLifting ForAllLatticeBases
  intro D D₁ F ε q b hε
  exact ⟨fun K _ κ => exists_group_hom_ext b hε K κ, fun A₀ hA₀ hF => exists_rational_lift b hε A₀ hA₀ hF,
    fun σ k hk => exists_restricted_conj_element b hε σ k hk⟩

end PureShimura2.PadicLevelBounds
