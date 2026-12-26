/- Reading edition
Constructs integral matrices whose products in both orders equal n times the identity and
whose image describes the integral preimage of a stable subgroup modulo n.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses
import P.PureShimura.I.IntegralRationalMatrices

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.StableLatticeFactorization
open Matrix

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem int_matrix_cast_nsmul_one (R : Type) [Ring R] (N : ℕ) : intMatrixCast4 R (N • (1 : Matrix ι ι ℤ)) = N • (1 : Matrix ι ι R) := by
  ext i j; simp only [intMatrixCast4, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem eq_of_nsmul_eq (hDataZ : ProfiniteIntegerLaws) (n : ℕ+) {κ : Type} {A B : Matrix κ ι ProfiniteIntegers} (h : (n : ℕ) • A = (n : ℕ) • B) : A = B := by
  refine Matrix.ext fun i j => ?_
  have h1 := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply] at h1
  have h2 : ((n : ℕ) : ℤ) • (A i j - B i j) = 0 := by
    rw [smul_sub, natCast_zsmul, natCast_zsmul, h1, sub_self]
  exact sub_eq_zero.1 (hDataZ.2.1 _ _ (by exact_mod_cast n.ne_zero) h2)

theorem card_le_of_mul_eq_smul_one (N : ℕ) (hPos13 : 0 < N) {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (P : Matrix a b ℤ) (Q : Matrix b a ℤ) (hPQ : P * Q = N • 1) : Fintype.card a ≤ Fintype.card b := by
  have hu : IsUnit (P.map (Int.castRingHom ℚ) * Q.map (Int.castRingHom ℚ)) := by
    rw [← Matrix.map_mul, hPQ, Matrix.isUnit_iff_isUnit_det]
    have e : (N • (1 : Matrix a a ℤ)).map (Int.castRingHom ℚ) = (N : ℚ) • (1 : Matrix a a ℚ) := by
      ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [e, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (isUnit_iff_ne_zero.2 (by exact_mod_cast hPos13.ne')).pow _
  calc Fintype.card a = _ := (Matrix.rank_of_isUnit _ hu).symm
    _ ≤ (P.map (Int.castRingHom ℚ)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card b := Matrix.rank_le_card_width _

theorem exists_lattice_matrix_factorization (O : Submodule ℤ (ι → ℤ)) (N : ℕ) (hPos13 : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ T T' : Matrix ι ι ℤ, T * T' = N • 1 ∧ T' * T = N • 1 ∧ ∀ x, x ∈ O ↔ ∃ y, T *ᵥ y = x := by
  obtain ⟨r, B, C, hBC, hCB, hm⟩ := PureShimura2.HasPermutationExpansion.localShiftPoint O N h
  have hr : Fintype.card ι = r :=
    le_antisymm ((card_le_of_mul_eq_smul_one N hPos13 B C hBC).trans (by simp)) (by simpa using card_le_of_mul_eq_smul_one N hPos13 C B hCB)
  let e : ι ≃ Fin r := Fintype.equivFinOfCardEq hr
  have hSubmatrixMulVec : ∀ y, B.submatrix id e *ᵥ y = B *ᵥ (y ∘ e.symm) := fun y => by
    rw [Matrix.submatrix_mulVec_equiv]; rfl
  refine ⟨B.submatrix id e, C.submatrix e id, ?_, ?_, fun x => ?_⟩
  · rw [Matrix.submatrix_mul_equiv, hBC, Matrix.submatrix_id_id]
  · have : C.submatrix e id * B.submatrix id e = (C * B).submatrix e e := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl ι) _]; rfl
    rw [this, hCB]; ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  · rw [hm]; constructor
    · rintro ⟨y, rfl⟩; exact ⟨y ∘ e, by rw [hSubmatrixMulVec]; congr 1; ext k; simp⟩
    · rintro ⟨y, rfl⟩; exact ⟨_, (hSubmatrixMulVec y).symm⟩
end

section
variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem exists_lattice_of_stable_subgroup (hDataZ : ProfiniteIntegerLaws) (L : LatticeRepresentationData Γ ι) (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (hS : Stab L n H) :
    ∃ L₁ : LatticeRepresentationData Γ ι, ∃ T ∈ Hom L₁ L ⊤, ∃ T' ∈ Hom L L₁ ⊤, T' * T = (n : ℕ) • 1 ∧ T * T' = (n : ℕ) • 1 ∧
      ∀ m : ι → ℤ, (fun i => (m i : ZMod n)) ∈ H ↔ ∃ q, m = T *ᵥ q := by
  have : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let f : (ι → ℤ) →+ (ι → ZMod n) :=
    { toFun := fun m i => (m i : ZMod n), map_zero' := by ext; simp, map_add' := fun a b => by ext; simp }
  let O : Submodule ℤ (ι → ℤ) := (H.comap f).toIntSubmodule
  have hO : ∀ m, m ∈ O ↔ (fun i => (m i : ZMod n)) ∈ H := fun m => Iff.rfl
  have hN : ∀ x, (n : ℕ) • x ∈ O := fun x => by
    rw [hO]; convert H.zero_mem using 1; ext i; simp
  obtain ⟨T, T', h1, h2, hm⟩ := exists_lattice_matrix_factorization O n n.pos hN
  let φ : ProfiniteIntegers →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegers.subtype
  have hrd : ∀ (M : Matrix ι ι ProfiniteIntegers), reduceMod4 n M = M.map φ := fun M => rfl
  have hz : ∀ A : Matrix ι ι ℤ, (intMatrixCast4 ProfiniteIntegers A).map φ = A.map (Int.cast : ℤ → ZMod n) := fun A => by
    ext a b; exact map_intCast φ _
  have hk : ∀ s i k, ((intMatrixCast4 ProfiniteIntegers T' * L.ρ s * intMatrixCast4 ProfiniteIntegers T) i k).1 n = 0 := by
    intro s i k
    have hp : (fun j => ((T j k : ℤ) : ZMod n)) ∈ H :=
      (hO (fun j => T j k)).1 ((hm _).2 ⟨Pi.single k 1, by ext j; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    have hq := hS s _ hp
    obtain ⟨w, hw⟩ : ∃ w, w = reduceMod4 n (L.ρ s) *ᵥ (fun j => ((T j k : ℤ) : ZMod n)) := ⟨_, rfl⟩
    rw [← hw] at hq
    let m : ι → ℤ := fun j => ((w j).val : ℤ)
    have hmw : (fun j => ((m j : ℤ) : ZMod n)) = w := by ext j; simp [m]
    obtain ⟨q, hq'⟩ := (hm m).1 ((hO m).2 (by rw [hmw]; exact hq))
    have e1 : T' *ᵥ m = (n : ℕ) • q := by
      rw [← hq', Matrix.mulVec_mulVec, h2]
      simp
    have h3 : reduceMod4 n (intMatrixCast4 ProfiniteIntegers T' * L.ρ s * intMatrixCast4 ProfiniteIntegers T) =
        T'.map (Int.cast : ℤ → ZMod n) * reduceMod4 n (L.ρ s) * T.map (Int.cast : ℤ → ZMod n) := by
      simp only [hrd, Matrix.map_mul, hz]
    have hx : ((intMatrixCast4 ProfiniteIntegers T' * L.ρ s * intMatrixCast4 ProfiniteIntegers T) i k).1 n = ((T'.map (Int.cast : ℤ → ZMod n)) *ᵥ w) i := by
      rw [hw, Matrix.mulVec_mulVec]; exact congrFun (congrFun h3 i) k
    have e2 : ((T'.map (Int.cast : ℤ → ZMod n)) *ᵥ w) i = (((T' *ᵥ m) i : ℤ) : ZMod n) := by
      rw [← hmw]; simp [mulVec, dotProduct]
    rw [hx, e2, e1]; simp
  have hEntryDvd : ∀ s i k, ∃ y : ProfiniteIntegers, (intMatrixCast4 ProfiniteIntegers T' * L.ρ s * intMatrixCast4 ProfiniteIntegers T) i k = (n : ℕ) • y := fun s i k =>
    (hDataZ.2.2.1 n _).1 (hk s i k)
  choose Y hY using hEntryDvd
  have hP : ∀ s, (n : ℕ) • Matrix.of (Y s) = intMatrixCast4 ProfiniteIntegers T' * L.ρ s * intMatrixCast4 ProfiniteIntegers T := fun s =>
    Matrix.ext fun i k => (hY s i k).symm
  have hMulEqSmul : intMatrixCast4 ProfiniteIntegers T * intMatrixCast4 ProfiniteIntegers T' = (n : ℕ) • 1 := by rw [← int_matrix_cast_mul, h1, int_matrix_cast_nsmul_one]
  have hMulEqSmulRev : intMatrixCast4 ProfiniteIntegers T' * intMatrixCast4 ProfiniteIntegers T = (n : ℕ) • 1 := by rw [← int_matrix_cast_mul, h2, int_matrix_cast_nsmul_one]
  have hMatMulReal : intMatrixCast4 ℝ T * intMatrixCast4 ℝ T' = (n : ℕ) • 1 := by rw [← int_matrix_cast_mul, h1, int_matrix_cast_nsmul_one]
  have hr : ∀ M : Matrix ι ι ℝ, (1 / (n : ℝ)) • ((n : ℕ) • M) = M := fun M => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by exact_mod_cast n.ne_zero), one_smul]
  let ρ₁ : Γ →* Matrix ι ι ProfiniteIntegers :=
    { toFun := fun s => Matrix.of (Y s)
      map_one' := eq_of_nsmul_eq hDataZ n (by rw [hP, map_one, Matrix.mul_one, hMulEqSmulRev])
      map_mul' := fun s t => eq_of_nsmul_eq hDataZ n (eq_of_nsmul_eq hDataZ n (by
        have e : (n : ℕ) • ((n : ℕ) • (Matrix.of (Y s) * Matrix.of (Y t))) =
            ((n : ℕ) • Matrix.of (Y s)) * ((n : ℕ) • Matrix.of (Y t)) := by rw [smul_mul_assoc, mul_smul_comm]
        rw [e, hP, hP, hP, map_mul,
          show intMatrixCast4 ProfiniteIntegers T' * L.ρ s * intMatrixCast4 ProfiniteIntegers T * (intMatrixCast4 ProfiniteIntegers T' * L.ρ t * intMatrixCast4 ProfiniteIntegers T) =
            intMatrixCast4 ProfiniteIntegers T' * L.ρ s * (intMatrixCast4 ProfiniteIntegers T * intMatrixCast4 ProfiniteIntegers T') * L.ρ t * intMatrixCast4 ProfiniteIntegers T by simp only [Matrix.mul_assoc], hMulEqSmul]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc])) }
  obtain ⟨L₁, hConjJ, hQ⟩ : ∃ L₁ : LatticeRepresentationData Γ ι, L₁.j = (1 / (n : ℝ)) • (intMatrixCast4 ℝ T' * L.j * intMatrixCast4 ℝ T) ∧
      ∀ s, (n : ℕ) • L₁.ρ s = intMatrixCast4 ProfiniteIntegers T' * L.ρ s * intMatrixCast4 ProfiniteIntegers T := ⟨⟨_, ρ₁⟩, rfl, hP⟩
  refine ⟨L₁, T, ⟨?_, fun s _ => ?_⟩, T', ⟨?_, fun s _ => ?_⟩, h2, h1, fun m => ?_⟩
  · rw [hConjJ, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMatMulReal, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, hr]
  · exact eq_of_nsmul_eq hDataZ n (by rw [← Matrix.mul_smul, hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMulEqSmul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul])
  · rw [hConjJ, Matrix.smul_mul, Matrix.mul_assoc, hMatMulReal, Matrix.mul_smul, Matrix.mul_one, hr]
  · exact (eq_of_nsmul_eq hDataZ n (by rw [← Matrix.smul_mul, hQ, Matrix.mul_assoc, hMulEqSmul, Matrix.mul_smul, Matrix.mul_one])).symm
  · exact (hO m).symm.trans ((hm m).trans ⟨fun ⟨q, hq⟩ => ⟨q, hq.symm⟩, fun ⟨q, hq⟩ => ⟨q, hq.symm⟩⟩)
end

end TorsionPoints2.P.StableLatticeFactorization

theorem TorsionPoints2.P.shared_intermediate_of_base (hProfinite : TorsionPoints2.ProfiniteIntegerLaws) : TorsionPoints2.StableSublatticeRealization := fun _ _ _ _ _ L n H hS => TorsionPoints2.P.StableLatticeFactorization.exists_lattice_of_stable_subgroup hProfinite L n H hS
