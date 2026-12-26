/- Reading edition
Develops cancellation of natural scalars, matrix identities such as A·B = δ·1 implying B·A
= δ·1, block diagonal sums of lattice data, and an equivalence relation preserved under
sums.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.MatrixLatticeBasics
open Matrix
open Fintype (card)

def natSmulCancels (R : Type) [Ring R] : Prop := ∀ (δ : ℕ) (x y : R), 0 < δ → δ • x = δ • y → x = y

theorem real_natSmulCancels : natSmulCancels ℝ := fun δ x y hδ h => by
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hδ.ne') h

theorem base_natSmulCancels (hDataZ : ProfiniteIntegerLaws) : natSmulCancels ProfiniteIntegers := fun δ x y hδ h => by
  refine sub_eq_zero.mp (hDataZ.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [smul_sub, natCast_zsmul, natCast_zsmul, h, sub_self]

section alg
variable {κ ι : Type} {R : Type} [Ring R]

theorem matrix_eq_of_nsmul_eq (hR : natSmulCancels R) {X Y : Matrix κ ι R} {δ : ℕ} (hδ : 0 < δ) (h : δ • X = δ • Y) : X = Y := by
  ext i j; exact hR δ _ _ hδ (by simpa using congrFun (congrFun h i) j)

theorem intMap_nsmul (δ : ℕ) (a : Matrix κ ι ℤ) : intMatrixCast4 R (δ • a) = δ • intMatrixCast4 R a := by ext; simp

theorem intMatrixCast_one6 [DecidableEq ι] : intMatrixCast4 R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, one_apply]

theorem intMap_transpose (a : Matrix κ ι ℤ) : intMatrixCast4 R aᵀ = (intMatrixCast4 R a)ᵀ := rfl

theorem intMap_mul_eq_nsmul_one [Fintype κ] [DecidableEq ι] {a : Matrix ι κ ℤ} {T : Matrix κ ι ℤ} {δ : ℕ} (h : a * T = δ • 1) :
    intMatrixCast4 R a * intMatrixCast4 R T = δ • 1 := by rw [← int_matrix_cast_mul, h, intMap_nsmul, intMatrixCast_one6]

variable [Fintype ι] [Fintype κ]

theorem inverse_intertwines_of_intertwines (hR : natSmulCancels R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (h2 : A * A' = δ • 1)
    (hc : A * J = J' * A) : A' * J' = J * A' := by
  refine matrix_eq_of_nsmul_eq hR hδ ?_
  calc δ • (A' * J') = A' * J' * (A * A') := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
    _ = A' * (A * J) * A' := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = δ • (J * A') := by rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

theorem sq_neg_one_of_intertwines (hR : natSmulCancels R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (hc : A * J = J' * A) (hIndexJ : J' * J' = -1) :
    J * J = -1 := by
  refine matrix_eq_of_nsmul_eq hR hδ ?_
  calc δ • (J * J) = A' * (A * J) * J := by
        rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = A' * (J' * J') * A := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, hc]; simp only [Matrix.mul_assoc]
    _ = δ • (-1) := by rw [hIndexJ, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, h1, smul_neg]

theorem mul_intertwines_of_intertwines {μ : Type} [Fintype μ] {A : Matrix κ ι R} {B : Matrix ι μ R} {J₁ : Matrix μ μ R}
    {J : Matrix ι ι R} {J' : Matrix κ κ R} (hB : B * J₁ = J * B) (hA : A * J = J' * A) :
    A * B * J₁ = J' * (A * B) := by
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

end alg

section int
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem comm_of_mul_eq_nsmul_one {A B : Matrix ι ι ℤ} {δ : ℕ} (hδ : 0 < δ) (h : A * B = δ • 1) : B * A = δ • 1 := by
  have hd : A.det ≠ 0 := by
    intro h0
    have := congrArg det h
    rw [det_mul, h0, zero_mul, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (by exact_mod_cast hδ.ne') this.symm
  have e1 : A.det • (B * A) = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
    calc A.det • (B * A) = (A.adjugate * A) * (B * A) := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = A.adjugate * (A * B) * A := by simp only [Matrix.mul_assoc]
      _ = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
          rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, adjugate_mul, smul_comm]
  ext i j
  exact mul_left_cancel₀ hd (by simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun e1 i) j)

theorem comm_of_mul_eq_nsmul_one_rect (hc : card ι = card κ) {T : Matrix κ ι ℤ} {a : Matrix ι κ ℤ} {δ : ℕ} (hδ : 0 < δ)
    (h : a * T = δ • 1) : T * a = δ • 1 := by
  let e := Fintype.equivOfCardEq hc
  have h1 : a.submatrix id e * T.submatrix e id = δ • 1 := by
    rw [submatrix_mul_equiv, h, submatrix_id_id]
  have h2 := comm_of_mul_eq_nsmul_one hδ h1
  rw [← submatrix_mul T a e id e Function.bijective_id] at h2
  ext i j
  have := congrFun (congrFun h2 (e.symm i)) (e.symm j)
  simpa [one_apply] using this

end int

section blocks
variable {ι κ : Type}

theorem intCast_fromBlocks2 {R : Type} [Ring R] (A : Matrix ι ι ℤ) (D : Matrix κ κ ℤ) :
    intMatrixCast4 R (fromBlocks A 0 0 D) = fromBlocks (intMatrixCast4 R A) 0 0 (intMatrixCast4 R D) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

theorem posDef_fromBlocks_diag [Fintype ι] [Fintype κ] {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hD.1) fun x hx => ?_
  have key : star x ⬝ᵥ (fromBlocks A 0 0 D *ᵥ x) = star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
      star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    simp [dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec]
  rw [key]
  by_cases ha : x ∘ Sum.inl = 0
  · have hb : x ∘ Sum.inr ≠ 0 := fun hb => hx (by
      funext i; rcases i with i | i
      exacts [congrFun ha i, congrFun hb i])
    rw [ha]; simpa using hD.dotProduct_mulVec_pos hb
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos ha) (hD.posSemidef.dotProduct_mulVec_nonneg _)

end blocks

section sys
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem mem_hom_iff3 {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ intMatrixCast4 ℝ a * L.j = L'.j * intMatrixCast4 ℝ a ∧ ∀ s ∈ Δ, intMatrixCast4 ProfiniteIntegers a * L.ρ s = L'.ρ s * intMatrixCast4 ProfiniteIntegers a :=
  Iff.rfl

theorem sum_complex_eq_fromBlocks (L : LatticeRepresentationData Γ ι) (L' : LatticeRepresentationData Γ κ) : (L.sum2 L').j = fromBlocks L.j 0 0 L'.j := rfl
theorem sum_rho_eq_fromBlocks (L : LatticeRepresentationData Γ ι) (L' : LatticeRepresentationData Γ κ) (s : Γ) : (L.sum2 L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl

theorem hom_isSaturated (hDataZ : ProfiniteIntegerLaws) (L : LatticeRepresentationData Γ ι) (L' : LatticeRepresentationData Γ κ) (Δ : Subgroup Γ) : IsSaturated2 (Hom L L' Δ) := by
  unfold IsSaturated2
  intro m a hm ha
  rw [mem_hom_iff3] at ha ⊢
  simp only [intMap_nsmul, Matrix.smul_mul, Matrix.mul_smul] at ha
  exact ⟨matrix_eq_of_nsmul_eq real_natSmulCancels hm ha.1, fun s hs => matrix_eq_of_nsmul_eq (base_natSmulCancels hDataZ) hm (ha.2 s hs)⟩

theorem related_refl (L : LatticeRepresentationData Γ ι) : IsometricMatch L L := by
  unfold IsometricMatch HasScaledLeftInverse
  exact ⟨rfl, 1, mem_hom_iff3.2 ⟨by rw [intMatrixCast_one6, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [intMatrixCast_one6, Matrix.one_mul, Matrix.mul_one]⟩, 1, one_pos, 1, by simp⟩

theorem related_symm (hDataZ : ProfiniteIntegerLaws) {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} (h : IsometricMatch L L') : IsometricMatch L' L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  have hb := comm_of_mul_eq_nsmul_one_rect hc hδ ha
  rw [mem_hom_iff3] at hT
  unfold IsometricMatch HasScaledLeftInverse
  exact ⟨hc.symm, a, mem_hom_iff3.2 ⟨inverse_intertwines_of_intertwines real_natSmulCancels hδ (intMap_mul_eq_nsmul_one ha) (intMap_mul_eq_nsmul_one hb) hT.1,
    fun s _ => inverse_intertwines_of_intertwines (base_natSmulCancels hDataZ) hδ (intMap_mul_eq_nsmul_one ha) (intMap_mul_eq_nsmul_one hb) (hT.2 s (Subgroup.mem_top s))⟩,
    δ, hδ, T, hb⟩

theorem related_trans {L₁ L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} (h₁ : IsometricMatch L₁ L) (h : IsometricMatch L L') : IsometricMatch L₁ L' := by
  obtain ⟨_, T₁, hT₁, δ₁, hδ₁, a₁, ha₁⟩ := h₁
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  rw [mem_hom_iff3] at hT₁ hT
  unfold IsometricMatch HasScaledLeftInverse
  refine ⟨hc, T * T₁, mem_hom_iff3.2 ⟨?_, fun s hs => ?_⟩, δ * δ₁, Nat.mul_pos hδ hδ₁, a₁ * a, ?_⟩
  · rw [int_matrix_cast_mul]; exact mul_intertwines_of_intertwines hT₁.1 hT.1
  · rw [int_matrix_cast_mul]; exact mul_intertwines_of_intertwines (hT₁.2 s hs) (hT.2 s hs)
  · calc a₁ * a * (T * T₁) = a₁ * (a * T) * T₁ := by simp only [Matrix.mul_assoc]
      _ = (δ * δ₁) • 1 := by
        rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ha₁, mul_smul]

theorem property_of_related {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} (h : IsometricMatch L L') (χ : Γ → ProfiniteIntegers) (hp : ArithmeticCompatibleForms χ L') :
    ArithmeticCompatibleForms χ L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨E', hj, ⟨hSkew, hPosDef⟩, hSymplectic⟩ := hp
  rw [mem_hom_iff3] at hT
  unfold ArithmeticCompatibleForms IsPolarizationForm2 IsPositiveAlternatingForm
  refine ⟨Tᵀ * E' * T, sq_neg_one_of_intertwines real_natSmulCancels hδ (intMap_mul_eq_nsmul_one ha) hT.1 hj, ⟨?_, ?_⟩, fun s => ?_⟩
  · simp [transpose_mul, hSkew, Matrix.mul_assoc]
  · have hj2 : L.jᵀ * (intMatrixCast4 ℝ T)ᵀ = (intMatrixCast4 ℝ T)ᵀ * L'.jᵀ := by
      rw [← transpose_mul, ← transpose_mul, hT.1]
    have e : L.jᵀ * intMatrixCast4 ℝ (Tᵀ * E' * T) = (intMatrixCast4 ℝ T)ᴴ * (L'.jᵀ * intMatrixCast4 ℝ E') * intMatrixCast4 ℝ T := by
      calc L.jᵀ * intMatrixCast4 ℝ (Tᵀ * E' * T) = L.jᵀ * (intMatrixCast4 ℝ T)ᵀ * intMatrixCast4 ℝ E' * intMatrixCast4 ℝ T := by
            rw [int_matrix_cast_mul, int_matrix_cast_mul, intMap_transpose]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hj2, conjTranspose_eq_transpose_of_trivial]; simp only [Matrix.mul_assoc]
    have inj : Function.Injective (intMatrixCast4 ℝ T).mulVec := by
      intro v w hvw
      have := congrArg (intMatrixCast4 ℝ a *ᵥ ·) hvw
      simp only [mulVec_mulVec, intMap_mul_eq_nsmul_one ha, smul_mulVec, one_mulVec] at this
      exact funext fun i => real_natSmulCancels δ _ _ hδ (by simpa using congrFun this i)
    rw [e]; exact hPosDef.conjTranspose_mul_mul_same inj
  · have h1 := hT.2 s (Subgroup.mem_top s)
    have h2 : (L.ρ s)ᵀ * (intMatrixCast4 ProfiniteIntegers T)ᵀ = (intMatrixCast4 ProfiniteIntegers T)ᵀ * (L'.ρ s)ᵀ := by
      rw [← transpose_mul, ← transpose_mul, h1]
    calc (L.ρ s)ᵀ * intMatrixCast4 ProfiniteIntegers (Tᵀ * E' * T) * L.ρ s
        = (L.ρ s)ᵀ * (intMatrixCast4 ProfiniteIntegers T)ᵀ * intMatrixCast4 ProfiniteIntegers E' * (intMatrixCast4 ProfiniteIntegers T * L.ρ s) := by
          rw [int_matrix_cast_mul, int_matrix_cast_mul, intMap_transpose]; simp only [Matrix.mul_assoc]
      _ = (intMatrixCast4 ProfiniteIntegers T)ᵀ * ((L'.ρ s)ᵀ * intMatrixCast4 ProfiniteIntegers E' * L'.ρ s) * intMatrixCast4 ProfiniteIntegers T := by
          rw [h2, h1]; simp only [Matrix.mul_assoc]
      _ = χ s • intMatrixCast4 ProfiniteIntegers (Tᵀ * E' * T) := by
          rw [hSymplectic s, Matrix.mul_smul, Matrix.smul_mul, int_matrix_cast_mul, int_matrix_cast_mul, intMap_transpose]

theorem sum_related_of_related {L L₁ : LatticeRepresentationData Γ ι} {L' L₁' : LatticeRepresentationData Γ κ} (h : IsometricMatch L₁ L) (h' : IsometricMatch L₁' L') :
    IsometricMatch (L₁.sum2 L₁') (L.sum2 L') := by
  obtain ⟨_, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨_, T', hT', δ', hDelta, a', ha'⟩ := h'
  rw [mem_hom_iff3] at hT hT'
  unfold IsometricMatch HasScaledLeftInverse
  refine ⟨rfl, fromBlocks T 0 0 T', mem_hom_iff3.2 ⟨?_, fun s hs => ?_⟩, δ * δ', Nat.mul_pos hδ hDelta,
    fromBlocks (δ' • a) 0 0 (δ • a'), ?_⟩
  · rw [intCast_fromBlocks2, sum_complex_eq_fromBlocks, sum_complex_eq_fromBlocks, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.1, hT'.1]
  · rw [intCast_fromBlocks2, sum_rho_eq_fromBlocks, sum_rho_eq_fromBlocks, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.2 s hs, hT'.2 s hs]
  · have e1 : δ' • a * T = (δ * δ') • (1 : Matrix ι ι ℤ) := by
      rw [Matrix.smul_mul, ha, smul_smul, Nat.mul_comm]
    have e2 : δ • a' * T' = (δ * δ') • (1 : Matrix κ κ ℤ) := by rw [Matrix.smul_mul, ha', smul_smul]
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, e1, e2]
    rw [← fromBlocks_one, fromBlocks_smul]; simp only [smul_zero]

theorem sum_condition_fromBlocks {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} (χ : Γ → ProfiniteIntegers) (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ)
    (h : IsPolarizationForm2 χ L E) (h' : IsPolarizationForm2 χ L' E') : IsPolarizationForm2 χ (L.sum2 L') (fromBlocks E 0 0 E') := by
  obtain ⟨hj, ⟨hLower36, hUpper41⟩, hTail23⟩ := h
  obtain ⟨hj', ⟨hPairing, hPosDefPrime⟩, hRest8⟩ := h'
  unfold IsPolarizationForm2 IsPositiveAlternatingForm
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [sum_complex_eq_fromBlocks, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [hj, hj']
  · rw [fromBlocks_transpose, hLower36, hPairing, fromBlocks_neg]; simp
  · have e : (fromBlocks L.j 0 0 L'.j)ᵀ * (fromBlocks E 0 0 E').map (Int.cast : ℤ → ℝ) =
        fromBlocks (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) 0 0 (L'.jᵀ * E'.map (Int.cast : ℤ → ℝ)) := by
      rw [fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]; simp
    rw [sum_complex_eq_fromBlocks, e]; exact posDef_fromBlocks_diag hUpper41 hPosDefPrime
  · rw [sum_rho_eq_fromBlocks, intCast_fromBlocks2, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp [hTail23 s, hRest8 s]

end sys
end TorsionPoints2.P.MatrixLatticeBasics

open TorsionPoints2.P.MatrixLatticeBasics in
theorem TorsionPoints2.P.base_consequence_proof (hTorsion19 : TorsionPoints2.ProfiniteIntegerLaws) : TorsionPoints2.HomSaturationAndIsometricMatchLaws := by
  unfold TorsionPoints2.HomSaturationAndIsometricMatchLaws TorsionPoints2.ForallSchemePairs
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨fun Δ => hom_isSaturated hTorsion19 L L' Δ, related_refl L,
    fun h => ⟨related_symm hTorsion19 h, fun L₁ h₁ => related_trans h₁ h, fun χ hp => property_of_related h χ hp⟩,
    fun L₁ L₁' h₁ h₁' => sum_related_of_related h₁ h₁', fun χ E E' hE hEPrime => sum_condition_fromBlocks χ E E' hE hEPrime⟩
