import Mathlib
import AbelianVarieties.IsogenyEstimate.Multiplicity.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M.NoRiccatiSolution

open Matrix

noncomputable section

def RiccatiHasNoSolution : Prop :=
  ∀ (kap K : Type) [Field kap] [CharZero kap] [Field K] [Algebra kap K]
    (s : K) (dd : Derivation kap K K) (l : K), Setting s dd l →
    ∀ r : K, 2 * l * (l - 1) * dd r + dd l * (l ^ 2 - l + r ^ 2) ≠ 0

section Field

variable {kap K : Type*} [Field kap] [Field K] [Algebra kap K]

def br (n m : Fin 3 → K) : Fin 3 → K :=
  ![2 * (n 1 * m 0 - n 0 * m 1), n 2 * m 0 - n 0 * m 2, 2 * (n 2 * m 1 - n 1 * m 2)]

def detOfThreeColumns (n m p : Fin 3 → K) : K :=
  n 0 * (m 1 * p 2 - m 2 * p 1) - n 1 * (m 0 * p 2 - m 2 * p 0) + n 2 * (m 0 * p 1 - m 1 * p 0)

theorem derivation_two_eq_zero (dd : Derivation kap K K) : dd (2 : K) = 0 := by
  simpa using dd.map_natCast 2

theorem connection_apply (dd : Derivation kap K K) (l : K) (n : Fin 3 → K) :
    nab dd l n 0 = dd (n 0) - dd l * (2 * IsogenyEstimate.a l * n 1) ∧
    nab dd l n 1 = dd (n 1) - dd l * (-(1 / 2) * n 0 + IsogenyEstimate.a l * n 2) ∧
    nab dd l n 2 = dd (n 2) - dd l * (-(2 * (1 / 2)) * n 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [nab, BracketMatrixAtPoint, BracketMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem nab_br_leibniz (dd : Derivation kap K K) (l : K) (n m : Fin 3 → K) :
    nab dd l (br n m) = br (nab dd l n) m + br n (nab dd l m) := by
  obtain ⟨a0, a1, a2⟩ := connection_apply dd l (br n m)
  obtain ⟨n0, n1, n2⟩ := connection_apply dd l n
  obtain ⟨m0, m1, m2⟩ := connection_apply dd l m
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at a0 ⊢
    rw [a0]; simp only [br, Pi.add_apply, n0, n1, m0, m1]
    simp [Derivation.leibniz, derivation_two_eq_zero]; ring
  · simp only [Fin.mk_one, Fin.isValue] at a1 ⊢
    rw [a1]; simp only [br, Pi.add_apply, n0, n1, n2, m0, m1, m2]
    simp [Derivation.leibniz, derivation_two_eq_zero]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue] at a2 ⊢
    rw [a2]; simp only [br, Pi.add_apply, n1, n2, m1, m2]
    simp [Derivation.leibniz, derivation_two_eq_zero]; ring

theorem bracket_self_eq_zero (n : Fin 3 → K) : br n n = 0 := by
  funext i; fin_cases i <;> simp [br, mul_comm]

theorem br_br_eq_det3_smul (n m p : Fin 3 → K) : br (br n m) (br n p) = (-4 * detOfThreeColumns n m p) • n := by
  funext i; fin_cases i <;> simp [br, detOfThreeColumns] <;> ring

theorem exists_smul_of_bracket_eq_zero [CharZero K] {n m : Fin 3 → K} (hn : n ≠ 0) (h : br n m = 0) : ∃ β : K, m = β • n := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [br] at h0 h1 h2
  by_cases e0 : n 0 = 0
  · by_cases e1 : n 1 = 0
    · have e2 : n 2 ≠ 0 := by
        intro e2; apply hn; funext i; fin_cases i <;> simp [e0, e1, e2]
      refine ⟨m 2 / n 2, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
    · refine ⟨m 1 / n 1, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
  · refine ⟨m 0 / n 0, ?_⟩
    funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)

theorem det_nablaWronskian (dd : Derivation kap K K) (l : K) (n : Fin 3 → K) :
    (nablaWronskian dd l n).det = detOfThreeColumns n (nab dd l n) (nab dd l (nab dd l n)) := by
  simp [nablaWronskian, Matrix.det_fin_three, detOfThreeColumns]; ring

theorem exists_eigen [CharZero K] (dd : Derivation kap K K) (l : K) (n : Fin 3 → K) (hn : n ≠ 0)
    (hd : detOfThreeColumns n (nab dd l n) (nab dd l (nab dd l n)) = 0) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ ∃ β : K, nab dd l v = β • v := by
  by_cases hc : br n (nab dd l n) = 0
  · obtain ⟨β, hβ⟩ := exists_smul_of_bracket_eq_zero hn hc
    exact ⟨n, hn, β, hβ⟩
  · refine ⟨_, hc, ?_⟩
    apply exists_smul_of_bracket_eq_zero hc
    rw [nab_br_leibniz, bracket_self_eq_zero, zero_add, br_br_eq_det3_smul, hd]; simp

end Field

section Main

variable {kap K : Type*} [Field kap] [Field K] [Algebra kap K] [CharZero K]

theorem derivation_mul_mul (dd : Derivation kap K K) (x y z : K) :
    dd (x * y * z) = dd x * y * z + x * dd y * z + x * y * dd z := by
  simp [Derivation.leibniz]; ring

theorem derivation_inv_two_eq_zero (dd : Derivation kap K K) : dd ((2 : K)⁻¹) = 0 := by
  rw [Derivation.leibniz_inv, derivation_two_eq_zero]; simp

theorem eigen_coords (dd : Derivation kap K K) (l β : K) (v : Fin 3 → K)
    (hv : nab dd l v = β • v) :
    dd (v 0) = β * v 0 + dd l * (2 * IsogenyEstimate.a l * v 1) ∧
    dd (v 1) = β * v 1 + dd l * (-(2⁻¹) * v 0 + IsogenyEstimate.a l * v 2) ∧
    dd (v 2) = β * v 2 - dd l * v 1 := by
  obtain ⟨e0, e1, e2⟩ := connection_apply dd l v
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h0 - e0
  · linear_combination h1 - e1
  · linear_combination h2 - e2

theorem a_ne {l : K} (hl0 : l ≠ 0) (hl1 : l ≠ 1) : IsogenyEstimate.a l ≠ 0 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  simp [IsogenyEstimate.a, hl0, this]

theorem two_l_a {l : K} (hl0 : l ≠ 0) (hl1 : l ≠ 1) : 2 * l * (l - 1) * IsogenyEstimate.a l = 1 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  simp only [IsogenyEstimate.a]; field_simp

theorem eigen_e_ne (dd : Derivation kap K K) (l β : K) (v : Fin 3 → K) (hdl : dd l ≠ 0)
    (hl0 : l ≠ 0) (hl1 : l ≠ 1) (hv0 : v ≠ 0) (hv : nab dd l v = β • v) : v 0 ≠ 0 := by
  obtain ⟨h0, h1, _⟩ := eigen_coords dd l β v hv
  have ha := a_ne hl0 hl1
  intro e0
  rw [e0] at h0 h1
  simp only [map_zero, mul_zero, zero_add] at h0
  have e1 : v 1 = 0 := by
    rcases mul_eq_zero.mp h0.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  rw [e1] at h1
  simp only [map_zero, mul_zero, zero_add, neg_mul] at h1
  have e2 : v 2 = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  apply hv0; funext i; fin_cases i <;> simp [e0, e1, e2]

theorem derivation_discriminant_of_nab_eq_smul (dd : Derivation kap K K) (l β : K) (v : Fin 3 → K) (hv : nab dd l v = β • v) :
    dd (v 1 * v 1 - v 0 * v 2) = 2 * β * (v 1 * v 1 - v 0 * v 2) := by
  obtain ⟨h0, h1, h2⟩ := eigen_coords dd l β v hv
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, h0, h1, h2]; ring

theorem false_of_discriminant_ne_zero (hM2 : M2) (kap K : Type) [Field kap] [CharZero kap] [Field K]
    [Algebra kap K] (s : K) (dd : Derivation kap K K) (l : K) (hS : Setting s dd l) (β : K)
    (v : Fin 3 → K) (hv0 : v ≠ 0) (hv : nab dd l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 ≠ 0) : False := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap kap K).injective
  obtain ⟨htr, hfin, hdl, hl0, hl1⟩ := hS
  have he := eigen_e_ne dd l β v hdl hl0 hl1 hv0 hv
  obtain ⟨h0, h1, h2⟩ := eigen_coords dd l β v hv
  set qi := (v 1 * v 1 - v 0 * v 2)⁻¹ with hqi
  have dqi : dd qi = -2 * β * qi := by
    rw [hqi, Derivation.leibniz_inv, derivation_discriminant_of_nab_eq_smul dd l β v hv, smul_eq_mul]
    field_simp
  set w : Fin 3 → K := ![-(v 2) * 2⁻¹, v 1, -(v 0) * 2⁻¹] with hw
  let Ψ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => v i * w j * qi
  have hΨ : Ψ.map dd = dd l • (BracketMatrixAtPoint l * Ψ) - dd l • (Ψ * BracketMatrixAtPoint l) := by
    have hΨe : ∀ i j, Ψ i j = v i * w j * qi := fun _ _ => rfl
    have hw0 : w 0 = -(v 2) * 2⁻¹ := rfl
    have hw1 : w 1 = v 1 := rfl
    have hw2 : w 2 = -(v 0) * 2⁻¹ := rfl
    ext i j
    rw [Matrix.map_apply, hΨe]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, hΨe,
      smul_eq_mul, derivation_mul_mul]
    fin_cases i <;> fin_cases j <;>
      simp [BracketMatrixAtPoint, BracketMatrix, hw0, hw1, hw2, Derivation.leibniz, derivation_inv_two_eq_zero, h0, h1, h2, dqi] <;> ring
  have := hM2 kap K s dd l l ⟨htr, hfin, hdl, hl0, hl1⟩ hl0 hl1 Ψ hΨ
  have e : Ψ 0 2 = v 0 * (-(v 0) * 2⁻¹) * qi := rfl
  rw [e] at this
  have hqi0 : qi ≠ 0 := inv_ne_zero hq
  simp [he, hqi0] at this

theorem riccati_of_discriminant_eq_zero (dd : Derivation kap K K) (l β : K) (v : Fin 3 → K)
    (hdl : dd l ≠ 0) (hl0 : l ≠ 0) (hl1 : l ≠ 1) (hv0 : v ≠ 0) (hv : nab dd l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 = 0) :
    2 * l * (l - 1) * dd (v 1 / v 0) + dd l * (l ^ 2 - l + (v 1 / v 0) ^ 2) = 0 := by
  have he := eigen_e_ne dd l β v hdl hl0 hl1 hv0 hv
  obtain ⟨h0, h1, _⟩ := eigen_coords dd l β v hv
  have ha1 := two_l_a (K := K) hl0 hl1
  set r := v 1 / v 0 with hr0
  have hr2 : r * v 0 = v 1 := by rw [hr0]; field_simp
  have hr : dd r * v 0 ^ 2 = v 0 * dd (v 1) - v 1 * dd (v 0) := by
    rw [hr0, Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have key : (2 * l * (l - 1) * dd r + dd l * (l ^ 2 - l + r ^ 2)) * v 0 ^ 2 = 0 := by
    linear_combination 2 * l * (l - 1) * hr + dd l * (r * v 0 + v 1) * hr2
      + 2 * l * (l - 1) * v 0 * h1 - 2 * l * (l - 1) * v 1 * h0 - dd l * hq
      + dd l * (v 0 * v 2 - 2 * v 1 ^ 2) * ha1
  rcases mul_eq_zero.mp key with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) he

theorem m3_of (hM2 : M2) (hR : RiccatiHasNoSolution) : M3 := by
  intro kap K _ _ _ _ s dd l hS n hn hdet
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap kap K).injective
  rw [det_nablaWronskian] at hdet
  obtain ⟨v, hv0, β, hv⟩ := exists_eigen dd l n hn hdet
  by_cases hq : v 1 * v 1 - v 0 * v 2 = 0
  · obtain ⟨htr, hfin, hdl, hl0, hl1⟩ := hS
    exact hR kap K s dd l ⟨htr, hfin, hdl, hl0, hl1⟩ (v 1 / v 0)
      (riccati_of_discriminant_eq_zero dd l β v hdl hl0 hl1 hv0 hv hq)
  · exact false_of_discriminant_ne_zero hM2 kap K s dd l hS β v hv0 hv hq

end Main

end

end IsogenyEstimate.M.NoRiccatiSolution
