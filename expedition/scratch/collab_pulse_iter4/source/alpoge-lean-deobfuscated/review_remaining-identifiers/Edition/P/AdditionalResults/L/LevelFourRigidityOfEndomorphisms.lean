/- Reading edition
Uses a positive conjugation invariant trace pairing to show that representation elements
congruent to the identity modulo four act trivially by conjugation on integral
endomorphisms.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.LevelFourRigidity
open Matrix
open Fintype (card)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section form
variable {R : Type} [CommRing R]
def adjugateTracePairing (E a b : Matrix ι ι R) : R := E.det * (a * E.adjugate * bᵀ * E).trace
theorem pairing_add_nsmul_left (E x y z : Matrix ι ι R) (n : ℕ) : adjugateTracePairing E (x + n • y) z = adjugateTracePairing E x z + n * adjugateTracePairing E y z := by
  simp only [adjugateTracePairing, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem pairing_add_nsmul_right (E x y z : Matrix ι ι R) (n : ℕ) : adjugateTracePairing E z (x + n • y) = adjugateTracePairing E z x + n * adjugateTracePairing E z y := by
  simp only [adjugateTracePairing, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem intCast_trace (a : Matrix ι ι ℤ) : ((a.trace : ℤ) : R) = (intMatrixCast4 R a).trace := AddMonoidHom.map_trace (Int.castRingHom R) a
theorem int_cast_adjugate_trace_pairing (E a b : Matrix ι ι ℤ) : ((adjugateTracePairing E a b : ℤ) : R) = adjugateTracePairing (intMatrixCast4 R E) (intMatrixCast4 R a) (intMatrixCast4 R b) := by
  have e : intMatrixCast4 R E.adjugate = (intMatrixCast4 R E).adjugate := (Int.castRingHom R).map_adjugate E
  have d : ((E.det : ℤ) : R) = (intMatrixCast4 R E).det := (Int.castRingHom R).map_det E
  rw [adjugateTracePairing, Int.cast_mul, d, intCast_trace, int_matrix_cast_mul, int_matrix_cast_mul, int_matrix_cast_mul, e]
  rfl
theorem pairing_similitude_conj {E ρ ρ' : Matrix ι ι R} {χ : R} (h1 : ρ' * ρ = 1) (h2 : ρ * ρ' = 1) (hE : ρᵀ * E * ρ = χ • E) (a b : Matrix ι ι R) :
    adjugateTracePairing E (ρ * a * ρ') (ρ * b * ρ') = adjugateTracePairing E a b := by
  have t : ρ'ᵀ * ρᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have hMulEEqDetOne : χ • (ρ' * E.adjugate * ρ'ᵀ) * E = E.det • 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    calc _ = ρ' * (E.adjugate * (ρ'ᵀ * ρᵀ) * E) * ρ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [t, Matrix.mul_one, adjugate_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
  have hDetSmulEqAdj : E.det • χ • (ρ' * E.adjugate * ρ'ᵀ) = E.det • E.adjugate := by
    have := congrArg (· * E.adjugate) hMulEEqDetOne
    simp only [Matrix.mul_assoc _ E, mul_adjugate] at this
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
  have hTraceEq : (ρ * a * ρ' * E.adjugate * (ρ * b * ρ')ᵀ * E).trace = (a * (χ • (ρ' * E.adjugate * ρ'ᵀ)) * bᵀ * E).trace := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    simp only [transpose_mul, ← Matrix.mul_assoc]
    rw [trace_mul_comm _ ρ]
    simp only [← Matrix.mul_assoc]
  have hDetMulTrace : ∀ X, E.det * (a * X * bᵀ * E).trace = (a * (E.det • X) * bᵀ * E).trace := fun X => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [adjugateTracePairing, adjugateTracePairing, hTraceEq, hDetMulTrace, hDetSmulEqAdj, hDetMulTrace]
end form

open scoped MatrixOrder in
theorem pairing_self_pos_of_commute {E j a : Matrix ι ι ℝ} (hQ : (jᵀ * E).PosDef) (c : a * j = j * a) (a0 : a ≠ 0) : 0 < adjugateTracePairing E a a := by
  obtain ⟨_, ⟨C, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  obtain ⟨C, C', h2, h1⟩ := C
  replace e : jᵀ * E = Cᵀ * C := by simpa [star_eq_conjTranspose] using e
  have t : C'ᵀ * Cᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have i : C' * C'ᵀ * jᵀ * E = 1 := by
    rw [Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc C'ᵀ, t, Matrix.one_mul, h1]
  have d : E.det ≠ 0 := (isUnit_det_of_left_inverse i).ne_zero
  have ad : E.adjugate = E.det • (C' * C'ᵀ * jᵀ) := by
    rw [← Matrix.one_mul E.adjugate, ← i, Matrix.mul_assoc _ E, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have c' : jᵀ * aᵀ = aᵀ * jᵀ := by rw [← transpose_mul, c, transpose_mul]
  have k : (a * (C' * C'ᵀ * jᵀ) * aᵀ * E).trace = (C * a * C' * (C * a * C')ᴴ).trace := by
    calc _ = (a * C' * C'ᵀ * (jᵀ * aᵀ) * E).trace := by simp only [Matrix.mul_assoc]
      _ = (a * C' * C'ᵀ * aᵀ * Cᵀ * C).trace := by rw [c']; simp only [Matrix.mul_assoc, e]
      _ = _ := by rw [trace_mul_comm, conjTranspose_eq_transpose_of_trivial]; simp only [transpose_mul, Matrix.mul_assoc]
  have p : 0 < (C * a * C' * (C * a * C')ᴴ).trace := (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun z => a0 (by
    have := congrArg (C' * · * C) (trace_mul_conjTranspose_self_eq_zero_iff.1 z)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at this
    rwa [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at this)
  rw [adjugateTracePairing, ad, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, k, smul_eq_mul, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 d) p

theorem forall_rel_self {E : Matrix ι ι ℤ} {S : AddSubgroup (Matrix ι ι ℤ)} {related3 : Matrix ι ι ℤ → Matrix ι ι ℤ → Prop} (pos : ∀ a ∈ S, a ≠ 0 → 0 < adjugateTracePairing E a a)
    (ex : ∀ a ∈ S, ∃ b ∈ S, related3 a (a + 4 • b)) (inv : ∀ a a' b b', related3 a a' → related3 b b' → adjugateTracePairing E a' b' = adjugateTracePairing E a b) : ∀ a ∈ S, related3 a a := by
  have nn : ∀ a ∈ S, 0 ≤ adjugateTracePairing E a a := fun a m => by
    by_cases z : a = 0
    · simp [z, adjugateTracePairing]
    · exact (pos a m z).le
  suffices h : ∀ n : ℕ, ∀ a ∈ S, adjugateTracePairing E a a < n → related3 a a from fun a m => h ((adjugateTracePairing E a a).toNat + 1) a m (by omega)
  intro n
  induction n with
  | zero => exact fun a m h => (h.not_ge (nn a m)).elim
  | succ n ih =>
    intro a m h
    obtain ⟨b, hbMem, r⟩ := ex a m
    by_cases z : b = 0
    · simpa [z] using r
    have p := pos b hbMem z
    have hInvSelf := inv _ _ _ _ r r
    have hNonnegSum := nn _ (S.add_mem m (S.nsmul_mem hbMem 2))
    rw [pairing_add_nsmul_left, pairing_add_nsmul_right, pairing_add_nsmul_right] at hInvSelf hNonnegSum
    have hInvIH := inv _ _ _ _ r (ih b hbMem (by push_cast at *; omega))
    rw [pairing_add_nsmul_left] at hInvIH
    push_cast at hInvIH
    omega

def evalFour : ProfiniteIntegers →+* ZMod 4 := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) 4).comp ProfiniteIntegers.subtype
theorem eval_four_int_matrix (a : Matrix ι ι ℤ) : evalFour.mapMatrix (intMatrixCast4 ProfiniteIntegers a) = intMatrixCast4 (ZMod 4) a := by ext; simp
theorem inj (base_input_of_profinite_integers : ProfiniteIntegerLaws) : Function.Injective (Int.cast : ℤ → ProfiniteIntegers) :=
  (injective_iff_map_eq_zero (Int.castRingHom ProfiniteIntegers)).2 fun b h => zero_dvd_iff.1 (base_input_of_profinite_integers.2.2.2.1 0 b 0 ((smul_zero _).trans h.symm))

variable {Γ : Type} [Group Γ] {L : LatticeRepresentationData Γ ι}
theorem rho_mul_rho_inv (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem rho_inv_mul_rho (s : Γ) : L.ρ s⁻¹ * L.ρ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem exists_integral_conjugate (left_combined_of_linear_input : TorsionMatrixCompatibility L L) (s : Γ) (a : Matrix ι ι ℤ) (m : a ∈ Hom L L ⊥) : ∃ a' ∈ Hom L L ⊥, intMatrixCast4 ProfiniteIntegers a' = L.ρ s * intMatrixCast4 ProfiniteIntegers a * L.ρ s⁻¹ :=
  let ⟨a', m', e⟩ := left_combined_of_linear_input s a m
  ⟨a', m', by rw [e, Matrix.mul_assoc, rho_mul_rho_inv, Matrix.mul_one]⟩

theorem triv (base_input_of_profinite_integers : ProfiniteIntegerLaws) (base_consequence_proof : HomSaturationAndIsometricMatchLaws) {χ : Γ → ProfiniteIntegers} (right_base_of_compatible_forms : ArithmeticCompatibleForms χ L) (left_combined_of_linear_input : TorsionMatrixCompatibility L L) {s : Γ} (hs : evalFour.mapMatrix (L.ρ s) = 1) :
    ∀ a ∈ Hom L L ⊥, intMatrixCast4 ProfiniteIntegers a = L.ρ s * intMatrixCast4 ProfiniteIntegers a * L.ρ s⁻¹ := by
  obtain ⟨E, -, ⟨-, pd⟩, hE⟩ := right_base_of_compatible_forms
  have hs' : evalFour.mapMatrix (L.ρ s⁻¹) = 1 := by rw [← one_mul (evalFour.mapMatrix _), ← hs, ← map_mul, rho_mul_rho_inv, map_one, hs]
  refine forall_rel_self (E := E) (related3 := fun a a' => intMatrixCast4 ProfiniteIntegers a' = L.ρ s * intMatrixCast4 ProfiniteIntegers a * L.ρ s⁻¹) (fun a m z => ?_) (fun a m => ?_) fun a a' b b' p q => inj base_input_of_profinite_integers ?_
  · have := pairing_self_pos_of_commute pd m.1 fun e => z (by ext i k; simpa using congrFun (congrFun e i) k)
    rw [← int_cast_adjugate_trace_pairing] at this
    exact_mod_cast this
  · obtain ⟨a', m', e⟩ := exists_integral_conjugate left_combined_of_linear_input s a m
    have f := congrArg evalFour.mapMatrix e
    rw [map_mul, map_mul, hs, hs', one_mul, mul_one, eval_four_int_matrix, eval_four_int_matrix] at f
    choose b hb using fun i k => (ZMod.intCast_eq_intCast_iff_dvd_sub (a i k) (a' i k) 4).1 (congrFun (congrFun f i) k).symm
    have g : 4 • Matrix.of b = a' - a := by ext i k; rw [Matrix.sub_apply, hb, Matrix.smul_apply, nsmul_eq_mul]; rfl
    exact ⟨.of b, (base_consequence_proof Γ ι ι L L).1 ⊥ 4 _ four_pos (g ▸ sub_mem m' m), by rw [g, add_sub_cancel, e]⟩
  · rw [int_cast_adjugate_trace_pairing, int_cast_adjugate_trace_pairing, p, q, pairing_similitude_conj (rho_inv_mul_rho s) (rho_mul_rho_inv s) (hE s)]
end TorsionPoints2.P.LevelFourRigidity

open Matrix TorsionPoints2.P.LevelFourRigidity in
theorem TorsionPoints2.P.left_common_of_level_four_rigidity (base_input_of_profinite_integers : TorsionPoints2.ProfiniteIntegerLaws) (base_consequence_proof : TorsionPoints2.HomSaturationAndIsometricMatchLaws) (hIntegralAdjoints : TorsionPoints2.IntegralAdjointsAndTraceNondegeneracy) : TorsionPoints2.ProjectionIndexBound := by
  intro Γ ι _ _ _ L χ N Δ right_base_of_compatible_forms left_combined_of_linear_input ⟨witness, pr⟩
  classical
  let π : Δ →* (Matrix ι ι (ZMod 4))ˣ := (((evalFour.mapMatrix : Matrix ι ι ProfiniteIntegers →+* _) : Matrix ι ι ProfiniteIntegers →* _).comp (L.ρ.comp Δ.subtype)).toHomUnits
  have eq : ∀ s t : Δ, π s = π t → ∀ a ∈ Hom L L ⊥, L.ρ s * intMatrixCast4 ProfiniteIntegers a * L.ρ (s : Γ)⁻¹ = L.ρ t * intMatrixCast4 ProfiniteIntegers a * L.ρ (t : Γ)⁻¹ := fun s t h a m => by
    have k : π (t⁻¹ * s) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have e := triv base_input_of_profinite_integers base_consequence_proof right_base_of_compatible_forms left_combined_of_linear_input (s := (t : Γ)⁻¹ * s) (congrArg Units.val k) a m
    conv_rhs => rw [e]
    simp only [← Matrix.mul_assoc, ← map_mul]
    rw [Matrix.mul_assoc _ _ (L.ρ (t : Γ)⁻¹), ← map_mul]
    congr 3 <;> group
  choose rep hr using fun g : π.range => g.2
  let _ := Fintype.ofFinite π.range
  refine ⟨Fintype.card π.range, ?_, mul_pos Fintype.card_pos witness, fun x => ?_⟩
  · have := Nat.card_le_card_of_injective (fun g : π.range => g.1.1) fun g g' h => Subtype.ext (Units.ext h)
    rwa [card_matrix, Nat.card_zmod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  obtain ⟨y, my, hy⟩ := pr x
  choose c hcMem15 hc using fun g => exists_integral_conjugate left_combined_of_linear_input (rep g) y my
  have hMapSumEq : intMatrixCast4 ProfiniteIntegers (∑ g, c g) = ∑ g, L.ρ (rep g) * intMatrixCast4 ProfiniteIntegers y * L.ρ (rep g : Γ)⁻¹ := by
    rw [show intMatrixCast4 ProfiniteIntegers (∑ g, c g) = ∑ g, intMatrixCast4 ProfiniteIntegers (c g) from map_sum (Int.castRingHom ProfiniteIntegers).mapMatrix c _]
    simp only [hc]
  refine ⟨∑ g, c g, ⟨(sum_mem fun g _ => hcMem15 g).1, fun t mt => ?_⟩, fun z hz => ?_⟩
  · rw [hMapSumEq, Matrix.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft (π.rangeRestrict ⟨t, mt⟩)), Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [eq _ (⟨t, mt⟩ * rep g) (by rw [hr, map_mul, hr]; rfl) y my]
    simp only [Subgroup.coe_mul, _root_.mul_inv_rev, map_mul, Matrix.mul_assoc, rho_inv_mul_rho, Matrix.mul_one]
  have tr : ∀ g, (c g * z).trace = (y * z).trace := fun g => inj base_input_of_profinite_integers (by
    rw [intCast_trace, intCast_trace, int_matrix_cast_mul, int_matrix_cast_mul, hc, Matrix.mul_assoc, ← hz.2 _ (inv_mem (rep g).2), ← Matrix.mul_assoc, trace_mul_comm]
    simp only [← Matrix.mul_assoc, rho_inv_mul_rho, Matrix.one_mul])
  have h := hy z ⟨hz.1, fun s m => hz.2 s (bot_le (a := Δ) m)⟩
  rw [Matrix.sub_mul, trace_sub, sub_eq_zero] at h ⊢
  rw [Matrix.sum_mul, trace_sum, mul_smul, Matrix.smul_mul, trace_smul, h]
  simp only [tr, Finset.sum_const, Finset.card_univ]
