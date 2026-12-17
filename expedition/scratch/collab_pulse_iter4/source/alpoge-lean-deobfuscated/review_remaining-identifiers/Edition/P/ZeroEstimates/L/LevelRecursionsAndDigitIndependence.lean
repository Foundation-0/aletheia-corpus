/- Reading edition
Establishes modular recursions and range bounds for two level sequences, then uses
dependence on later digits to prove independence from the current digit.
-/

module
public import P.ZeroEstimates.L.LevelDataAndModularRecursions

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace LevelData
variable (L : LevelData)

theorem large_at_top : L.largeRecursionAtLevel L.n = lift2 L.Z := by
  simp [largeRecursionAtLevel, largeRec]

theorem large_step {k : ℕ} (hk : k < L.n) (ω : SampleDomain) :
    L.largeRecursionAtLevel k ω = (((lift2 (L.X k) ω + (L.s : ℤ) * L.largeRecursionAtLevel (k + 1) ω : ℤ) : ZMod (L.M k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [largeRecursionAtLevel, h, largeRec]
  rw [h']

theorem large_bounds {k : ℕ} (hk : k ≤ L.n) (ω : SampleDomain) : 0 ≤ L.largeRecursionAtLevel k ω ∧ L.largeRecursionAtLevel k ω < L.M k := by
  rcases Nat.lt_or_ge k L.n with h | h
  · rw [L.large_step h]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = L.n := le_antisymm hk h
    subst hk'
    rw [L.large_at_top]
    simp only [lift2, M, Nat.sub_self, mul_zero, zero_add]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem large_aux_eq_of_tail_eq {j : ℕ} (hj : j ≤ L.n) {ω ω' : SampleDomain}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (hDataZ : L.Z ω = L.Z ω') :
    L.largeRec j ω = L.largeRec j ω' := by
  induction j with
  | zero => simp [largeRec, lift2, hDataZ]
  | succ j ih =>
    simp only [largeRec, lift2]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem small_top_eq_top2 (top : SampleDomain → ℤ) : L.small top L.n = top := by
  simp [small, smallRec]

theorem small_eq_val_add_step_mul_succ (top : SampleDomain → ℤ) {k : ℕ} (hk : k < L.n) (ω : SampleDomain) :
    L.small top k ω =
      (((lift2 (L.X k) ω + (L.q₀ : ℤ) * L.small top (k + 1) ω : ℤ) : ZMod (L.stepModulus k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [small, h, smallRec]
  rw [h']

theorem small_bounds (top : SampleDomain → ℤ) {k : ℕ} (hk : k < L.n) (ω : SampleDomain) :
    0 ≤ L.small top k ω ∧ L.small top k ω < L.stepModulus k := by
  rw [L.small_eq_val_add_step_mul_succ top hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem scaled_top_bounds {c : ℤ} (hc : c = 0 ∨ c = 1) (ω : SampleDomain) :
    0 ≤ L.scaledTop c ω ∧ L.scaledTop c ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
  have h0 : (0 : ℤ) ≤ lift2 L.R ω := Int.natCast_nonneg _
  have h1 : lift2 L.R ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
    simp only [lift2]; exact_mod_cast ZMod.val_lt _
  have hp : (0 : ℤ) < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := pow_pos (by exact_mod_cast L.q₀.2.pos) _
  rcases hc with rfl | rfl <;> simp [scaledTop] <;> omega

theorem small_aux_eq_of_tail_eq (top : SampleDomain → ℤ) {j : ℕ} (hj : j ≤ L.n) {ω ω' : SampleDomain}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (ht : top ω = top ω') :
    L.smallRec top j ω = L.smallRec top j ω' := by
  induction j with
  | zero => simp [smallRec, ht]
  | succ j ih =>
    simp only [smallRec, lift2]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem large_determined_by_tail_and_z {k : ℕ} (hk : k ≤ L.n) :
    determinedBy (L.largeRecursionAtLevel k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  exact L.large_aux_eq_of_tail_eq (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem small_determined_by_tail_and_r (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    determinedBy (L.small (L.scaledTop c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  have hR : L.R ω = L.R ω' := congrArg Prod.snd h
  refine L.small_aux_eq_of_tail_eq _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [scaledTop, lift2, hR]

def erase3 {k : ℕ} (hk : k < L.n) :=
  fun ω : SampleDomain => ((fun j : {j : Fin L.n // j ≠ ⟨k, hk⟩} => L.X j ω), L.Z ω, L.R ω,
    fun j : Fin L.N => (L.modulus5 j ω, L.baseCondition3 j ω))

theorem nondegenerate_digit_blank_out {k : ℕ} (hk : k < L.n) : Uniform2 (pair2 (L.X k) (L.erase3 hk)) := by
  have h := Locality.nondegenerate_comp_equiv L.exists_uniform_multiplier_of_lifts
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin L.n) fun j : Fin L.n =>
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (j : ℕ) - 1) + L.b₀))).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem nondegenerate_coord6 {k : ℕ} (hk : k < L.n) : Uniform2 (L.X k) := (nondegenerate_pair_iff.1 (L.nondegenerate_digit_blank_out hk)).1

theorem indep_digit_blank_out {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.erase3 hk) :=
  (nondegenerate_pair_iff.1 (L.nondegenerate_digit_blank_out hk)).2.2

theorem nondegenerate_z : Uniform2 L.Z :=
  Locality.nondegenerate_fst_of_pair (nondegenerate_pair_iff.1 L.exists_uniform_multiplier_of_lifts).2.1

theorem determinedBy_trans2 {Γ Δ Θ : Type} {A : SampleDomain → Γ} {B : SampleDomain → Δ} {C : SampleDomain → Θ} (h : determinedBy A B) (h' : determinedBy B C) :
    determinedBy A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem tail_z_determined_by_blank_out {k : ℕ} (hk : k < L.n) :
    determinedBy (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.Z ω)) (L.erase3 hk) := by
  intro ω ω' h
  simp only [erase3, Prod.mk.injEq] at h
  obtain ⟨hX, hDataZ, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hDataZ
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem tail_r_determined_by_blank_out {k : ℕ} (hk : k < L.n) :
    determinedBy (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.R ω)) (L.erase3 hk) := by
  intro ω ω' h
  simp only [erase3, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem indep_digit_reduced_large_succ {k : ℕ} (hk : k < L.n) : Indep (L.X k) (project2 (L.M (k + 1)) (L.largeRecursionAtLevel (k + 1))) :=
  (L.indep_digit_blank_out hk).mono (Locality.factors_through_self _)
    (determinedBy_trans2 (Locality.determined_comp (L.largeRecursionAtLevel (k + 1)) fun z : ℤ => (z : ZMod (L.M (k + 1))))
      (determinedBy_trans2 (L.large_determined_by_tail_and_z (by omega)) (L.tail_z_determined_by_blank_out hk)))

theorem indep_digit_small_succ (c : ℤ) {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.small (L.scaledTop c) (k + 1)) :=
  (L.indep_digit_blank_out hk).mono (Locality.factors_through_self _)
    (determinedBy_trans2 (L.small_determined_by_tail_and_r c (by omega)) (L.tail_r_determined_by_blank_out hk))

theorem modulus_eq_step_mul_succ_of_lt2 {k : ℕ} (hk : k < L.n) : L.M k = L.s * L.M (k + 1) := by
  simp only [M, s]
  rw [← pow_add]
  congr 1
  have : L.n - k = L.n - (k + 1) + 1 := by omega
  rw [this]; ring

theorem small_modulus_eq_u_mul_M_succ (k : ℕ) : L.stepModulus k = L.u * L.M (k + 1) := by
  simp only [stepModulus, M, u]
  rw [← pow_add, Nat.sub_sub]
  congr 1; ring

theorem s_dvd_small_modulus (k : ℕ) : L.s ∣ L.stepModulus k := by
  simp only [s, stepModulus]
  apply Nat.pow_dvd_pow
  have h1 : L.b ≤ L.b₀ := le_trans (Nat.le_add_left _ _) L.hb0Large
  calc 2 * L.b = L.b + L.b := two_mul _
    _ ≤ L.b + L.b₀ := by omega
    _ ≤ L.b + 2 * L.b * (L.n - k - 1) + L.b₀ := Nat.add_le_add_right (Nat.le_add_right _ _) _

end LevelData
end ZeroEstimates
