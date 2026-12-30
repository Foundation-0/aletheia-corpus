import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationSeries

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

open Finset IsogenyEstimate.TranscendenceArgument.Z

noncomputable section

variable {B : Type} [CommRing B] [Algebra ℂ B]

def scaledIterate (D : Derivation ℂ B B) (k : ℕ) (b : B) : B :=
  ((k.factorial : ℂ)⁻¹) • (D.toLinearMap ^ k) b

theorem iter_eq_pow (D : Derivation ℂ B B) (k : ℕ) : (⇑D)^[k] = ⇑(D.toLinearMap ^ k) := by
  rw [Module.End.coe_pow]
  rfl

theorem scaledIterate_add (D : Derivation ℂ B B) (k : ℕ) (a b : B) : scaledIterate D k (a + b) = scaledIterate D k a + scaledIterate D k b := by
  simp [scaledIterate, map_add, smul_add]

theorem scaledIterate_sum {ι : Type} (D : Derivation ℂ B B) (k : ℕ) (s : Finset ι) (f : ι → B) :
    scaledIterate D k (∑ i ∈ s, f i) = ∑ i ∈ s, scaledIterate D k (f i) := by
  simp [scaledIterate, map_sum, smul_sum]

theorem scaledIterate_smul (D : Derivation ℂ B B) (k : ℕ) (c : ℂ) (b : B) : scaledIterate D k (c • b) = c • scaledIterate D k b := by
  simp [scaledIterate, map_smul, smul_comm c]

theorem inv_choose (i j : ℕ) :
    (((i + j).factorial : ℂ)⁻¹) * ((i + j).choose i : ℂ) =
      ((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹) := by
  have h := IsogenyEstimate.G.LegendreParameterAndFactorials.choose_fac (O := ℂ) i j
  have hi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem scaledIterate_mul (D : Derivation ℂ B B) (k : ℕ) (a b : B) :
    scaledIterate D k (a * b) = ∑ ij ∈ antidiagonal k, scaledIterate D ij.1 a * scaledIterate D ij.2 b := by
  unfold scaledIterate
  rw [← iter_eq_pow, show (⇑D)^[k] (a * b) = (⇑(D.restrictScalars ℤ))^[k] (a * b) from rfl,
    IsogenyEstimate.G.LegendreParameterAndFactorials.iter_leibniz, smul_sum]
  refine sum_congr rfl fun ij hij => ?_
  obtain ⟨i, j⟩ := ij
  have hk : i + j = k := HasAntidiagonal.mem_antidiagonal.1 hij
  subst hk
  rw [← iter_eq_pow, ← iter_eq_pow, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_choose]
  rfl

def scaledDerivationWord {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B) : B :=
  ((∏ j, ((μ j).factorial : ℂ))⁻¹) • derivationWord δ μ b

theorem derivationWord_zero' (δ : Fin 0 → Derivation ℂ B B) (μ : Fin 0 →₀ ℕ) (b : B) : derivationWord δ μ b = b := rfl

theorem derivationWord_succ {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    derivationWord δ μ b = (⇑(δ 0))^[μ 0] (derivationWord (fun j => δ j.succ) μ.tail b) := by
  unfold derivationWord
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rfl

theorem scaledDerivationWord_succ {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    scaledDerivationWord δ μ b = scaledIterate (δ 0) (μ 0) (scaledDerivationWord (fun j => δ j.succ) μ.tail b) := by
  unfold scaledDerivationWord scaledIterate
  rw [derivationWord_succ, iter_eq_pow, map_smul, smul_smul, Fin.prod_univ_succ, mul_inv]
  simp only [Finsupp.tail_apply]

theorem scaledDerivationWord_add {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    scaledDerivationWord δ μ (a + b) = scaledDerivationWord δ μ a + scaledDerivationWord δ μ b := by
  induction n with
  | zero => simp [scaledDerivationWord, derivationWord_zero', smul_add]
  | succ n ih => rw [scaledDerivationWord_succ, scaledDerivationWord_succ, scaledDerivationWord_succ, ih, scaledIterate_add]

theorem scaledDerivationWord_smul {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (c : ℂ) (b : B) :
    scaledDerivationWord δ μ (c • b) = c • scaledDerivationWord δ μ b := by
  induction n with
  | zero => simp [scaledDerivationWord, derivationWord_zero']
  | succ n ih => rw [scaledDerivationWord_succ, scaledDerivationWord_succ, ih, scaledIterate_smul]

theorem scaledDerivationWord_sum {ι : Type} {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ)
    (s : Finset ι) (f : ι → B) : scaledDerivationWord δ μ (∑ i ∈ s, f i) = ∑ i ∈ s, scaledDerivationWord δ μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := scaledDerivationWord_add δ μ 0 0
    simp only [add_zero] at h
    simpa using h
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, scaledDerivationWord_add, ih]

theorem scaledIterate_apply_zero (D : Derivation ℂ B B) (k : ℕ) : scaledIterate D k (0 : B) = 0 := by
  simp [scaledIterate]

theorem scaledIterate_apply_one (D : Derivation ℂ B B) (k : ℕ) : scaledIterate D k (1 : B) = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [scaledIterate]
  · simp only [scaledIterate, ← iter_eq_pow, Function.iterate_succ_apply, Derivation.map_one_eq_zero]
    rw [iter_eq_pow, map_zero, smul_zero]
    simp

theorem scaledDerivationWord_one {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) :
    scaledDerivationWord δ μ 1 = if μ = 0 then 1 else 0 := by
  induction n with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    simp [scaledDerivationWord, derivationWord_zero', this]
  | succ n ih =>
    rw [scaledDerivationWord_succ, ih]
    by_cases ht : μ.tail = 0
    · rw [if_pos ht, scaledIterate_apply_one]
      by_cases h0 : μ 0 = 0
      · have : μ = 0 := by rw [← Finsupp.cons_tail μ, ht, h0, Finsupp.cons_zero_zero]
        simp [this]
      · have : μ ≠ 0 := fun h => h0 (by rw [h]; rfl)
        simp [h0, this]
    · have : μ ≠ 0 := fun h => ht (by rw [h]; ext i; rfl)
      rw [if_neg ht, scaledIterate_apply_zero, if_neg this]

theorem cons_add_cons {n : ℕ} (i j : ℕ) (s t : Fin n →₀ ℕ) :
    Finsupp.cons i s + Finsupp.cons j t = Finsupp.cons (i + j) (s + t) := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Finsupp.cons_zero]
  · simp [Finsupp.cons_succ]

theorem tail_add' {n : ℕ} (s t : Fin (n + 1) →₀ ℕ) : (s + t).tail = s.tail + t.tail := by
  ext k
  simp [Finsupp.tail_apply]

theorem scaledDerivationWord_mul {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    scaledDerivationWord δ μ (a * b) = ∑ p ∈ antidiagonal μ, scaledDerivationWord δ p.1 a * scaledDerivationWord δ p.2 b := by
  induction n generalizing a b with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    subst this
    simp [scaledDerivationWord, derivationWord_zero']
  | succ n ih =>
    rw [scaledDerivationWord_succ, ih, scaledIterate_sum]
    simp only [scaledIterate_mul]
    rw [← sum_product']
    symm
    refine sum_nbij' (fun p => ((p.1.tail, p.2.tail), (p.1 0, p.2 0)))
      (fun q => (Finsupp.cons q.2.1 q.1.1, Finsupp.cons q.2.2 q.1.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := HasAntidiagonal.mem_antidiagonal.1 hp
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, ?_⟩
      · rw [← tail_add', hp']
      · rw [← hp']; rfl
    · intro q hq
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal] at hq
      rw [HasAntidiagonal.mem_antidiagonal, cons_add_cons, hq.1, hq.2, Finsupp.cons_tail]
    · intro p _
      simp [Finsupp.cons_tail]
    · intro q _
      simp [Finsupp.tail_cons, Finsupp.cons_zero]
    · intro p _
      rw [scaledDerivationWord_succ, scaledDerivationWord_succ]

theorem ring_inv_smul (α : B →+* ℂ) (N : ℕ) (hN : N ≠ 0) (x : B) :
    α (((N : ℂ)⁻¹) • x) = (N : ℂ)⁻¹ * α x := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Algebra.smul_def, map_mul]
  congr 1
  have h1 : α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ) = 1 := by
    have : α (algebraMap ℂ B (N : ℂ)) = (N : ℂ) := by rw [map_natCast, map_natCast]
    calc α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ)
        = α (algebraMap ℂ B (N : ℂ)⁻¹) * α (algebraMap ℂ B (N : ℂ)) := by rw [this]
      _ = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hN', map_one, map_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem derivationTaylorSeries_apply {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    derivationTaylorSeries₂ δ α b μ = α (scaledDerivationWord δ μ b) := by
  unfold derivationTaylorSeries₂ scaledDerivationWord
  have hP : (∏ j, (μ j).factorial) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero _
  have := ring_inv_smul α _ hP (derivationWord δ μ b)
  push_cast at this
  rw [this]

theorem coeff_derivationTaylorSeries {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff μ (derivationTaylorSeries₂ δ α b) = α (scaledDerivationWord δ μ b) :=
  derivationTaylorSeries_apply δ α b μ

def expHom {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) : B →+* MvPowerSeries (Fin n) ℂ where
  toFun := derivationTaylorSeries₂ δ α
  map_one' := by
    ext μ
    rw [coeff_derivationTaylorSeries, scaledDerivationWord_one, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  map_mul' := by
    intro a b
    ext μ
    rw [coeff_derivationTaylorSeries, scaledDerivationWord_mul, map_sum, MvPowerSeries.coeff_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, coeff_derivationTaylorSeries, coeff_derivationTaylorSeries]
  map_zero' := by
    ext μ
    have h := scaledDerivationWord_add δ μ 0 0
    simp only [add_zero, left_eq_add] at h
    rw [coeff_derivationTaylorSeries, h, map_zero, map_zero]
  map_add' := by
    intro a b
    ext μ
    rw [map_add, coeff_derivationTaylorSeries, coeff_derivationTaylorSeries, coeff_derivationTaylorSeries, scaledDerivationWord_add, map_add]

end

end IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor

namespace IsogenyEstimate.TranscendenceArgument.Z

theorem Z2_holds : Z2 := by
  intro B _ _ n δ _ α
  exact ⟨CommutingDerivationTaylor.expHom δ α, fun _ => rfl⟩

end IsogenyEstimate.TranscendenceArgument.Z
