import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.TaylorRingHom
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Curves
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.PowerSeries

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount

open MvPowerSeries IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

noncomputable section

section Words

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem derivationWord_zero_mu : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (b : B), derivationWord δ 0 b = b
  | 0, _, _ => rfl
  | n + 1, δ, b => by
    rw [derivationWord_succ]
    have : (0 : Fin (n + 1) →₀ ℕ).tail = 0 := by
      ext i
      rfl
    rw [this, derivationWord_zero_mu]
    rfl

theorem derivationWord_single : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (k : Fin n) (b : B),
    derivationWord δ (Finsupp.single k 1) b = δ k b
  | 0, _, k, _ => k.elim0
  | n + 1, δ, k, b => by
    rw [derivationWord_succ]
    refine Fin.cases ?_ (fun k' => ?_) k
    · have ht : (Finsupp.single (0 : Fin (n + 1)) 1).tail = 0 := by
        ext i
        simp [Finsupp.tail_apply]
      rw [ht, derivationWord_zero_mu, Finsupp.single_eq_same]
      rfl
    · have ht : (Finsupp.single k'.succ 1).tail = Finsupp.single k' 1 := by
        ext i
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h0 : (Finsupp.single k'.succ 1 : Fin (n + 1) →₀ ℕ) 0 = 0 := by
        simp [Fin.succ_ne_zero]
      rw [ht, h0, derivationWord_single]
      rfl

theorem iterate_zero_map (D : Derivation ℂ B B) : ∀ k : ℕ, (⇑D)^[k] 0 = 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, map_zero, iterate_zero_map D k]

theorem derivationWord_kill : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B),
    μ ≠ 0 → (∀ k, δ k b = 0) → derivationWord δ μ b = 0
  | 0, _, μ, _, hμ, _ => absurd (Subsingleton.elim μ 0) hμ
  | n + 1, δ, μ, b, hμ, hk => by
    rw [derivationWord_succ]
    by_cases ht : μ.tail = 0
    · rw [ht, derivationWord_zero_mu]
      have h0 : μ 0 ≠ 0 := by
        intro h
        apply hμ
        rw [← Finsupp.cons_tail μ, ht, h, Finsupp.cons_zero_zero]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hj, Function.iterate_succ_apply, hk 0, iterate_zero_map]
    · rw [derivationWord_kill (fun j => δ j.succ) μ.tail b ht (fun k => hk k.succ), iterate_zero_map]

end Words

variable {l : ℂ} (Λ : Lat l) {m : ℕ}

def Phi (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) : Pol →+* MvPowerSeries (Fin m) ℂ :=
  expHom (fun j => Λ.dv (u j)) (MvPolynomial.aeval (Λ.psi w)).toRingHom

theorem Phi_apply (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : Pol) :
    Phi Λ u w b = ExpAt Λ u w b := rfl

theorem coeff_Phi (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : Pol) (μ : Fin m →₀ ℕ) :
    coeff μ (Phi Λ u w b) =
      MvPolynomial.aeval (Λ.psi w) (scaledDerivationWord (fun j => Λ.dv (u j)) μ b) :=
  coeff_derivationTaylorSeries _ _ _ _

theorem Phi_smul (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (c : ℂ) (b : Pol) :
    Phi Λ u w (c • b) = c • Phi Λ u w b := by
  ext μ
  rw [coeff_Phi, scaledDerivationWord_smul, map_smul, coeff_smul, coeff_Phi, smul_eq_mul]

theorem const_Phi (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : Pol) :
    constantCoeff (Phi Λ u w b) = MvPolynomial.aeval (Λ.psi w) b := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_Phi, scaledDerivationWord]
  simp [derivationWord_zero_mu]

theorem lin_Phi (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : Pol) (k : Fin m) :
    coeff (Finsupp.single k 1) (Phi Λ u w b) = MvPolynomial.aeval (Λ.psi w) (Λ.dv (u k) b) := by
  rw [coeff_Phi, scaledDerivationWord, derivationWord_single]
  have : (∏ j, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_smul]

theorem directionalDerivation_curve_eq_zero (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.dv v (yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, dv_yv_eq_smul_aeval_derivative, directionalDerivation_abscissa]
  simp only [smul_eq_mul, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
  push_cast
  ring

theorem aeval_curve (w : Fin 4 → ℂ) (i : Fin 4) (hw : w i ∉ (Λ.blk i).lattice) :
    MvPolynomial.aeval (Λ.psi w) (yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i)) = 0 := by
  rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
  simp only [yv, xv, MvPolynomial.aeval_X, psi_x, psi_y, Polynomial.coe_aeval_eq_eval]
  rw [Lat.fc, Lat.xz, Lat.yz, cubic_eval_weierstrassP_eq_sq _ _ _ hw, sub_self]

theorem Phi_curve (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4)
    (hw : w i ∉ (Λ.blk i).lattice) :
    Phi Λ u w (yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i)) = 0 := by
  ext μ
  rw [coeff_Phi, map_zero]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [scaledDerivationWord, derivationWord_zero_mu, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero,
      Nat.cast_one, Finset.prod_const_one, inv_one, one_smul]
    exact aeval_curve Λ w i hw
  · rw [scaledDerivationWord, derivationWord_kill _ μ _ hμ (fun k => directionalDerivation_curve_eq_zero Λ _ i), smul_zero, map_zero]

theorem not_mem_of_two (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) : z ∉ L.lattice := by
  intro hz
  apply h
  have : (2 : ℂ) * z = z + z := two_mul z
  rw [this]
  exact L.lattice.add_mem hz hz

theorem derivWeierstrassP_ne_zero_of_two_mul_notMem (hinj : WeierstrassPairInjective) (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z ≠ 0 := by
  intro h0
  have hz := not_mem_of_two L z h
  have hz' : -z ∉ L.lattice := fun h' => hz (by simpa using L.lattice.neg_mem h')
  have := hinj L z (-z) hz hz' (PeriodPair.weierstrassP_neg L z).symm
    (by rw [PeriodPair.derivWeierstrassP_neg, h0, neg_zero])
  apply h
  rwa [sub_neg_eq_add, ← two_mul] at this

theorem sep_points (hinj : WeierstrassPairInjective) (J : Finset (Fin 4)) (p1 γ γ' : Fin 4 → ℂ)
    (hγ : γ ∈ cS J) (hγ' : γ' ∈ cS J)
    (hoff : ∀ i ∈ J, p1 i + γ i ∉ (Λ.blk i).lattice)
    (hoff' : ∀ i ∈ J, p1 i + γ' i ∉ (Λ.blk i).lattice)
    (hdist : γ - γ' ∈ CoordinateSublattice Λ J → γ = γ') (hne : γ ≠ γ') :
    ∃ i ∈ J, Λ.xz i (p1 i + γ i) ≠ Λ.xz i (p1 i + γ' i) ∨
      Λ.yz i (p1 i + γ i) ≠ Λ.yz i (p1 i + γ' i) := by
  by_contra hall
  push Not at hall
  apply hne
  apply hdist
  refine ⟨?_, ?_⟩
  · intro i _
    show (γ - γ') i ∈ (Λ.blk i).lattice
    by_cases hi : i ∈ J
    · obtain ⟨hx, hy⟩ := hall i hi
      have hx' : PeriodPair.weierstrassP (Λ.blk i) (p1 i + γ i) =
          PeriodPair.weierstrassP (Λ.blk i) (p1 i + γ' i) := by
        simpa [Lat.xz] using hx
      have hy' : PeriodPair.derivWeierstrassP (Λ.blk i) (p1 i + γ i) =
          PeriodPair.derivWeierstrassP (Λ.blk i) (p1 i + γ' i) := by
        simpa [Lat.yz] using hy
      have := hinj _ _ _ (hoff i hi) (hoff' i hi) hx' hy'
      simpa [Pi.sub_apply] using this
    · rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]
      exact (Λ.blk i).lattice.zero_mem
  · intro i hi
    show (γ - γ') i = 0
    rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]

end

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount
