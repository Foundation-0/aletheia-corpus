import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Heights
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.TranscendenceArgument.IntegerDerivationLift

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A MvPolynomial

noncomputable section

abbrev IntCoordinateParameterRing : Type := MvPolynomial (Fin 8 ⊕ Fin 9) ℤ

def xZ (i : Fin 4) : IntCoordinateParameterRing := X (Sum.inl (Fin.castAdd 4 i))

def yZ (i : Fin 4) : IntCoordinateParameterRing := X (Sum.inl (Fin.natAdd 4 i))

def zZ (j : Fin 9) : IntCoordinateParameterRing := X (Sum.inr j)

def QuadraticCoeffIndex (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 2 else 3

def LinearCoeffIndex (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 1 else 4

def fz (i : Fin 4) : IntCoordinateParameterRing := C 3 * xZ i ^ 2 + C 2 * zZ (QuadraticCoeffIndex i) * xZ i + zZ (LinearCoeffIndex i)

def dZ (i : Fin 4) : Derivation ℤ IntCoordinateParameterRing IntCoordinateParameterRing :=
  (C 2 * yZ i) • pderiv (Sum.inl (Fin.castAdd 4 i)) + fz i • pderiv (Sum.inl (Fin.natAdd 4 i))

def intDirectionalDerivation (v : Fin 4 → ℤ) : Derivation ℤ IntCoordinateParameterRing IntCoordinateParameterRing := ∑ i, v i • dZ i

def chi {K1 : Type} [Field K1] (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : IntCoordinateParameterRing →ₐ[ℤ] Pol :=
  aeval (Sum.elim (fun k => X k) (fun j => C (ι (hvec l1 r j))))

lemma cast_ne_nat (i j : Fin 4) : Fin.castAdd 4 i ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma nat_ne_cast (i j : Fin 4) : Fin.natAdd 4 i ≠ Fin.castAdd 4 j := fun h => cast_ne_nat j i h.symm


section Gen

variable {l : ℂ} {Λ : Lat l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma fc_three_eq_fc_two : Λ.fc 3 = Λ.fc 2 := by simp [Lat.fc, Lat.blk]

lemma aeval_derivative_fc (H : Hyp Λ ℓ K1 ι l1 r) (i : Fin 4) :
    Polynomial.aeval (xv i) (Polynomial.derivative (Λ.fc i)) =
      C 3 * xv i ^ 2 + C 2 * C (ι (hvec l1 r (QuadraticCoeffIndex i))) * xv i + C (ι (hvec l1 r (LinearCoeffIndex i))) := by
  have h01 : ∀ j : Fin 4, (j : ℕ) < 2 → Λ.fc j = IsogenyEstimate.f l := by
    intro j hj
    have : Λ.blk j = Λ.L1 := by simp [Lat.blk, hj]
    simp only [Lat.fc, this, Λ.legendre]
  have hf : ∀ j, Polynomial.aeval (xv j) (Polynomial.derivative (IsogenyEstimate.f l)) =
      C 3 * xv j ^ 2 + C 2 * C (-(1 + l)) * xv j + C l := by
    intro j
    simp only [IsogenyEstimate.f, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_C, map_add, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_zero, MvPolynomial.algebraMap_eq, map_neg]
    simp only [C_mul, C_add, C_1, C_neg, map_ofNat]
    ring
  have hg : ∀ j, Polynomial.aeval (xv j) (Polynomial.derivative (Λ.fc 2)) =
      C 3 * xv j ^ 2 + C 2 * C (ι (-(r 0 + r 1 + r 2))) * xv j +
        C (ι (r 0 * r 1 + r 0 * r 2 + r 1 * r 2)) := by
    intro j
    rw [H.hg, Fin.prod_univ_three]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_zero, MvPolynomial.algebraMap_eq, map_neg, map_one]
    simp only [C_mul, C_add, C_neg, map_ofNat]
    ring
  fin_cases i
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, h01 0 (by decide), hf]
    simp [QuadraticCoeffIndex, LinearCoeffIndex, hvec, H.hl]
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, h01 1 (by decide), hf]
    simp [QuadraticCoeffIndex, LinearCoeffIndex, hvec, H.hl]
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, hg]
    simp [QuadraticCoeffIndex, LinearCoeffIndex, hvec]
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, fc_three_eq_fc_two, hg]
    simp [QuadraticCoeffIndex, LinearCoeffIndex, hvec]

end Gen

lemma derivation_finset_sum_apply₃ {R A M : Type} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] {κ : Type} (s : Finset κ) (D : κ → Derivation R A M) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

section Gen2

variable {l : ℂ} {Λ : Lat l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma dZv_x (v : Fin 4 → ℤ) (i : Fin 4) : intDirectionalDerivation v (xZ i) = C (v i) * (C 2 * yZ i) := by
  fin_cases i <;> simp [intDirectionalDerivation, dZ, xZ, derivation_finset_sum_apply₃, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma dZv_y (v : Fin 4 → ℤ) (i : Fin 4) : intDirectionalDerivation v (yZ i) = C (v i) * fz i := by
  fin_cases i <;> simp [intDirectionalDerivation, dZ, yZ, derivation_finset_sum_apply₃, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma dZv_z (v : Fin 4 → ℤ) (j : Fin 9) : intDirectionalDerivation v (zZ j) = 0 := by
  simp [intDirectionalDerivation, dZ, zZ, derivation_finset_sum_apply₃, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma dv_xv_eq_smul (w : Fin 4 → ℂ) (i : Fin 4) : Λ.dv w (xv i) = w i • (2 * yv i) := by
  fin_cases i <;> simp [Lat.dv, Lat.dI, xv, derivation_finset_sum_apply₃, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma dv_yv_eq_smul (w : Fin 4 → ℂ) (i : Fin 4) :
    Λ.dv w (yv i) = w i • Polynomial.aeval (xv i) (Polynomial.derivative (Λ.fc i)) := by
  fin_cases i <;> simp [Lat.dv, Lat.dI, yv, derivation_finset_sum_apply₃, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma directionalDerivation_C₂ (w : Fin 4 → ℂ) (c : ℂ) : Λ.dv w (C c) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]
  exact Derivation.map_algebraMap _ _

end Gen2

section Chi

variable {l : ℂ} {Λ : Lat l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma intCast_pol (a : ℤ) : ((a : Pol)) = C (a : ℂ) := (map_intCast (C : ℂ →+* Pol) a).symm

omit [NumberField K1] in
lemma chi_X_inl (k : Fin 8) : chi ι l1 r (X (Sum.inl k)) = X k := by simp [chi]

omit [NumberField K1] in
lemma chi_X_inr (j : Fin 9) : chi ι l1 r (X (Sum.inr j)) = C (ι (hvec l1 r j)) := by simp [chi]

lemma fin8_cases (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  fin_cases k <;> decide

omit [NumberField K1] in
lemma chi_C (a : ℤ) : chi ι l1 r (C a) = C (a : ℂ) := by
  rw [chi, aeval_C, eq_intCast, intCast_pol]

lemma chi_gen (H : Hyp Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (s : Fin 8 ⊕ Fin 9) :
    chi ι l1 r (intDirectionalDerivation v (X s)) = Λ.dv (fun i => (v i : ℂ)) (chi ι l1 r (X s)) := by
  rcases s with k | j
  · rcases fin8_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change chi ι l1 r (intDirectionalDerivation v (xZ i)) = Λ.dv _ (chi ι l1 r (xZ i))
      have hx : chi ι l1 r (xZ i) = xv i := by simp [chi, xZ, xv]
      rw [dZv_x, hx, dv_xv_eq_smul]
      simp [chi, yZ, yv, smul_eq_C_mul, chi_C]
    · change chi ι l1 r (intDirectionalDerivation v (yZ i)) = Λ.dv _ (chi ι l1 r (yZ i))
      have hy : chi ι l1 r (yZ i) = yv i := by simp [chi, yZ, yv]
      rw [dZv_y, hy, dv_yv_eq_smul, aeval_derivative_fc H]
      simp [chi, fz, xZ, zZ, xv, smul_eq_C_mul, chi_C, map_ofNat]
      ring
  · change chi ι l1 r (intDirectionalDerivation v (zZ j)) = Λ.dv _ (chi ι l1 r (zZ j))
    have hz : chi ι l1 r (zZ j) = C (ι (hvec l1 r j)) := by simp [chi, zZ]
    rw [dZv_z, map_zero, hz, directionalDerivation_C₂]

lemma chi_dZv (H : Hyp Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (P : IntCoordinateParameterRing) :
    chi ι l1 r (intDirectionalDerivation v P) = Λ.dv (fun i => (v i : ℂ)) (chi ι l1 r P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : (C a : IntCoordinateParameterRing) = algebraMap ℤ IntCoordinateParameterRing a := rfl
    rw [e, Derivation.map_algebraMap, map_zero, ← e, chi_C, directionalDerivation_C₂]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, chi_gen H v s]

lemma chi_iter (H : Hyp Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (k : ℕ) (P : IntCoordinateParameterRing) :
    chi ι l1 r ((⇑(intDirectionalDerivation v))^[k] P) = (⇑(Λ.dv (fun i => (v i : ℂ))))^[k] (chi ι l1 r P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', chi_dZv H, ih]

def abscissaVariableEmbedding : Fin 4 → Fin 8 ⊕ Fin 9 := fun i => Sum.inl (Fin.castAdd 4 i)

lemma chi_rename (F : MvPolynomial (Fin 4) ℤ) :
    chi ι l1 r (rename abscissaVariableEmbedding F) = abscissaPolynomialInclusion (MvPolynomial.map (Int.castRingHom ℂ) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [chi_C, abscissaPolynomialInclusion]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, rename_X, map_X, abscissaVariableEmbedding, chi_X_inl]
    simp [abscissaPolynomialInclusion]

lemma aeval_chi (P : IntCoordinateParameterRing) :
    aeval Λ.p0 (chi ι l1 r P) = aeval (Sum.elim Λ.p0 (fun j => ι (hvec l1 r j))) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [chi_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, hp]
    rcases s with k | j
    · rw [chi_X_inl, aeval_X, aeval_X]; rfl
    · rw [chi_X_inr, aeval_C, aeval_X]; rfl

end Chi

section Half

variable {l : ℂ} {Λ : Lat l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma half_deriv (L : PeriodPair) (w : ℂ) (hw : w ∈ L.lattice) :
    L.derivWeierstrassP (w / 2) = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe (w / 2) ⟨w, hw⟩
  have h2 := L.derivWeierstrassP_neg (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination (-1 / 2 : ℂ) * h1

lemma half_root (L : PeriodPair) (c w : ℂ) (hw : w ∈ L.lattice) (hn : w / 2 ∉ L.lattice) :
    (shiftedWeierstrassCubic L c).eval (L.weierstrassP (w / 2) - c / 3) = 0 := by
  have h := L.derivWeierstrassP_sq (w / 2) hn
  rw [half_deriv L w hw] at h
  simp only [shiftedWeierstrassCubic, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * h

lemma varpi_mem (i : Fin 4) : Λ.varpi i ∈ (Λ.blk i).lattice ∧ Λ.varpi i / 2 ∉ (Λ.blk i).lattice := by
  fin_cases i <;>
    simp [Lat.varpi, Lat.blk, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice,
      PeriodPair.ω₁_div_two_notMem_lattice, PeriodPair.ω₂_div_two_notMem_lattice]

lemma p0_y (i : Fin 4) : Λ.p0 (Fin.natAdd 4 i) = 0 := by
  simp only [Lat.p0, Lat.psi, Fin.addCases_right, Lat.yz]
  rw [half_deriv _ _ (varpi_mem i).1, zero_div]

lemma p0_x_root (i : Fin 4) : (Λ.fc i).eval (Λ.p0 (Fin.castAdd 4 i)) = 0 := by
  simp only [Lat.p0, Lat.psi, Fin.addCases_left, Lat.xz, Lat.fc]
  exact half_root _ _ _ (varpi_mem i).1 (varpi_mem i).2

def IsZeroOrVariable (s : MvPolynomial (Fin 9) ℤ) : Prop := s = 0 ∨ ∃ j, s = X j

lemma p0_x (H : Hyp Λ ℓ K1 ι l1 r) (i : Fin 4) :
    ∃ s : MvPolynomial (Fin 9) ℤ, IsZeroOrVariable s ∧ Λ.p0 (Fin.castAdd 4 i) = ι (aeval (hvec l1 r) s) := by
  have hr := p0_x_root (Λ := Λ) i
  set x := Λ.p0 (Fin.castAdd 4 i)
  by_cases hi : (i : ℕ) < 2
  · have hf : Λ.fc i = IsogenyEstimate.f l := by
      have : Λ.blk i = Λ.L1 := by simp [Lat.blk, hi]
      simp only [Lat.fc, this, Λ.legendre]
    rw [hf] at hr
    simp only [IsogenyEstimate.f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨0, Or.inl rfl, by simp [h]⟩
    · exact ⟨X 0, Or.inr ⟨0, rfl⟩, by simp [h, hvec]⟩
    · exact ⟨X 1, Or.inr ⟨1, rfl⟩, by simp [h, hvec, H.hl]⟩
  · have hf : Λ.fc i = Λ.fc 2 := by
      have h1 : Λ.blk i = Λ.L2 := by simp [Lat.blk, hi]
      have h2 : Λ.blk 2 = Λ.L2 := by simp [Lat.blk]
      simp only [Lat.fc, h1, h2]
    rw [hf, H.hg, Polynomial.eval_prod, Fin.prod_univ_three] at hr
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
      sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨X 6, Or.inr ⟨6, rfl⟩, by simp [h, hvec]⟩
    · exact ⟨X 7, Or.inr ⟨7, rfl⟩, by simp [h, hvec]⟩
    · exact ⟨X 8, Or.inr ⟨8, rfl⟩, by simp [h, hvec]⟩

end Half

section GamEq

variable {l : ℂ} {Λ : Lat l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

def vz (Λ : Lat l) (a : ℕ) : Fin 4 → ℤ :=
  ![Λ.M 0 0 + a * Λ.M 0 1, Λ.M 1 0 + a * Λ.M 1 1, 1, a]

lemma w_eq (a : ℕ) : Λ.w1 + (a : ℂ) • Λ.w2 = fun i => ((vz Λ a i : ℤ) : ℂ) := by
  funext i
  fin_cases i <;> simp [Lat.w1, Lat.w2, Lat.Mw, vz]

lemma ring_aeval {σ : Type} (x : σ → K1) (Q : MvPolynomial σ ℤ) :
    ι (aeval x Q) = aeval (fun j => ι (x j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, aeval_X]

theorem gam_eq (H : Hyp Λ ℓ K1 ι l1 r) (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) :
    ∃ lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ, (∀ s, IsZeroOrVariable (lam s)) ∧
      gam Λ F a k = ι (aeval (hvec l1 r) (bind₁ lam ((⇑(intDirectionalDerivation (vz Λ a)))^[k] (rename abscissaVariableEmbedding F)))) := by
  choose sel hsel hval using p0_x H
  let lx : Fin (4 + 4) → MvPolynomial (Fin 9) ℤ := Fin.addCases sel (fun _ => 0)
  let lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ := Sum.elim lx X
  have hx : ∀ k : Fin 8, Sum.elim Λ.p0 (fun j => ι (hvec l1 r j)) (Sum.inl k) =
      aeval (fun j => ι (hvec l1 r j)) (lam (Sum.inl k)) := by
    intro k
    rcases fin8_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
      rw [hval i, ring_aeval]
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right, map_zero]
      exact p0_y i
  refine ⟨lam, ?_, ?_⟩
  · rintro (k | j)
    · rcases fin8_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
        exact hsel i
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right]
        exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  · unfold gam
    rw [w_eq, ← chi_rename (ι := ι) (l1 := l1) (r := r), ← chi_iter H, aeval_chi, ring_aeval,
      aeval_bind₁]
    have e : Sum.elim Λ.p0 (fun j => ι (hvec l1 r j)) =
        fun s => aeval (fun j => ι (hvec l1 r j)) (lam s) := by
      funext s
      rcases s with k | j
      · exact hx k
      · simp [lam]
    rw [e]

end GamEq

end

end IsogenyEstimate.TranscendenceArgument.IntegerDerivationLift
