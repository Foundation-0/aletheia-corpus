/- Reading edition
Sets up auxiliary coordinates and derivation restriction, elementary degree bounds and a
large exponent inequality, then combines differential lifting with logarithmic data to
produce a bounded theta comparison statement.
-/

import Mathlib
import P.AdditionalResults.M.ModularLevelAndWeakSpecialization

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.C

open ModularUnlikelyIntersections ModularFiniteness EffectiveZilberPink MvPolynomial
open TorusUnlikelyIntersections (rangeTrDeg)

noncomputable section

abbrev AuxCoordIndex (n : ℕ) : Type := (Fin n × Fin 9) ⊕ Option (Fin n)

def auxCoords {n : ℕ} (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (g : Fin n → Fin 4 → ℂ) : AuxCoordIndex n → ℂ :=
  Sum.elim (fun p => ![t p.1, P p.1, Q p.1, R p.1, jInvariantFromQR Q R p.1, g p.1 0, g p.1 1, g p.1 2, g p.1 3] p.2) w

def restrictDerivation9 {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) : Derivation K ℂ ℂ where
  toFun := D
  map_add' := D.map_add
  map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by
    have h0 : D (c : ℂ) = 0 := D.map_algebraMap (⟨c, h c.2⟩ : k)
    rw [Derivation.leibniz, h0]
    simp
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem restrictDerivation_apply3 {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) (z : ℂ) :
    restrictDerivation9 h D z = D z := rfl

section DegreeBound4
variable {σ R : Type} [CommRing R]
theorem totalDegree_sub_le_of_le2 {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p - q).totalDegree ≤ a := (totalDegree_sub p q).trans (max_le hp hq)
theorem totalDegree_add_le_of_le {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p + q).totalDegree ≤ a := (totalDegree_add p q).trans (max_le hp hq)
theorem totalDegree_mul_le_of_le {p q : MvPolynomial σ R} (a b : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b)
    (h : a + b ≤ c) : (p * q).totalDegree ≤ c := (totalDegree_mul p q).trans ((add_le_add hp hq).trans h)
theorem totalDegree_pow_le_of_le {p : MvPolynomial σ R} (a m : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (h : m * a ≤ c) :
    (p ^ m).totalDegree ≤ c := (totalDegree_pow p m).trans ((Nat.mul_le_mul_left m hp).trans h)
theorem totalDegree_X_le2 [Nontrivial R] (j : σ) {c : ℕ} (h : 1 ≤ c) : (X j : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_X]
  exact h
theorem totalDegree_C_le2 (r : R) {c : ℕ} : (C r : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_C]
  exact Nat.zero_le _
end DegreeBound4

theorem degree_exponent_bound (n δ : ℕ) (hδ : 2 ≤ δ) :
    (δ + 2 * (10 * n + 1) + 4) ^ (4 * (2 * (10 * n + 1)) + 8) ^ 2 ^ (2 * (10 * n + 1)) ≤ δ ^ ex n := by
  have h2 : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  set a := 2 * (10 * n + 1) with ha
  have hDeltaPos : 0 < δ := by omega
  have hB : δ + a + 4 ≤ δ ^ (a + 5) := by
    have h3 : a + 4 + 1 ≤ 2 ^ (a + 4) := h2 _
    calc δ + a + 4 ≤ δ * (a + 5) := by nlinarith
      _ ≤ δ * 2 ^ (a + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ δ * δ ^ (a + 4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ _)
      _ = δ ^ (a + 5) := by ring
  have hn := h2 n
  have hc : 4 * a + 8 ≤ 2 ^ (n + 7) := by
    rw [pow_add]
    norm_num
    omega
  have hE : (4 * a + 8) ^ 2 ^ a ≤ 2 ^ ((n + 7) * 2 ^ a) := by
    rw [pow_mul 2 (n + 7) (2 ^ a)]
    exact Nat.pow_le_pow_left hc _
  have hd : (n + 7) * (2 ^ a + 1) ≤ 2 ^ 2 ^ (n + 8) := by
    have h4 : n + 7 ≤ 2 ^ (n + 3) := by rw [pow_add]; norm_num; omega
    have h5 : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := a)
      omega
    have hNLe : n + 3 + (a + 1) ≤ 2 ^ (n + 8) := by rw [pow_add]; norm_num; omega
    calc (n + 7) * (2 ^ a + 1) ≤ 2 ^ (n + 3) * 2 ^ (a + 1) := Nat.mul_le_mul h4 h5
      _ = 2 ^ (n + 3 + (a + 1)) := (pow_add 2 (n + 3) (a + 1)).symm
      _ ≤ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) hNLe
  have hex : EffectiveModularRelations.ex n = 2 ^ 2 ^ 2 ^ (n + 8) := rfl
  calc (δ + a + 4) ^ (4 * a + 8) ^ 2 ^ a ≤ (δ ^ (a + 5)) ^ (4 * a + 8) ^ 2 ^ a := Nat.pow_le_pow_left hB _
    _ = δ ^ ((a + 5) * (4 * a + 8) ^ 2 ^ a) := by rw [← pow_mul]
    _ ≤ δ ^ EffectiveModularRelations.ex n := Nat.pow_le_pow_right hDeltaPos (by
        rw [hex]
        calc (a + 5) * (4 * a + 8) ^ 2 ^ a ≤ 2 ^ (n + 7) * 2 ^ ((n + 7) * 2 ^ a) := Nat.mul_le_mul (by omega) hE
          _ = 2 ^ ((n + 7) * (2 ^ a + 1)) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) hd)

theorem weakLift_of_differential_and_log (hSizeControl2 : BoundedDifferentialLift) (hLogBound47 : LogarithmExistence) : WeakDifferentialSpecialization := by
  intro n δ K k x J T1 I hI pos hδ
  classical
  have hPos := pos.left_independent_input_proof
  have hKc : Countable K :=
    Function.Injective.countable (f := fun c : K => (⟨c, hI c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨D, t, P, Q, R, w, a, g, hxr, hper⟩ := hLogBound47 n k x J T1 I pos
  have hcard : 2 * Fintype.card (AuxCoordIndex n) ≤ 2 * (10 * n + 1) := by
    simp only [AuxCoordIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    omega
  obtain ⟨baseField, η, D', hDeriv, hδ1, hDPrimeSpec⟩ := hSizeControl2 K (AuxCoordIndex n) (2 * (10 * n + 1)) (δ + 2 * (10 * n + 1) + 4)
    (auxCoords t P Q R w g) (restrictDerivation9 hI D) hKc hcard (by omega) (by omega)
  obtain ⟨constField, D'', hC, hSpecAux, hConstMap, hDBound⟩ := EffectiveModularRelations.R.exists_alg_closed_constant_field D'
  set y := auxCoords t P Q R w g with hyDef2
  set etaExt : AuxCoordIndex n ⊕ AuxCoordIndex n → ℂ := Sum.elim η fun j => D' (η j) with hBoxLeft
  set yExt : AuxCoordIndex n ⊕ AuxCoordIndex n → ℂ := Sum.elim y fun j => restrictDerivation9 hI D (y j) with hZSqLower
  have fwd : ∀ G : MvPolynomial (AuxCoordIndex n ⊕ AuxCoordIndex n) K, G.totalDegree ≤ 4 → aeval yExt G = 0 → aeval etaExt G = 0 :=
    fun G hG hz => hDPrimeSpec.2.1 G (hG.trans (by omega)) hz
  have bwd : ∀ G : MvPolynomial (AuxCoordIndex n ⊕ AuxCoordIndex n) K, aeval etaExt G = 0 → aeval yExt G = 0 := fun G hz => hDPrimeSpec.1 G hz
  let varX : AuxCoordIndex n → MvPolynomial (AuxCoordIndex n ⊕ AuxCoordIndex n) K := fun j => X (Sum.inl j)
  let dX : AuxCoordIndex n → MvPolynomial (AuxCoordIndex n ⊕ AuxCoordIndex n) K := fun j => X (Sum.inr j)
  have hEvalVar : ∀ j, aeval etaExt (varX j) = η j := fun j => by simp [varX, etaExt]
  have hEvalDX : ∀ j, aeval etaExt (dX j) = D' (η j) := fun j => by simp [dX, etaExt]
  have hEvalVarY : ∀ j, aeval yExt (varX j) = y j := fun j => by simp [varX, yExt]
  have hEvalDXY : ∀ j, aeval yExt (dX j) = D (y j) := fun j => by simp [dX, yExt, restrictDerivation_apply3]
  let coordIdx : Fin n → Fin 9 → AuxCoordIndex n := fun i e => Sum.inl (i, e)
  have hCoords : ∀ i, y (coordIdx i 0) = t i ∧ y (coordIdx i 1) = P i ∧ y (coordIdx i 2) = Q i ∧ y (coordIdx i 3) = R i ∧
      y (coordIdx i 4) = jInvariantFromQR Q R i ∧ y (coordIdx i 5) = g i 0 ∧ y (coordIdx i 6) = g i 1 ∧ y (coordIdx i 7) = g i 2 ∧
      y (coordIdx i 8) = g i 3 := fun i => by simp [hyDef2, auxCoords, coordIdx]
  have hYInr : ∀ o, y (Sum.inr o) = w o := fun o => rfl
  have hCubeNeSquare : ∀ i, η (coordIdx i 2) ^ 3 ≠ η (coordIdx i 3) ^ 2 := by
    intro i h0
    have h1 := bwd (varX (coordIdx i 2) ^ 3 - varX (coordIdx i 3) ^ 2) (by
      simp only [map_sub, map_pow, hEvalVar]
      rw [h0, sub_self])
    simp only [map_sub, map_pow, hEvalVarY, (hCoords i).2.2.1, (hCoords i).2.2.2.1] at h1
    exact (hper i).1.1 (sub_eq_zero.mp h1)
  have hDNeZero : ∀ i, i ∉ J → D' (η (coordIdx i 0)) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (dX (coordIdx i 0)) (by rw [hEvalDX]; exact h0)
    rw [hEvalDXY, (hCoords i).1] at h1
    exact hi (((hper i).2.1).mp h1)
  have hLinNe : ∀ i, i ∉ J → η (coordIdx i 7) * η (Sum.inr (a i)) + η (coordIdx i 8) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (varX (coordIdx i 7) * varX (Sum.inr (a i)) + varX (coordIdx i 8)) (by
      simp only [map_add, map_mul, hEvalVar]
      exact h0)
    simp only [map_add, map_mul, hEvalVarY, (hCoords i).2.2.2.2.2.2.2.1, (hCoords i).2.2.2.2.2.2.2.2, hYInr] at h1
    exact ((hper i).2.2.2 hi).2.1 h1
  have hx' : ∀ i, η (coordIdx i 4) * (η (coordIdx i 2) ^ 3 - η (coordIdx i 3) ^ 2) - 1728 * η (coordIdx i 2) ^ 3 = 0 := by
    intro i
    have hRelation : (varX (coordIdx i 4) * (varX (coordIdx i 2) ^ 3 - varX (coordIdx i 3) ^ 2) -
        MvPolynomial.C 1728 * varX (coordIdx i 2) ^ 3).totalDegree ≤ 4 := by
      apply totalDegree_sub_le_of_le2
      · refine totalDegree_mul_le_of_le 1 3 (totalDegree_X_le2 _ le_rfl) ?_ le_rfl
        exact totalDegree_sub_le_of_le2 (totalDegree_pow_le_of_le 1 3 (totalDegree_X_le2 _ le_rfl) le_rfl) (totalDegree_pow_le_of_le 1 2 (totalDegree_X_le2 _ le_rfl) (by norm_num))
      · exact totalDegree_mul_le_of_le 0 3 (totalDegree_C_le2 _) (totalDegree_pow_le_of_le 1 3 (totalDegree_X_le2 _ le_rfl) le_rfl) (by norm_num)
    have hz : aeval yExt (varX (coordIdx i 4) * (varX (coordIdx i 2) ^ 3 - varX (coordIdx i 3) ^ 2) -
        MvPolynomial.C 1728 * varX (coordIdx i 2) ^ 3) = 0 := by
      simp only [map_sub, map_mul, map_pow, hEvalVarY, aeval_C, (hCoords i).2.2.1, (hCoords i).2.2.2.1, (hCoords i).2.2.2.2.1]
      have hDiscNe : Q i ^ 3 - R i ^ 2 ≠ 0 := sub_ne_zero.mpr (hper i).1.1
      rw [jInvariantFromQR, div_mul_cancel₀ _ hDiscNe]
      have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
      simp only [IntermediateField.algebraMap_apply, e]
      ring
    have h1 := fwd _ hRelation hz
    simp only [map_sub, map_mul, map_pow, hEvalVar, aeval_C, IntermediateField.algebraMap_apply] at h1
    have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
    rw [e] at h1
    exact h1
  have hCastFour : ((4 : K) : ℂ) = 4 := map_ofNat (algebraMap K ℂ) 4
  have hCastSix : ((6 : K) : ℂ) = 6 := map_ofNat (algebraMap K ℂ) 6
  have r1 : ∀ i, D' (η (coordIdx i 1)) = D' (η (coordIdx i 0)) * (η (coordIdx i 1) ^ 2 - η (coordIdx i 2)) := by
    intro i
    have h1 := fwd (dX (coordIdx i 1) - dX (coordIdx i 0) * (varX (coordIdx i 1) ^ 2 - varX (coordIdx i 2)))
      (totalDegree_sub_le_of_le2 (totalDegree_X_le2 _ (by norm_num)) (totalDegree_mul_le_of_le 1 2 (totalDegree_X_le2 _ le_rfl)
        (totalDegree_sub_le_of_le2 (totalDegree_pow_le_of_le 1 2 (totalDegree_X_le2 _ le_rfl) le_rfl) (totalDegree_X_le2 _ (by norm_num))) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, hEvalVarY, hEvalDXY, (hCoords i).1, (hCoords i).2.1, (hCoords i).2.2.1]
        rw [(hper i).1.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, hEvalVar, hEvalDX] at h1
    exact sub_eq_zero.mp h1
  have r2 : ∀ i, D' (η (coordIdx i 2)) = D' (η (coordIdx i 0)) * (4 * (η (coordIdx i 1) * η (coordIdx i 2) - η (coordIdx i 3))) := by
    intro i
    have h1 := fwd (dX (coordIdx i 2) - dX (coordIdx i 0) * (MvPolynomial.C 4 * (varX (coordIdx i 1) * varX (coordIdx i 2) - varX (coordIdx i 3))))
      (totalDegree_sub_le_of_le2 (totalDegree_X_le2 _ (by norm_num)) (totalDegree_mul_le_of_le 1 2 (totalDegree_X_le2 _ le_rfl)
        (totalDegree_mul_le_of_le 0 2 (totalDegree_C_le2 _) (totalDegree_sub_le_of_le2 (totalDegree_mul_le_of_le 1 1 (totalDegree_X_le2 _ le_rfl) (totalDegree_X_le2 _ le_rfl) le_rfl) (totalDegree_X_le2 _ (by norm_num)))
          le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, hEvalVarY, hEvalDXY, aeval_C, IntermediateField.algebraMap_apply, hCastFour,
          (hCoords i).1, (hCoords i).2.1, (hCoords i).2.2.1, (hCoords i).2.2.2.1]
        rw [(hper i).1.2.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, hEvalVar, hEvalDX, aeval_C, IntermediateField.algebraMap_apply, hCastFour] at h1
    exact sub_eq_zero.mp h1
  have hDQ : ∀ i, D' (η (coordIdx i 3)) = D' (η (coordIdx i 0)) * (6 * (η (coordIdx i 1) * η (coordIdx i 3) - η (coordIdx i 2) ^ 2)) := by
    intro i
    have h1 := fwd (dX (coordIdx i 3) - dX (coordIdx i 0) * (MvPolynomial.C 6 * (varX (coordIdx i 1) * varX (coordIdx i 3) - varX (coordIdx i 2) ^ 2)))
      (totalDegree_sub_le_of_le2 (totalDegree_X_le2 _ (by norm_num)) (totalDegree_mul_le_of_le 1 2 (totalDegree_X_le2 _ le_rfl)
        (totalDegree_mul_le_of_le 0 2 (totalDegree_C_le2 _) (totalDegree_sub_le_of_le2 (totalDegree_mul_le_of_le 1 1 (totalDegree_X_le2 _ le_rfl) (totalDegree_X_le2 _ le_rfl) le_rfl)
          (totalDegree_pow_le_of_le 1 2 (totalDegree_X_le2 _ le_rfl) le_rfl)) le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, hEvalVarY, hEvalDXY, aeval_C, IntermediateField.algebraMap_apply, hCastSix,
          (hCoords i).1, (hCoords i).2.1, (hCoords i).2.2.1, (hCoords i).2.2.2.1]
        rw [(hper i).1.2.2.2]
        ring)
    simp only [map_sub, map_mul, map_pow, hEvalVar, hEvalDX, aeval_C, IntermediateField.algebraMap_apply, hCastSix] at h1
    exact sub_eq_zero.mp h1
  have hg' : ∀ i (e : Fin 4), D' (η (coordIdx i (e.natAdd 5))) = 0 := by
    intro i e
    have h1 := fwd (dX (coordIdx i (e.natAdd 5))) (totalDegree_X_le2 _ (by norm_num)) (by
      rw [hEvalDXY]
      fin_cases e
      · show D (y (coordIdx i 5)) = 0
        rw [(hCoords i).2.2.2.2.2.1]; exact (hper i).2.2.1 0
      · show D (y (coordIdx i 6)) = 0
        rw [(hCoords i).2.2.2.2.2.2.1]; exact (hper i).2.2.1 1
      · show D (y (coordIdx i 7)) = 0
        rw [(hCoords i).2.2.2.2.2.2.2.1]; exact (hper i).2.2.1 2
      · show D (y (coordIdx i 8)) = 0
        rw [(hCoords i).2.2.2.2.2.2.2.2]; exact (hper i).2.2.1 3)
    rwa [hEvalDX] at h1
  have hScaledEq2 : ∀ i, i ∉ J → η (coordIdx i 0) * (η (coordIdx i 7) * η (Sum.inr (a i)) + η (coordIdx i 8)) =
      η (coordIdx i 5) * η (Sum.inr (a i)) + η (coordIdx i 6) := by
    intro i hi
    have h1 := fwd (varX (coordIdx i 0) * (varX (coordIdx i 7) * varX (Sum.inr (a i)) + varX (coordIdx i 8)) -
        (varX (coordIdx i 5) * varX (Sum.inr (a i)) + varX (coordIdx i 6)))
      (totalDegree_sub_le_of_le2 (totalDegree_mul_le_of_le 1 2 (totalDegree_X_le2 _ le_rfl) (totalDegree_add_le_of_le (totalDegree_mul_le_of_le 1 1 (totalDegree_X_le2 _ le_rfl) (totalDegree_X_le2 _ le_rfl) le_rfl)
        (totalDegree_X_le2 _ (by norm_num))) (by norm_num))
        (totalDegree_add_le_of_le (totalDegree_mul_le_of_le 1 1 (totalDegree_X_le2 _ le_rfl) (totalDegree_X_le2 _ le_rfl) (by norm_num)) (totalDegree_X_le2 _ (by norm_num))))
      (by
        simp only [map_sub, map_mul, map_add, hEvalVarY, hYInr, (hCoords i).1, (hCoords i).2.2.2.2.2.1, (hCoords i).2.2.2.2.2.2.1,
          (hCoords i).2.2.2.2.2.2.2.1, (hCoords i).2.2.2.2.2.2.2.2]
        rw [((hper i).2.2.2 hi).2.2]
        ring)
    simp only [map_sub, map_mul, map_add, hEvalVar] at h1
    exact sub_eq_zero.mp h1
  have hx0 : ∀ i, i ∈ J → D' (η (coordIdx i 4)) = 0 := by
    intro i hi
    obtain ⟨C0, -, hConstSpec, -⟩ := EffectiveModularRelations.R.exists_alg_closed_constant_field D
    have hDtZero : D (t i) = 0 := ((hper i).2.1).mpr hi
    have hQConst : Q i ∈ C0 := (hConstSpec _).mpr (by rw [(hper i).1.2.2.1, hDtZero, zero_mul])
    have hRConst : R i ∈ C0 := (hConstSpec _).mpr (by rw [(hper i).1.2.2.2, hDtZero, zero_mul])
    have hxm : jInvariantFromQR Q R i ∈ C0 := by
      rw [jInvariantFromQR]
      exact div_mem (mul_mem (ofNat_mem C0 1728) (pow_mem hQConst 3)) (sub_mem (pow_mem hQConst 3) (pow_mem hRConst 2))
    have h1 := fwd (dX (coordIdx i 4)) (totalDegree_X_le2 _ (by norm_num)) (by
      rw [hEvalDXY, (hCoords i).2.2.2.2.1]
      exact (hConstSpec _).mp hxm)
    rwa [hEvalDX] at h1
  have hc := EffectiveModularRelations.R.boundedSpecialization_comp (f := fun i : Fin n => (Sum.inl (coordIdx i 4) : AuxCoordIndex n ⊕ AuxCoordIndex n))
    (fun i j h => by simpa [coordIdx] using h) hDPrimeSpec
  have e1 : (etaExt ∘ fun i : Fin n => (Sum.inl (coordIdx i 4) : AuxCoordIndex n ⊕ AuxCoordIndex n)) = fun i => η (coordIdx i 4) := rfl
  have e2 : (yExt ∘ fun i : Fin n => (Sum.inl (coordIdx i 4) : AuxCoordIndex n ⊕ AuxCoordIndex n)) = jInvariantFromQR Q R :=
    funext fun i => (hCoords i).2.2.2.2.1
  rw [e1, e2] at hc
  refine ⟨baseField, constField, D'', fun i => η (coordIdx i 0), fun i => η (coordIdx i 1), fun i => η (coordIdx i 2), fun i => η (coordIdx i 3),
    fun o => η (Sum.inr o), a, fun i => η (coordIdx i 4), hδ1.trans (degree_exponent_bound n δ hδ), ?_, hDBound, ?_, ?_, ?_, ?_,
    hCubeNeSquare, ?_, ?_, ?_⟩
  · intro z
    rw [hC z, hSpecAux]
  · intro c
    exact (hC _).mpr (D'.map_algebraMap c)
  · refine ⟨fun G hG => ?_, fun G hd hG => ?_, hc.2.2⟩
    · have h1 := hc.1 G hG
      have h2 := (hxr (MvPolynomial.map (IntermediateField.inclusion hI : K →+* k) G)).mp
        (by rw [ModularFiniteness.Z.GenericPoints.aeval_map_inclusion]; exact h1)
      rwa [ModularFiniteness.Z.GenericPoints.aeval_map_inclusion] at h2
    · have h1 := (hxr (MvPolynomial.map (IntermediateField.inclusion hI : K →+* k) G)).mpr
        (by rw [ModularFiniteness.Z.GenericPoints.aeval_map_inclusion]; exact hG)
      rw [ModularFiniteness.Z.GenericPoints.aeval_map_inclusion] at h1
      exact hc.2.1 G (hd.trans (by omega)) h1
  · funext i
    show η (coordIdx i 4) = 1728 * η (coordIdx i 2) ^ 3 / (η (coordIdx i 2) ^ 3 - η (coordIdx i 3) ^ 2)
    rw [eq_div_iff (sub_ne_zero.mpr (hCubeNeSquare i))]
    linear_combination hx' i
  · intro i hi
    rw [hSpecAux]
    exact hDNeZero i hi
  · intro i
    rw [hSpecAux]
    exact ⟨r1 i, r2 i, hDQ i⟩
  · intro i hi
    exact (hC _).mpr (hx0 i hi)
  · intro i hi
    refine ⟨((hper i).2.2.2 hi).1, ?_⟩
    have hMemAdjoin : ∀ e : Fin 4, η (coordIdx i (e.natAdd 5)) ∈ IntermediateField.adjoin constField {η (Sum.inr (a i))} := fun e =>
      IntermediateField.algebraMap_mem _ (⟨_, (hC _).mpr (hg' i e)⟩ : constField)
    have hSelfMem := IntermediateField.mem_adjoin_simple_self constField (η (Sum.inr (a i)))
    have ht : η (coordIdx i 0) = (η (coordIdx i 5) * η (Sum.inr (a i)) + η (coordIdx i 6)) /
        (η (coordIdx i 7) * η (Sum.inr (a i)) + η (coordIdx i 8)) := eq_div_of_mul_eq (hLinNe i hi) (hScaledEq2 i hi)
    show η (coordIdx i 0) ∈ _
    rw [ht]
    exact div_mem (add_mem (mul_mem (hMemAdjoin 0) hSelfMem) (hMemAdjoin 1)) (add_mem (mul_mem (hMemAdjoin 2) hSelfMem) (hMemAdjoin 3))

theorem boundedThetaComparison_of_inputs : BoundedDifferentialLift → RationalImageAndCanonicalHeightBound → LogarithmExistence → ExistsFrobFrameOperator → boundedThetaComparisonData := boundedThetaComparison_of_weak weakLift_of_differential_and_log

end

end EffectiveModularRelations.C
