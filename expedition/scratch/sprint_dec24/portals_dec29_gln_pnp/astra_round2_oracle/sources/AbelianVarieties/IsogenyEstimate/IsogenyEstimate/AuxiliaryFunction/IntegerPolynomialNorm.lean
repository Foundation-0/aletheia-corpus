import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.IntegerPolynomialLift
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.TranscendenceArgument.IntegerDerivationLift

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A IsogenyEstimate.G MvPolynomial

noncomputable section

lemma mvNorm_X' {σ : Type} (s : σ) : mvNorm (X s : MvPolynomial σ ℤ) = 1 := by
  rw [X, PolynomialNormAndLatticeGenerators.mvNorm_monomial]; rfl

lemma mvNorm_mul_mul_le {σ : Type} (a b c : MvPolynomial σ ℤ) : mvNorm (a * b * c) ≤ mvNorm a * mvNorm b * mvNorm c :=
  (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _).trans (Nat.mul_le_mul_right _ (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _))

lemma norm_fz (i : Fin 4) : mvNorm (fz i) ≤ 6 := by
  have h1 : mvNorm (C 3 * xZ i ^ 2) ≤ 3 := by
    refine (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _).trans ?_
    rw [PolynomialNormAndLatticeGenerators.mvNorm_C]
    have := PolynomialNormAndLatticeGenerators.mvNorm_pow_le (xZ i) 2
    rw [xZ, mvNorm_X', one_pow] at this
    rw [xZ]; simpa using Nat.mul_le_mul_left 3 this
  have h2 : mvNorm (C 2 * zZ (QuadraticCoeffIndex i) * xZ i) ≤ 2 := by
    refine (mvNorm_mul_mul_le _ _ _).trans ?_
    rw [PolynomialNormAndLatticeGenerators.mvNorm_C, zZ, xZ, mvNorm_X', mvNorm_X']; simp
  have h3 : mvNorm (zZ (LinearCoeffIndex i)) ≤ 1 := by rw [zZ, mvNorm_X']
  unfold fz
  refine (PolynomialNormAndLatticeGenerators.mvNorm_add_le _ _).trans ?_
  refine (Nat.add_le_add_right (PolynomialNormAndLatticeGenerators.mvNorm_add_le _ _) _).trans ?_
  omega

lemma deg_fz (i : Fin 4) : (fz i).totalDegree ≤ 2 := by
  unfold fz xZ zZ
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C]
    refine (Nat.zero_add _).le.trans ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    rw [totalDegree_C, totalDegree_X, totalDegree_X]
  · rw [totalDegree_X]; omega

lemma dZv_eq (v : Fin 4 → ℤ) (P : IntCoordinateParameterRing) :
    intDirectionalDerivation v P = ∑ i, C (v i) * (C 2 * yZ i * pderiv (Sum.inl (Fin.castAdd 4 i)) P +
      fz i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) := by
  simp only [intDirectionalDerivation, derivation_finset_sum_apply₃, Derivation.smul_apply, dZ, Derivation.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, ← eq_intCast C]

lemma norm_dZv (v : Fin 4 → ℤ) (P : IntCoordinateParameterRing) :
    mvNorm (intDirectionalDerivation v P) ≤ 8 * (∑ i, (v i).natAbs) * P.totalDegree * mvNorm P ∧
      (intDirectionalDerivation v P).totalDegree ≤ P.totalDegree + 2 := by
  have hp := IsogenyEstimate.G.G4pderiv_holds
  rw [dZv_eq]
  constructor
  · refine (PolynomialNormAndLatticeGenerators.mvNorm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _).trans ?_
    rw [PolynomialNormAndLatticeGenerators.mvNorm_C]
    have ha : mvNorm (C 2 * yZ i * pderiv (Sum.inl (Fin.castAdd 4 i)) P) ≤
        2 * (P.totalDegree * mvNorm P) := by
      refine (mvNorm_mul_mul_le _ _ _).trans ?_
      rw [PolynomialNormAndLatticeGenerators.mvNorm_C, yZ, mvNorm_X']
      simpa using Nat.mul_le_mul_left 2 (hp _ (Sum.inl (Fin.castAdd 4 i)) P).1
    have hb : mvNorm (fz i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) ≤
        6 * (P.totalDegree * mvNorm P) :=
      (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _).trans
        (Nat.mul_le_mul (norm_fz i) (hp _ (Sum.inl (Fin.natAdd 4 i)) P).1)
    have := Nat.mul_le_mul_left (v i).natAbs ((PolynomialNormAndLatticeGenerators.mvNorm_add_le _ _).trans (Nat.add_le_add ha hb))
    calc (v i).natAbs * mvNorm _ ≤ (v i).natAbs * (2 * (P.totalDegree * mvNorm P) +
          6 * (P.totalDegree * mvNorm P)) := this
      _ = 8 * (v i).natAbs * P.totalDegree * mvNorm P := by ring
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
      rw [totalDegree_C, yZ, totalDegree_X]
      have := (hp _ (Sum.inl (Fin.castAdd 4 i)) P).2
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := (hp _ (Sum.inl (Fin.natAdd 4 i)) P).2
      have := deg_fz i
      omega

lemma norm_iter (v : Fin 4 → ℤ) (P : IntCoordinateParameterRing) (j : ℕ) :
    ((⇑(intDirectionalDerivation v))^[j] P).totalDegree ≤ P.totalDegree + 2 * j ∧
      mvNorm ((⇑(intDirectionalDerivation v))^[j] P) ≤
        mvNorm P * (8 * (∑ i, (v i).natAbs) * (P.totalDegree + 2 * j)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := norm_dZv v ((⇑(intDirectionalDerivation v))^[j] P)
    refine ⟨by omega, h1.trans ?_⟩
    set S := 8 * ∑ i, (v i).natAbs
    set Q := (⇑(intDirectionalDerivation v))^[j] P
    have hc : S * (P.totalDegree + 2 * j) ≤ S * (P.totalDegree + 2 * (j + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    calc S * Q.totalDegree * mvNorm Q
        ≤ S * (P.totalDegree + 2 * j) * (mvNorm P * (S * (P.totalDegree + 2 * j)) ^ j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ih.1) ih.2
      _ = mvNorm P * (S * (P.totalDegree + 2 * j)) ^ (j + 1) := by ring
      _ ≤ mvNorm P * (S * (P.totalDegree + 2 * (j + 1))) ^ (j + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)

lemma mvNorm_totalDegree_le_one_of_isZeroOrVariable {s : MvPolynomial (Fin 9) ℤ} (h : IsZeroOrVariable s) : mvNorm s ≤ 1 ∧ s.totalDegree ≤ 1 := by
  rcases h with rfl | ⟨j, rfl⟩
  · simp [mvNorm]
  · rw [mvNorm_X', totalDegree_X]; simp

lemma subst_bounds {σ τ : Type} (lam : σ → MvPolynomial τ ℤ)
    (hl : ∀ s, mvNorm (lam s) ≤ 1 ∧ (lam s).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    mvNorm (bind₁ lam P) ≤ mvNorm P ∧ (bind₁ lam P).totalDegree ≤ P.totalDegree := by
  obtain ⟨h1, h2⟩ := IsogenyEstimate.G.G4subst_holds σ τ P lam
  refine ⟨?_, h2 fun i => (hl i).2⟩
  simpa using h1 1 le_rfl fun i => (hl i).1

lemma F_bounds (D T : ℕ) (F : MvPolynomial (Fin 4) ℤ) (hdeg : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) :
    (rename abscissaVariableEmbedding F).totalDegree ≤ 4 * D ∧ mvNorm (rename abscissaVariableEmbedding F) ≤ D ^ 4 * 2 ^ T := by
  have hr : rename abscissaVariableEmbedding F = bind₁ (fun i => X (abscissaVariableEmbedding i)) F := by
    have := bind₁_rename (X : Fin 8 ⊕ Fin 9 → IntCoordinateParameterRing) abscissaVariableEmbedding F
    rw [bind₁_X_left, AlgHom.id_apply] at this
    exact this
  obtain ⟨hn, hd⟩ := subst_bounds (fun i => (X (abscissaVariableEmbedding i) : IntCoordinateParameterRing))
    (fun s => by rw [mvNorm_X', totalDegree_X]; simp) F
  rw [hr]
  have hm : ∀ m ∈ F.support, ∀ i, m i < D := fun m hm i =>
    lt_of_le_of_lt (monomial_le_degreeOf i hm) (hdeg i)
  constructor
  · refine hd.trans ?_
    unfold totalDegree
    refine Finset.sup_le fun m hmem => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    have := hm m hmem
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
    omega
  · refine hn.trans ?_
    unfold mvNorm
    have hsub : F.support ⊆ (Fintype.piFinset fun _ : Fin 4 => Finset.range D).map
        Finsupp.equivFunOnFinite.symm.toEmbedding := by
      intro m hmem
      rw [Finset.mem_map]
      refine ⟨Finsupp.equivFunOnFinite m, ?_, by simp⟩
      rw [Fintype.mem_piFinset]
      intro i
      simpa using hm m hmem i
    have hcard : F.support.card ≤ D ^ 4 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_map, Fintype.card_piFinset]
      simp
    calc ∑ m ∈ F.support, (F.coeff m).natAbs ≤ ∑ _m ∈ F.support, 2 ^ T := by
          refine Finset.sum_le_sum fun m _ => ?_
          have := hc m
          have h' : ((F.coeff m).natAbs : ℤ) ≤ 2 ^ T := by rw [Int.natCast_natAbs]; exact this
          exact_mod_cast h'
      _ = F.support.card * 2 ^ T := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D ^ 4 * 2 ^ T := Nat.mul_le_mul_right _ hcard

theorem G_bounds (D T k : ℕ) (F : MvPolynomial (Fin 4) ℤ) (hdeg : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) (v : Fin 4 → ℤ) (lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ)
    (hl : ∀ s, IsZeroOrVariable (lam s)) :
    (bind₁ lam ((⇑(intDirectionalDerivation v))^[k] (rename abscissaVariableEmbedding F))).totalDegree ≤ 4 * D + 2 * k ∧
      mvNorm (bind₁ lam ((⇑(intDirectionalDerivation v))^[k] (rename abscissaVariableEmbedding F))) ≤
        D ^ 4 * 2 ^ T * (8 * (∑ i, (v i).natAbs) * (4 * D + 2 * k)) ^ k := by
  obtain ⟨hd0, hn0⟩ := F_bounds D T F hdeg hc
  obtain ⟨hd1, hn1⟩ := norm_iter v (rename abscissaVariableEmbedding F) k
  obtain ⟨hn2, hd2⟩ := subst_bounds lam (fun s => mvNorm_totalDegree_le_one_of_isZeroOrVariable (hl s)) ((⇑(intDirectionalDerivation v))^[k] (rename abscissaVariableEmbedding F))
  refine ⟨hd2.trans (by omega), hn2.trans (hn1.trans (Nat.mul_le_mul hn0 (Nat.pow_le_pow_left ?_ _)))⟩
  exact Nat.mul_le_mul_left _ (by omega)

end

end IsogenyEstimate.TranscendenceArgument.IntegerDerivationLift
