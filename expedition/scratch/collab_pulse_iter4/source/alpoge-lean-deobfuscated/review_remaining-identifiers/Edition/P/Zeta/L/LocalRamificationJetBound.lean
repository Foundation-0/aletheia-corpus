/- Reading edition
Bounds jet dimensions at the origin for pullbacks ramified there. It uses truncated
inverse power series, block coefficient matrices with a left inverse, and reindexing of
product indices to compare stacked jet spaces.
-/

module
public import P.Zeta.G.GradedPullbackByPolynomialPair
public import P.Auxiliary.S.SaturatedFiltrationInvariants

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedSupport2.LocalRamificationJets
open AuxiliaryTheory AuxiliaryTheory.LocalModels AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedSupport2

section Poly
variable {K : Type} [Field K]

private def powerShiftMatrix (w : K[X]) (e R N : ℕ) : Matrix (Fin N) (Fin (2 * R) × Fin e) K :=
  fun k p => (X ^ (p.2 : ℕ) * w ^ (p.1 : ℕ)).coeff k

private theorem coeff_X_pow_mul_pow_eq_zero_of_lt {w : K[X]} {e : ℕ} (hw : X ^ e ∣ w) (r j k : ℕ) (hk : k < e * j + r) :
    (X ^ r * w ^ j).coeff k = 0 := by
  have h : X ^ (e * j + r) ∣ X ^ r * w ^ j := by
    rw [pow_add, pow_mul, mul_comm]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hw j)
  exact (Polynomial.X_pow_dvd_iff.mp h) k hk

private theorem coeff_shifted_pow_lowest (w₀ : K[X]) (e r j : ℕ) :
    (X ^ r * (X ^ e * w₀) ^ j).coeff (e * j + r) = w₀.coeff 0 ^ j := by
  have : X ^ r * (X ^ e * w₀) ^ j = w₀ ^ j * X ^ (e * j + r) := by ring
  have h := Polynomial.coeff_mul_X_pow (w₀ ^ j) (e * j + r) 0
  rw [zero_add] at h
  rw [this, h, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]

private theorem sum_coeff_mul_X_pow_mul_coeff_eq_coeff_mul (u p : K[X]) {d : ℕ} (hp : p.natDegree < d) (l : ℕ) :
    ∑ m : Fin d, (u * X ^ (m : ℕ)).coeff l * p.coeff m = (u * p).coeff l := by
  conv_rhs => rw [p.as_sum_range' d hp, Finset.mul_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, Polynomial.coeff_C_mul, mul_comm]

private theorem dvd_truncated_inverse_sub {F G polyFactor : K[X]} {N : ℕ} (hinv : X ^ N ∣ polyFactor * F - 1) (r n i : ℕ) (hi : i < n) :
    X ^ N ∣ X ^ r * polyFactor ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * polyFactor) ^ i := by
  obtain ⟨m, hm, hn⟩ : ∃ m, n - 1 - i = m ∧ n - 1 = i + m := ⟨n - 1 - i, rfl, by omega⟩
  have : X ^ r * polyFactor ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * polyFactor) ^ i =
      X ^ r * G ^ i * polyFactor ^ i * ((polyFactor * F) ^ m - 1 ^ m) := by
    rw [hm, hn]; ring
  rw [this]
  exact Dvd.dvd.mul_left (hinv.trans (sub_dvd_pow_sub_pow _ _ _)) _

end Poly

section Inv
variable {K : Type} [Field K]

private def prodFinEquiv2 (e R : ℕ) : Fin (2 * R) × Fin e ≃ Fin (2 * (e * R)) :=
  finProdFinEquiv.trans (finCongr (by ring))

private theorem prodFinEquiv_val (e R : ℕ) (p : Fin (2 * R) × Fin e) :
    ((prodFinEquiv2 e R p : Fin (2 * (e * R))) : ℕ) = e * p.1 + p.2 := by
  simp [prodFinEquiv2, finProdFinEquiv]
  ring

private theorem exists_left_inverse_of_power_basis_matrix (w₀ : K[X]) (hw₀ : w₀.coeff 0 ≠ 0) (e R : ℕ) :
    ∃ Ψ : Matrix (Fin (2 * R) × Fin e) (Fin (2 * (e * R))) K,
      Ψ * powerShiftMatrix (X ^ e * w₀) e R (2 * (e * R)) = 1 := by
  classical
  set σ := prodFinEquiv2 e R
  set Φ' : Matrix (Fin (2 * (e * R))) (Fin (2 * (e * R))) K :=
    (powerShiftMatrix (X ^ e * w₀) e R (2 * (e * R))).submatrix id σ.symm with hPhiAux
  have hPhiPrimeLowerTriangular : Φ'.IsLowerTriangular := by
    intro i k hik
    have hik' : (i : ℕ) < e * (σ.symm k).1 + (σ.symm k).2 := by
      have := prodFinEquiv_val e R (σ.symm k)
      rw [Equiv.apply_symm_apply] at this
      rw [← this]; exact hik
    exact coeff_X_pow_mul_pow_eq_zero_of_lt (dvd_mul_right _ _) _ _ _ hik'
  have hPhiPrimeDetUnit : IsUnit Φ'.det := by
    rw [Matrix.det_of_isLowerTriangular _ hPhiPrimeLowerTriangular, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have hi := prodFinEquiv_val e R (σ.symm i)
    rw [Equiv.apply_symm_apply] at hi
    show (X ^ ((σ.symm i).2 : ℕ) * (X ^ e * w₀) ^ ((σ.symm i).1 : ℕ)).coeff i ≠ 0
    rw [hi, coeff_shifted_pow_lowest]
    exact pow_ne_zero _ hw₀
  refine ⟨Φ'⁻¹.submatrix σ (Equiv.refl _), ?_⟩
  have hΦ : powerShiftMatrix (X ^ e * w₀) e R (2 * (e * R)) = Φ'.submatrix (Equiv.refl _) σ := by
    ext k p; simp [hPhiAux]
  rw [hΦ, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ hPhiPrimeDetUnit, Matrix.submatrix_one_equiv]

end Inv

section Lattice
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem le_stackSub_iff {J : Type} [Fintype J] (A : J → M.Sub Unit) (B : M.Sub J) :
    B ≤ productSub A ↔ ∀ j, ∀ y ∈ B.1, (fun _ : Unit => y j) ∈ (A j).1 := by
  unfold productSub
  rw [le_iInf_iff]
  refine forall_congr' fun j => ?_
  constructor
  · intro h y hy
    have := SubmoduleModel.Sub.mem_comap2.mp (SubmoduleModel.Sub.le_iff_pointwise.mp h hy)
    convert this using 1
    funext u
    erw [arithmeticAction_apply]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp
  · intro h
    refine SubmoduleModel.Sub.le_iff_pointwise.mpr fun y hy => SubmoduleModel.Sub.mem_comap2.mpr ?_
    convert h y hy using 1
    funext u
    erw [arithmeticAction_apply]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp

private theorem map_powerShiftMatrix_le_jetStep {w : K[X]} {e R : ℕ} (hw : X ^ e ∣ w) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ)))
    (A : Fin e → M.Sub (Fin (2 * R))) (hA : ∀ r, A r ≤ jetStepSpace (v r) R) :
    (SubmoduleModel.Sub.stack A).map (powerShiftMatrix w e R (2 * (e * R))) ≤ jetStepSpace u (e * R) := by
  unfold jetStepSpace
  rw [le_stackSub_iff]
  intro k y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.mp hy
  have hxs : ∀ p : Fin (2 * R) × Fin e, (fun _ : Unit => x p) ∈ ((v p.2).step ((R : ℝ) - ((p.1 : ℕ) : ℝ))).1 := by
    intro p
    have h1 := SubmoduleModel.Sub.mem_pi2.mp hx p.2
    have h2 := (le_stackSub_iff _ _).mp (hA p.2) p.1 _ h1
    simpa using h2
  have : (fun _ : Unit => act2 M.W (powerShiftMatrix w e R (2 * (e * R))) x k) =
      ∑ p, powerShiftMatrix w e R (2 * (e * R)) k p • (fun _ : Unit => x p) := by
    funext t
    rw [arithmeticAction_apply, Finset.sum_apply]
    rfl
  rw [this]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : (k : ℕ) < e * p.1 + p.2
  · have : powerShiftMatrix w e R (2 * (e * R)) k p = 0 := coeff_X_pow_mul_pow_eq_zero_of_lt hw _ _ _ hp
    rw [this, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    exact SubmoduleModel.Sub.le_iff_pointwise.mp (hvu p.1 p.1.2 p.2 k k.2 (not_lt.mp hp)) (hxs p)

end Lattice

section FieldDimension
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem chartMatrix_zero : chartMatrix ((0 : K) : OnePoint K) = 1 := by
  simp [chartMatrix, Matrix.one_fin_two]

private theorem sym_pow_matrix_one (n : ℕ) : symPowMatrix (1 : Matrix (Fin 2) (Fin 2) K) n = 1 := by
  ext i j
  simp [symPowMatrix, linearForm, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem mult_matrix_one (n : ℕ) : multMatrix (1 : K[X]) n n = 1 := by
  ext i j
  simp [multMatrix, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem le_saturation (a : StructuralData M) (n : ℕ) : a n ≤ a.saturation2 n := by
  unfold StructuralData.saturation2
  refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le (fun i => i.elim0) (le_iSup_of_le (fun i => i.elim0) le_rfl)))
  simp [mult_matrix_one]

private def residueShiftMatrix (w : K[X]) (e R : ℕ) (r : Fin e) : Matrix (Fin (2 * (e * R))) (Fin (2 * R)) K :=
  fun k j => (X ^ (r : ℕ) * w ^ (j : ℕ)).coeff k

private theorem residueShiftMatrix_mul_trunc (w : K[X]) {e R : ℕ} (hw : X ^ e ∣ w) (r : Fin e) (n : ℕ)
    (k : Fin (2 * (e * R))) (i : Fin n) :
    (residueShiftMatrix w e R r * trunc K (2 * R) n) k i =
      (X ^ (r : ℕ) * w ^ (i : ℕ)).coeff k := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < 2 * R
  · rw [Fintype.sum_eq_single ⟨i, hi⟩ (fun j hj => by
      have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp [trunc, this])]
    simp [trunc, residueShiftMatrix]
  · rw [Fintype.sum_eq_zero _ (fun j => by
      have : (j : ℕ) ≠ i := by omega
      simp [trunc, this])]
    refine (coeff_X_pow_mul_pow_eq_zero_of_lt hw _ _ _ ?_).symm
    have := k.2
    nlinarith

end FieldDimension

section FiltrationBounds
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem trunc_mul_pullback_coeff {F G polyFactor : K[X]} {N : ℕ} (hinv : X ^ N ∣ polyFactor * F - 1) (r n : ℕ)
    (k : Fin N) (i : Fin n) :
    (trunc K N ((X ^ r * polyFactor ^ (n - 1)).natDegree + (pairDegree F G * (n - 1) + 1)) *
      (multMatrix (X ^ r * polyFactor ^ (n - 1)) (pairDegree F G * (n - 1) + 1)
        ((X ^ r * polyFactor ^ (n - 1)).natDegree + (pairDegree F G * (n - 1) + 1)) * powerCoeffMatrix F G (pairDegree F G) n)) k i =
      (X ^ r * (G * polyFactor) ^ (i : ℕ)).coeff k := by
  set u := X ^ r * polyFactor ^ (n - 1) with hu
  set d := pairDegree F G * (n - 1) + 1 with hd
  set p := G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) with hp
  have hpd : p.natDegree < d := by
    have hG : G.natDegree ≤ pairDegree F G := le_max_right _ _
    have hF : F.natDegree ≤ pairDegree F G := le_max_left _ _
    have hi : (i : ℕ) + (n - 1 - i) = n - 1 := by omega
    calc p.natDegree ≤ (i : ℕ) * G.natDegree + (n - 1 - i) * F.natDegree :=
          Polynomial.natDegree_mul_le.trans (add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
      _ ≤ (i : ℕ) * pairDegree F G + (n - 1 - i) * pairDegree F G :=
          add_le_add (Nat.mul_le_mul_left _ hG) (Nat.mul_le_mul_left _ hF)
      _ = pairDegree F G * (n - 1) := by rw [← add_mul, hi, mul_comm]
      _ < d := Nat.lt_succ_self _
  have hcong : (u * p).coeff k = (X ^ r * (G * polyFactor) ^ (i : ℕ)).coeff k := by
    have h := Polynomial.X_pow_dvd_iff.mp (dvd_truncated_inverse_sub (G := G) hinv r n i i.2) k k.2
    rw [Polynomial.coeff_sub, sub_eq_zero] at h
    exact h
  rw [← hcong, Matrix.mul_apply]
  by_cases hk : (k : ℕ) < u.natDegree + d
  · rw [Fintype.sum_eq_single ⟨k, hk⟩ (fun l hl => by
      have : (k : ℕ) ≠ l := fun h => hl (Fin.ext h.symm)
      simp [trunc, this])]
    simp only [trunc, ite_true, one_mul, Matrix.mul_apply]
    rw [← sum_coeff_mul_X_pow_mul_coeff_eq_coeff_mul u p hpd]
    rfl
  · rw [Fintype.sum_eq_zero _ (fun l => by
      have : (k : ℕ) ≠ l := by omega
      simp [trunc, this])]
    refine (Polynomial.coeff_eq_zero_of_natDegree_lt ?_).symm
    calc (u * p).natDegree ≤ u.natDegree + p.natDegree := Polynomial.natDegree_mul_le
      _ < u.natDegree + d := by omega
      _ ≤ k := not_lt.mp hk

end FiltrationBounds

section AuxiliaryEstimates2
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem jets_map_le_pullback_jets (𝔟 : SaturatedFamily M) {F G polyFactor : K[X]} {e R : ℕ} (hw : X ^ e ∣ G * polyFactor)
    (hinv : X ^ (2 * (e * R)) ∣ polyFactor * F - 1) (r : Fin e) :
    (𝔟.jets (chartMatrix ((0 : K) : OnePoint K)) (2 * R)).map (residueShiftMatrix (G * polyFactor) e R r) ≤
      (pullbackSaturated F G (pairDegree F G) 𝔟).jets (chartMatrix ((0 : K) : OnePoint K)) (2 * (e * R)) := by
  simp only [SaturatedFamily.jets, chartMatrix_zero, sym_pow_matrix_one, SubmoduleModel.Sub.comap_one]
  rw [FiniteRankModel.map_iSup2]
  refine iSup_le fun n => ?_
  rw [SubmoduleModel.Sub.map_map2]
  set u := X ^ (r : ℕ) * polyFactor ^ (n - 1) with hu
  set d := pairDegree F G * (n - 1) + 1 with hd
  refine le_trans ?_ (le_iSup _ (u.natDegree + d))
  have h1 : ((𝔟.b n).map (powerCoeffMatrix F G (pairDegree F G) n)).map (multMatrix u d (u.natDegree + d)) ≤
      (pullbackSaturated F G (pairDegree F G) 𝔟).b (u.natDegree + d) := by
    refine le_trans ?_ (le_saturation (pullbackGraded F G (pairDegree F G) 𝔟.b) _)
    unfold pullbackGraded
    exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le le_rfl le_rfl))
  refine le_trans ?_ (SubmoduleModel.Sub.map_mono2 _ h1)
  rw [SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2]
  rw [Matrix.mul_assoc]
  refine le_of_eq (congrArg (fun t => SubmoduleModel.Sub.map t (𝔟.b n)) ?_)
  ext k i
  rw [residueShiftMatrix_mul_trunc _ hw]
  exact (trunc_mul_pullback_coeff (G := G) hinv (r : ℕ) n k i).symm

end AuxiliaryEstimates2

section Main
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem map_powerShiftMatrix_le_sup (w : K[X]) {e R : ℕ} (A : Fin e → M.Sub (Fin (2 * R))) :
    (SubmoduleModel.Sub.stack A).map (powerShiftMatrix w e R (2 * (e * R))) ≤
      Finset.univ.sup fun r => (A r).map (residueShiftMatrix w e R r) := by
  refine SubmoduleModel.Sub.le_iff_pointwise.mpr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.mp hy
  have hsum : act2 M.W (powerShiftMatrix w e R (2 * (e * R))) x =
      ∑ r, act2 M.W (residueShiftMatrix w e R r) (fun j => x (j, r)) := by
    funext k
    rw [arithmeticAction_apply, Finset.sum_apply]
    simp only [arithmeticAction_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hle : (A r).map (residueShiftMatrix w e R r) ≤ Finset.univ.sup fun r => (A r).map (residueShiftMatrix w e R r) :=
    Finset.le_sup (f := fun r => (A r).map (residueShiftMatrix w e R r)) (Finset.mem_univ r)
  exact SubmoduleModel.Sub.le_iff_pointwise.mp hle (SubmoduleModel.Sub.mem_map2.mpr ⟨_, SubmoduleModel.Sub.mem_pi2.mp hx r, rfl⟩)

private theorem coeff_zero_ne_zero_and_exists_pow_factor {F G : K[X]} {e : ℕ}
    (hψ : projectivePairEval F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    (he : projectiveVanishingOrder ((0 : K) : OnePoint K) (pairDegree F G) (targetPolynomial (projectivePairEval F G ((0 : K) : OnePoint K)) F G) = e)
    (he0 : e ≠ 0) :
    F.coeff 0 ≠ 0 ∧ ∃ G' : K[X], G = X ^ e * G' ∧ G'.coeff 0 ≠ 0 := by
  have hF : F.eval 0 ≠ 0 := by
    intro h
    simp [projectivePairEval, projectiveRatio, h] at hψ
  rw [hψ] at he
  simp [projectiveVanishingOrder, targetPolynomial] at he
  refine ⟨by rwa [Polynomial.coeff_zero_eq_eval_zero], ?_⟩
  have hG : G ≠ 0 := by
    rintro rfl
    simp at he
    exact he0 he.symm
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  simp only [map_zero, sub_zero, he] at hq hnd
  exact ⟨q, hq, fun h => hnd (Polynomial.X_dvd_iff.mpr h)⟩

private theorem exists_inverse_mod_X_pow {F : K[X]} (hF : F.coeff 0 ≠ 0) (N : ℕ) : ∃ polyFactor : K[X], X ^ N ∣ polyFactor * F - 1 := by
  have h : IsCoprime (X : K[X]) F :=
    (Polynomial.irreducible_X).coprime_iff_not_dvd.mpr fun h => hF (Polynomial.X_dvd_iff.mp h)
  obtain ⟨a, b, hab⟩ := h.pow_left (m := N)
  exact ⟨b, -a, by linear_combination hab⟩

end Main

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {F G : K[X]} {𝔟 : SaturatedFamily M}

theorem sum_dim_le_pullback_ramified (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (hψ : projectivePairEval F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    {e : ℕ} (he : projectiveVanishingOrder ((0 : K) : OnePoint K) (pairDegree F G) (targetPolynomial (projectivePairEval F G ((0 : K) : OnePoint K)) F G) = e) (R : ℕ) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ))) :
    ∑ r : Fin e, FiniteRankModel.size2 (M := M) (𝔟.jets (chartMatrix ((0 : K) : OnePoint K)) (2 * R) ⊓ jetStepSpace (v r) R) ≤
      FiniteRankModel.size2 (M := M) ((pullbackSaturated F G (pairDegree F G) 𝔟).jets (chartMatrix ((0 : K) : OnePoint K)) (2 * (e * R)) ⊓ jetStepSpace u (e * R)) := by
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact ENNReal.toReal_nonneg
  obtain ⟨hF, G', hG', hFGPrimeRelation⟩ := coeff_zero_ne_zero_and_exists_pow_factor hψ he he0.ne'
  obtain ⟨polyFactor, hinv⟩ := exists_inverse_mod_X_pow hF (2 * (e * R) + 1)
  have hinv' : X ^ (2 * (e * R)) ∣ polyFactor * F - 1 := (pow_dvd_pow X (Nat.le_succ _)).trans hinv
  have hConstantCoeffNe : polyFactor.coeff 0 ≠ 0 := by
    have h := Polynomial.X_pow_dvd_iff.mp hinv 0 (Nat.succ_pos _)
    rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero, sub_eq_zero] at h
    exact left_ne_zero_of_mul_eq_one h
  set w₀ := G' * polyFactor with hBasePolyDef
  have hw : G * polyFactor = X ^ e * w₀ := by rw [hG', hBasePolyDef]; ring
  have hw₀ : w₀.coeff 0 ≠ 0 := by
    rw [hBasePolyDef, Polynomial.mul_coeff_zero]
    exact mul_ne_zero hFGPrimeRelation hConstantCoeffNe
  obtain ⟨Ψ, hΨ⟩ := exists_left_inverse_of_power_basis_matrix w₀ hw₀ e R
  set A : Fin e → M.Sub (Fin (2 * R)) := fun r => 𝔟.jets (chartMatrix ((0 : K) : OnePoint K)) (2 * R) ⊓ jetStepSpace (v r) R
    with hA
  set Φ := powerShiftMatrix (X ^ e * w₀) e R (2 * (e * R)) with hΦ
  have hMapLeBound : (SubmoduleModel.Sub.stack A).map Φ ≤ jetStepSpace u (e * R) :=
    map_powerShiftMatrix_le_jetStep (dvd_mul_right _ _) v u hvu A fun r => inf_le_right
  have hMapLeDoubleRadius : (SubmoduleModel.Sub.stack A).map Φ ≤
      (pullbackSaturated F G (pairDegree F G) 𝔟).jets (chartMatrix ((0 : K) : OnePoint K)) (2 * (e * R)) := by
    refine (map_powerShiftMatrix_le_sup _ A).trans (Finset.sup_le fun r _ => ?_)
    refine (SubmoduleModel.Sub.map_mono2 _ inf_le_left).trans ?_
    have := jets_map_le_pullback_jets 𝔟 (polyFactor := polyFactor) (by rw [hw]; exact dvd_mul_right _ _) hinv' r
    rwa [hw] at this
  calc ∑ r, FiniteRankModel.size2 (M := M) (A r) = FiniteRankModel.size2 (SubmoduleModel.Sub.stack A : M.Sub (Fin (2 * R) × Fin e)) := (FiniteRankModel.dim_prod A).symm
    _ = FiniteRankModel.size2 (M := M) (((SubmoduleModel.Sub.stack A).map Φ).map Ψ) := by rw [SubmoduleModel.Sub.map_map2, hΨ, SubmoduleModel.Sub.map_one2]
    _ ≤ FiniteRankModel.size2 (M := M) ((SubmoduleModel.Sub.stack A).map Φ) := FiniteRankModel.dim_map_le _ _
    _ ≤ _ := FiniteRankModel.dim_strictMono.monotone (le_inf hMapLeDoubleRadius hMapLeBound)

end ZetaTheory.WeightedSupport2.LocalRamificationJets
