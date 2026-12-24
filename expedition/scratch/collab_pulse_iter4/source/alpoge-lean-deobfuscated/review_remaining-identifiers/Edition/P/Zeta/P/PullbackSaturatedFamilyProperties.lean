/- Reading edition
Proves the pullback of a saturated family along a coprime pair keeps finite degree and
growth rate. It matches generic fibers through the rational map and scales degree by at
most the pair degree, using evaluation-row identities.
-/

module
public import P.Zeta.G.GradedPullbackByPolynomialPair
public import P.Zeta.C.CoprimePowerIndependence
public import P.Auxiliary.S.SaturatedFamilyGrowthAndDegreePart2
public import P.Auxiliary.D.DimensionBoundsViaLinearProducts
public import P.Auxiliary.P.PolynomialMultiplicationMatrixIdentities

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedSupport2
open AuxiliaryTheory AuxiliaryTheory.LocalModels AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.LocalModels.Truncation AuxiliaryTheory.LocalModels.LinearProducts

section Helpers

variable {K : Type} [Field K]

theorem exists_smul_pointToModel_ratio {x y : K} (h : (x, y) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ((y, x) : K × K) = c • point2 (projectiveRatio x y) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun hy => h (by simp [hy])
    refine ⟨y, hy, ?_⟩
    simp [projectiveRatio, point2]
  · refine ⟨x, hx, ?_⟩
    simp only [projectiveRatio, hx, ite_false, point2, OnePoint.elim_some, Prod.smul_mk, smul_eq_mul, mul_one]
    rw [mul_div_cancel₀ _ hx]

theorem evalRow_mul_sigmaMatrices {ι : Type} [Fintype ι] (f : ι → K[X]) {e : ℕ} (hf : ∀ j, (f j).natDegree < e)
    (s : OnePoint K) (j : ι) :
    (evalRow (point2 s) e * sigmaMatrices f e) () j = s.elim ((f j).coeff (e - 1)) fun a => (f j).eval a := by
  simp only [Matrix.mul_apply, evalRow, sigmaMatrices]
  induction s using OnePoint.rec with
  | infty =>
    simp only [point2, OnePoint.elim_infty, one_pow, one_mul]
    have he : 0 < e := (Nat.zero_le _).trans_lt (hf j)
    rw [Finset.sum_eq_single (⟨e - 1, by omega⟩ : Fin e)]
    · simp
    · intro i _ hi
      have h0 : e - 1 - (i : ℕ) ≠ 0 := by
        intro h0
        apply hi
        ext
        simp only
        omega
      simp [zero_pow h0]
    · simp
  | coe a =>
    simp only [point2, OnePoint.elim_some, one_pow, mul_one]
    rw [eval_eq_sum_range' (hf j), ← Fin.sum_univ_eq_sum_range (fun i => (f j).coeff i * a ^ i)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem map_smul_matrix_of_ne_zero {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] {c : K} (hc : c ≠ 0)
    (t : Matrix κ ι K) (A : M.Sub ι) : A.map (c • t) = A.map t := by
  have key : ∀ (d : K) (t' : Matrix κ ι K), A.map (d • t') ≤ A.map t' := by
    intro d t'
    rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
    refine SubmoduleModel.Sub.mem_map2.2 ⟨d • x, A.1.smul_mem d hx, ?_⟩
    rw [arithmeticAction_smul_apply, map_smul]
  refine le_antisymm (key c t) ?_
  calc A.map t = A.map (c⁻¹ • c • t) := by rw [inv_smul_smul₀ hc]
    _ ≤ A.map (c • t) := key _ _

theorem comap_bot_of_injective2 {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {T : Matrix κ ι K} (hT : ∀ c, Matrix.mulVec T c = 0 → c = 0) : SubmoduleModel.Sub.comap2 T (⊥ : M.Sub κ) = ⊥ := by
  have hKerEqBot : LinearMap.ker (Matrix.toLin' T) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => hT c (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' T) hKerEqBot
  have hL : LinearMap.toMatrix' g * T = 1 := by
    have h := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h
  apply SubmoduleModel.Sub.ext
  intro x
  simp only [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot]
  constructor
  · intro hx
    have h := congrArg (act2 M.W (LinearMap.toMatrix' g)) hx
    rwa [← arithmeticAction_mul_apply, hL, arithmeticAction_one_apply, map_zero] at h
  · rintro rfl
    exact map_zero _

end Helpers

section Subst

variable {K : Type} [Field K] {F G : K[X]}

theorem nat_degree_pow_mul_pow_le_pair_degree_sum (n i : ℕ) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ i * pairDegree F G + (n - 1 - i) * pairDegree F G :=
  natDegree_mul_le.trans (add_le_add (natDegree_pow_le_of_le _ (le_max_right _ _))
    (natDegree_pow_le_of_le _ (le_max_left _ _)))

theorem natDegree_pow_mul_le {n i : ℕ} (hi : i < n) :
    (G ^ i * F ^ (n - 1 - i)).natDegree ≤ pairDegree F G * (n - 1) := by
  refine (nat_degree_pow_mul_pow_le_pair_degree_sum n i).trans (le_of_eq ?_)
  rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem eval_pair_ne_zero (hFG : IsCoprime F G) (a : K) : (F.eval a, G.eval a) ≠ 0 := by
  obtain ⟨p, q, hpq⟩ := hFG
  intro h
  have h1 : F.eval a = 0 := congrArg Prod.fst h
  have h2 : G.eval a = 0 := congrArg Prod.snd h
  have := congrArg (eval a) hpq
  simp [eval_add, eval_mul, h1, h2] at this

theorem leading_coeff_pair_ne_zero (hδ : 1 ≤ pairDegree F G) : (F.coeff (pairDegree F G), G.coeff (pairDegree F G)) ≠ 0 := by
  intro h
  have h1 : F.coeff (pairDegree F G) = 0 := congrArg Prod.fst h
  have h2 : G.coeff (pairDegree F G) = 0 := congrArg Prod.snd h
  rcases le_total G.natDegree F.natDegree with hle | hle
  · have hd : pairDegree F G = F.natDegree := max_eq_left hle
    have hF : F ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h1
    exact leadingCoeff_ne_zero.2 hF h1
  · have hd : pairDegree F G = G.natDegree := max_eq_right hle
    have hG : G ≠ 0 := by rintro rfl; simp [hd] at hδ
    rw [hd] at h2
    exact leadingCoeff_ne_zero.2 hG h2

theorem evalRow_pullback_eq_smul (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (s : OnePoint K) {n e : ℕ} {u : K[X]}
    (hu : u.natDegree + (pairDegree F G * (n - 1) + 1) ≤ e) :
    ∃ c : K, (s.elim (u.coeff (e - (pairDegree F G * (n - 1) + 1))) (fun a => u.eval a) ≠ 0 → c ≠ 0) ∧
      evalRow (point2 s) e * multMatrix u (pairDegree F G * (n - 1) + 1) e * powerCoeffMatrix F G (pairDegree F G) n =
        c • evalRow (point2 (projectivePairEval F G s)) n := by
  have hS : powerCoeffMatrix F G (pairDegree F G) n =
      sigmaMatrices (fun i : Fin n => G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) (pairDegree F G * (n - 1) + 1) := rfl
  rw [Matrix.mul_assoc, hS, mulMatrix_mul_coeffMatrix u (fun i => Nat.lt_succ_of_le (natDegree_pow_mul_le i.2)) e]
  have hIndexWeightEq : ∀ i : Fin n, (u * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))).natDegree < e := fun i =>
    natDegree_mul_le.trans_lt (by have := natDegree_pow_mul_le (F := F) (G := G) i.2; omega)
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨w, hw, hWitnessEq⟩ := exists_smul_pointToModel_ratio (leading_coeff_pair_ne_zero hδ)
    refine ⟨u.coeff (e - (pairDegree F G * (n - 1) + 1)) * w ^ (n - 1),
      fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : projectivePairEval F G OnePoint.infty = projectiveRatio (F.coeff (pairDegree F G)) (G.coeff (pairDegree F G)) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have hEvalRowEq := congrArg (fun p => evalRow p n () i) hWitnessEq
    simp only [evalRow_smul, Matrix.smul_apply, smul_eq_mul] at hEvalRowEq
    rw [evalRow_mul_sigmaMatrices _ hIndexWeightEq, OnePoint.elim_infty, Matrix.smul_apply, smul_eq_mul]
    have hi : (i : ℕ) < n := i.2
    have hsum : (i : ℕ) * pairDegree F G + (n - 1 - i) * pairDegree F G = pairDegree F G * (n - 1) := by
      rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]
    have he1 : e - 1 = (e - (pairDegree F G * (n - 1) + 1)) + ((i : ℕ) * pairDegree F G + (n - 1 - i) * pairDegree F G) := by
      rw [hsum]
      omega
    have hGDegLe : G.natDegree ≤ pairDegree F G := le_max_right _ _
    have hFDegLe : F.natDegree ≤ pairDegree F G := le_max_left _ _
    rw [he1, coeff_mul_add_eq_of_natDegree_le (by omega) (nat_degree_pow_mul_pow_le_pair_degree_sum n i),
      coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le _ hGDegLe) (natDegree_pow_le_of_le _ hFDegLe),
      coeff_pow_of_natDegree_le hGDegLe, coeff_pow_of_natDegree_le hFDegLe]
    have hOffDiag2 : G.coeff (pairDegree F G) ^ (i : ℕ) * F.coeff (pairDegree F G) ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * evalRow (point2 (projectiveRatio (F.coeff (pairDegree F G)) (G.coeff (pairDegree F G)))) n () i := hEvalRowEq
    rw [hOffDiag2]
    ring
  | coe a =>
    obtain ⟨w, hw, hWitnessEq⟩ := exists_smul_pointToModel_ratio (eval_pair_ne_zero hFG a)
    refine ⟨u.eval a * w ^ (n - 1), fun h => mul_ne_zero (by simpa using h) (pow_ne_zero _ hw), ?_⟩
    have hlv : projectivePairEval F G (a : OnePoint K) = projectiveRatio (F.eval a) (G.eval a) := rfl
    rw [hlv]
    ext ⟨⟩ i
    have hEvalRowEq := congrArg (fun p => evalRow p n () i) hWitnessEq
    simp only [evalRow_smul, Matrix.smul_apply, smul_eq_mul] at hEvalRowEq
    rw [evalRow_mul_sigmaMatrices _ hIndexWeightEq, OnePoint.elim_some, Matrix.smul_apply, smul_eq_mul]
    have hOffDiag2 : G.eval a ^ (i : ℕ) * F.eval a ^ (n - 1 - (i : ℕ)) =
        w ^ (n - 1) * evalRow (point2 (projectiveRatio (F.eval a) (G.eval a))) n () i := hEvalRowEq
    rw [eval_mul, eval_mul, eval_pow, eval_pow, hOffDiag2]
    ring

end Subst

section Family

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {F G : K[X]}

theorem pullbackGraded_map_le_genericFiber (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (𝔟 : SaturatedFamily M) (s : OnePoint K)
    (e : ℕ) : (pullbackGraded F G (pairDegree F G) 𝔟.b e).map (evalRow (point2 s) e) ≤ 𝔟.eval2 (point2 (projectivePairEval F G s)) := by
  unfold pullbackGraded
  rw [FiniteRankModel.map_iSup2]
  refine iSup_le fun n => ?_
  rw [FiniteRankModel.map_iSup2]
  refine iSup_le fun u => ?_
  rw [FiniteRankModel.map_iSup2]
  refine iSup_le fun hu => ?_
  obtain ⟨c, -, hc⟩ := evalRow_pullback_eq_smul hFG hδ s hu
  rw [SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, hc]
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul, SubmoduleModel.Sub.map_zero2]
    exact bot_le
  · rw [map_smul_matrix_of_ne_zero hc0]
    exact le_iSup (fun m => (𝔟.b m).map (evalRow (point2 (projectivePairEval F G s)) m)) n

theorem map_evalRow_le_pullbackGraded (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (𝔟 : SaturatedFamily M) (s : OnePoint K)
    (n : ℕ) : (𝔟.b n).map (evalRow (point2 (projectivePairEval F G s)) n) ≤
      (pullbackGraded F G (pairDegree F G) 𝔟.b (pairDegree F G * (n - 1) + 1)).map
        (evalRow (point2 s) (pairDegree F G * (n - 1) + 1)) := by
  have hu : (1 : K[X]).natDegree + (pairDegree F G * (n - 1) + 1) ≤ pairDegree F G * (n - 1) + 1 := by simp
  obtain ⟨c, hc0, hc⟩ := evalRow_pullback_eq_smul hFG hδ s hu
  have hcNeZero : c ≠ 0 := hc0 (by induction s using OnePoint.rec <;> simp)
  have hmem : ((𝔟.b n).map (powerCoeffMatrix F G (pairDegree F G) n)).map (multMatrix 1 (pairDegree F G * (n - 1) + 1)
      (pairDegree F G * (n - 1) + 1)) ≤ pullbackGraded F G (pairDegree F G) 𝔟.b (pairDegree F G * (n - 1) + 1) :=
    le_iSup_of_le n (le_iSup_of_le (1 : K[X]) (le_iSup_of_le hu le_rfl))
  refine le_trans ?_ (SubmoduleModel.Sub.map_mono2 _ hmem)
  rw [SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, hc, map_smul_matrix_of_ne_zero hcNeZero]

theorem power_basis_independent (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) {n e : ℕ} (he : pairDegree F G * n ≤ e)
    (c : Fin n × Fin (pairDegree F G) → K)
    (hc : Matrix.mulVec (sigmaMatrices (fun p : Fin n × Fin (pairDegree F G) =>
      X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e) c = 0) : c = 0 := by
  have hIndexWeightEq : ∀ p : Fin n × Fin (pairDegree F G),
      (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).natDegree < e := by
    intro p
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    have h1 := natDegree_pow_mul_le (F := F) (G := G) p.1.2
    have h2 : pairDegree F G * (n - 1) + pairDegree F G = pairDegree F G * n := by
      rw [← Nat.mul_succ]
      congr 1
      have := p.1.2
      omega
    have := p.2.2
    omega
  have hSumZero : ∑ r : Fin (pairDegree F G), X ^ (r : ℕ) *
      ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) = 0 := by
    ext k
    rw [coeff_zero]
    have hcoeff : (∑ r : Fin (pairDegree F G), X ^ (r : ℕ) *
        ∑ i : Fin n, C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k =
        ∑ p : Fin n × Fin (pairDegree F G),
          (X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))).coeff k * c p := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, finsetSum_coeff]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show X ^ (r : ℕ) * (C (c (i, r)) * G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))) =
        C (c (i, r)) * (X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) by ring, coeff_C_mul, mul_comm]
    rw [hcoeff]
    by_cases hk : k < e
    · have := congrFun hc ⟨k, hk⟩
      simpa [Matrix.mulVec, dotProduct, sigmaMatrices] using this
    · refine Finset.sum_eq_zero fun p _ => ?_
      rw [coeff_eq_zero_of_natDegree_lt (by have := hIndexWeightEq p; omega), zero_mul]
  have h := pullback_coeffs_eq_zero hFG hδ (fun r i => c (i, r)) hSumZero
  funext p
  exact congrFun (congrFun h p.2) p.1

theorem dim_le_pullbackGraded (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (b : StructuralData M) {n e : ℕ}
    (he : pairDegree F G * n ≤ e) : (pairDegree F G : ℝ) * FiniteRankModel.size2 (b n) ≤ FiniteRankModel.size2 (pullbackGraded F G (pairDegree F G) b e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dim_fin_zero, mul_zero]
    exact ENNReal.toReal_nonneg
  set T := sigmaMatrices (fun p : Fin n × Fin (pairDegree F G) =>
    X ^ (p.2 : ℕ) * (G ^ (p.1 : ℕ) * F ^ (n - 1 - (p.1 : ℕ)))) e with hT
  have hcol : ∀ r : Fin (pairDegree F G), multMatrix (X ^ (r : ℕ)) (pairDegree F G * (n - 1) + 1) e * powerCoeffMatrix F G (pairDegree F G) n =
      sigmaMatrices (fun i : Fin n => X ^ (r : ℕ) * (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)))) e := fun r =>
    mulMatrix_mul_coeffMatrix _ (fun i => Nat.lt_succ_of_le (natDegree_pow_mul_le i.2)) e
  have hle : (SubmoduleModel.Sub.stack fun _ : Fin (pairDegree F G) => b n).map T ≤ pullbackGraded F G (pairDegree F G) b e := by
    rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
    have hx' := SubmoduleModel.Sub.mem_pi2.1 hx
    have hsplit : act2 M.W T x = ∑ r : Fin (pairDegree F G),
        act2 M.W (multMatrix (X ^ (r : ℕ)) (pairDegree F G * (n - 1) + 1) e * powerCoeffMatrix F G (pairDegree F G) n)
          (fun i => x (i, r)) := by
      simp_rw [hcol]
      funext k
      simp only [hT, arithmeticAction_apply, Finset.sum_apply, sigmaMatrices, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hsplit]
    refine Submodule.sum_mem _ fun r _ => ?_
    have hIndexWeightEq : (X ^ (r : ℕ) : K[X]).natDegree + (pairDegree F G * (n - 1) + 1) ≤ e := by
      rw [natDegree_X_pow]
      have h2 : pairDegree F G * (n - 1) + pairDegree F G = pairDegree F G * n := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      have := r.2
      omega
    have hsub : ((b n).map (powerCoeffMatrix F G (pairDegree F G) n)).map (multMatrix (X ^ (r : ℕ)) (pairDegree F G * (n - 1) + 1) e) ≤
        pullbackGraded F G (pairDegree F G) b e :=
      le_iSup_of_le n (le_iSup_of_le (X ^ (r : ℕ)) (le_iSup_of_le hIndexWeightEq le_rfl))
    refine SubmoduleModel.Sub.le_iff_pointwise.1 hsub ?_
    rw [SubmoduleModel.Sub.map_map2]
    exact SubmoduleModel.Sub.mem_map2.2 ⟨_, hx' r, rfl⟩
  have hKerEqBot : SubmoduleModel.Sub.comap2 T (⊥ : M.Sub (Fin e)) = ⊥ :=
    comap_bot_of_injective2 fun c hc => power_basis_independent hFG hδ he c hc
  have hlg := FiniteRankModel.dim_eq_map_add_ker T (SubmoduleModel.Sub.stack fun _ : Fin (pairDegree F G) => b n)
  rw [hKerEqBot, inf_bot_eq, FiniteRankModel.dim_bot, add_zero, FiniteRankModel.dim_prod] at hlg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlg
  rw [hlg]
  exact FiniteRankModel.dim_strictMono.monotone hle

end Family

section Main

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {F G : K[X]} {𝔟 : SaturatedFamily M}

theorem pullbackSaturated_properties (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (hFamily14 : 𝔟.HasFiniteDegree) :
    (pullbackSaturated F G (pairDegree F G) 𝔟).HasFiniteDegree ∧ (pullbackSaturated F G (pairDegree F G) 𝔟).growthRate = 𝔟.growthRate ∧
      ∀ e, pullbackGraded F G (pairDegree F G) 𝔟.b e ≤ (pullbackSaturated F G (pairDegree F G) 𝔟).b e := by
  have hGrowthNonneg : 0 ≤ 𝔟.growthRate := by
    rw [← 𝔟.dim_eval_eq_growthRate (pointToModel_ne_zero (OnePoint.infty : OnePoint K))]
    exact ENNReal.toReal_nonneg
  have hDefectLeDegree : ∀ n : ℕ, (n : ℝ) * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b n) ≤ 𝔟.degree4 := fun n => le_ciSup hFamily14 n
  have hDeltaLower3 : (0 : ℝ) ≤ pairDegree F G := Nat.cast_nonneg _
  obtain ⟨h1, h2, -, h4, -⟩ := SaturatedFamily.gen_finiteDegree_of_linear_bounds (pullbackGraded_isShiftStable F G (pairDegree F G) 𝔟.b) 𝔟.growthRate
    (pairDegree F G * (𝔟.degree4 + 𝔟.growthRate))
    (fun s e => (FiniteRankModel.dim_strictMono.monotone (pullbackGraded_map_le_genericFiber hFG hδ 𝔟 s e)).trans
      (𝔟.dim_eval_eq_growthRate (pointToModel_ne_zero _)).le)
    (fun e => by
      have hq := dim_le_pullbackGraded hFG hδ 𝔟.b (Nat.mul_div_le e (pairDegree F G))
      have hd := hDefectLeDegree (e / pairDegree F G)
      have hlt : (e : ℝ) < pairDegree F G * ((e / pairDegree F G : ℕ) + 1 : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ e (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hd hDeltaLower3, mul_le_mul_of_nonneg_right hlt.le hGrowthNonneg])
  exact ⟨h1, h2, h4⟩

theorem pullbackSaturated_hasFiniteDegree (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (hFamily14 : 𝔟.HasFiniteDegree) :
    (pullbackSaturated F G (pairDegree F G) 𝔟).HasFiniteDegree :=
  (pullbackSaturated_properties hFG hδ hFamily14).1

theorem growthRate_pullbackSaturated (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (hFamily14 : 𝔟.HasFiniteDegree) :
    (pullbackSaturated F G (pairDegree F G) 𝔟).growthRate = 𝔟.growthRate :=
  (pullbackSaturated_properties hFG hδ hFamily14).2.1

theorem genericFiber_pullbackSaturated (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (hFamily14 : 𝔟.HasFiniteDegree) (s : OnePoint K) :
    (pullbackSaturated F G (pairDegree F G) 𝔟).eval2 (point2 s) = 𝔟.eval2 (point2 (projectivePairEval F G s)) := by
  obtain ⟨-, hrk, hle⟩ := pullbackSaturated_properties hFG hδ hFamily14
  have hFiberLe : 𝔟.eval2 (point2 (projectivePairEval F G s)) ≤ (pullbackSaturated F G (pairDegree F G) 𝔟).eval2 (point2 s) := by
    refine iSup_le fun n => (map_evalRow_le_pullbackGraded hFG hδ 𝔟 s n).trans
      ((SubmoduleModel.Sub.map_mono2 _ (hle _)).trans ?_)
    exact le_iSup (fun e => ((pullbackSaturated F G (pairDegree F G) 𝔟).b e).map (evalRow (point2 s) e)) _
  have heq : FiniteRankModel.size2 ((pullbackSaturated F G (pairDegree F G) 𝔟).eval2 (point2 s)) = FiniteRankModel.size2 (𝔟.eval2 (point2 (projectivePairEval F G s))) := by
    rw [SaturatedFamily.dim_eval_eq_growthRate _ (pointToModel_ne_zero _), SaturatedFamily.dim_eval_eq_growthRate _ (pointToModel_ne_zero _), hrk]
  by_contra hNonzero
  exact (FiniteRankModel.dim_strictMono (lt_of_le_of_ne hFiberLe (Ne.symm hNonzero))).ne heq.symm

theorem degree_pullbackSaturated_le (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (hFamily14 : 𝔟.HasFiniteDegree) :
    (pullbackSaturated F G (pairDegree F G) 𝔟).degree4 ≤ pairDegree F G * 𝔟.degree4 := by
  obtain ⟨-, hrk, hle⟩ := pullbackSaturated_properties hFG hδ hFamily14
  have hDeltaLower3 : (0 : ℝ) ≤ pairDegree F G := Nat.cast_nonneg _
  refine ciSup_le fun e => ?_
  refine ((pullbackSaturated F G (pairDegree F G) 𝔟).monotone_growth_deficit (Nat.le_mul_of_pos_left e hδ)).trans ?_
  have h1 : FiniteRankModel.size2 (pullbackGraded F G (pairDegree F G) 𝔟.b (pairDegree F G * e)) ≤
      FiniteRankModel.size2 ((pullbackSaturated F G (pairDegree F G) 𝔟).b (pairDegree F G * e)) := FiniteRankModel.dim_strictMono.monotone (hle _)
  have h2 := dim_le_pullbackGraded hFG hδ 𝔟.b (le_refl (pairDegree F G * e))
  have h3 : (e : ℝ) * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e) ≤ 𝔟.degree4 := le_ciSup hFamily14 e
  have h4 := mul_le_mul_of_nonneg_left h3 hDeltaLower3
  simp only [hrk, Nat.cast_mul]
  nlinarith

end Main

end ZetaTheory.WeightedSupport2
