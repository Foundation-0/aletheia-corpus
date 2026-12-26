/- Reading edition
Defines diagonal planes and line families in a doubled space, characterizes membership,
proves distinct lines meet trivially and have dimension one half, and shows the doubled
space keeps unit mass.
-/

module
public import P.PrimeCoordinates.P.ProjectiveTripleCompatibilityDefs
public import P.PrimeCoordinates.D.DoublingConstructionDimensions
public import P.PrimeCoordinates.S.SymmetricBernoulliAndCenteredIndicators

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinaryValuation
open MetricCone LocalModels SubmoduleModel FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem dim_inf_eq_mul_of_indep {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    size2 (S ⊓ T) = size2 S * size2 T := by
  have e : S.vectorTimesRow T = (S ⊓ T).map (Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : K)) := by
    refine SubmoduleModel.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨h1, h2⟩ := hx
      refine ⟨fun _ => x ((), ()), ⟨SubmoduleModel.Sub.mem_pi2.1 h1 (), ?_⟩, funext fun _ => by simp [arithmeticAction_apply]⟩
      simpa [act2, Fintype.sum_prod_type] using SubmoduleModel.Sub.mem_pi2.1 (SubmoduleModel.Sub.mem_comap2.1 h2) ()
    · obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := hx
      exact ⟨SubmoduleModel.Sub.mem_pi2.2 fun _ => by simpa [arithmeticAction_apply] using h1,
        SubmoduleModel.Sub.mem_comap2.2 (SubmoduleModel.Sub.mem_pi2.2 fun _ => by simpa [act2, Fintype.sum_prod_type] using h2)⟩
  rw [← h S T (.gen hS) (.gen hT), e, dim_map_of_injective]
  intro x hx
  funext u
  simpa [arithmeticAction_apply] using congrFun hx ((), ())

theorem isIntegerStep_indicator (U : M.Sub Unit) : IsIntegerStep (Filtration2.indicator2 U : M.F) 1 := by
  refine ⟨fun a => ?_, by norm_num [Filtration2.step_indicator], by norm_num [Filtration2.step_indicator]⟩
  have key (n : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le
  simp only [Filtration2.step_indicator, Int.cast_nonpos, Int.ceil_le, Int.cast_zero, by simpa using key 1]

theorem eval_chart_eq_smul_first (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    act2 M.W (evalRow (point2 v) 2) (act2 M.W (symPowMatrix (chartMatrix v) 2) y) = fun _ => c • y 0 := by
  induction v using OnePoint.rec <;> [refine ⟨-1, by simp, ?_⟩; refine ⟨1, one_ne_zero, ?_⟩] <;>
    exact fun y => funext fun _ => by
      simp [arithmeticAction_apply, evalRow, symPowMatrix, linearForm, chartMatrix, point2, Fin.sum_univ_two, Polynomial.coeff_X,
        Polynomial.coeff_one]

theorem le_chart_tensor_of_eval_le {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (evalRow (point2 v) 2) ≤ U) :
    X ≤ (productSub fun j : Fin 2 => (Filtration2.indicator2 U).step ((1 : ℕ) - j)).map (symPowMatrix (chartMatrix v) 2) := by
  obtain ⟨c, hc, hChartWitness⟩ := eval_chart_eq_smul_first (M := M) v
  have hs : symPowMatrix (chartMatrix v) 2 * (symPowMatrix (chartMatrix v) 2)⁻¹ = 1 := by
    refine Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ?_)
    induction v using OnePoint.rec <;> simp [Matrix.det_fin_two, symPowMatrix, linearForm, chartMatrix,
        Polynomial.coeff_one]
  calc X = (X.map (symPowMatrix (chartMatrix v) 2)⁻¹).map (symPowMatrix (chartMatrix v) 2) := by
        rw [SubmoduleModel.Sub.map_map2, hs, SubmoduleModel.Sub.map_one2]
    _ ≤ _ := SubmoduleModel.Sub.map_mono2 _ (le_iInf fun j => ?_)
  refine SubmoduleModel.Sub.map_le_iff_le_comap2.1 ?_
  fin_cases j
  · intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    have key : act2 M.W (symPowMatrix (chartMatrix v) 2)⁻¹ x 0 = c⁻¹ • act2 M.W (evalRow (point2 v) 2) x () := by
      have e := congrFun (hChartWitness (act2 M.W (symPowMatrix (chartMatrix v) 2)⁻¹ x)) ()
      rw [arithmeticAction_comp_apply (symPowMatrix (chartMatrix v) 2), hs, arithmeticAction_one_apply] at e
      rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    convert U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩) using 1
    · norm_num [Filtration2.step_indicator]
    · funext u
      simpa [act2, Fin.sum_univ_two] using key
  · simp [Filtration2.step_indicator]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem eval_le_supportFiberLimit_step (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (evalRow (point2 v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (evalRow (point2 s) 2) ≤ (supportFiberLimit p N (fun v => Filtration2.indicator2 (Λ v)) s).step (N.card - 1) := by
  let D : Data2 M N.card :=
    { g := fun i => chartMatrix (N.equivFin.symm i).1
      det := fun i => by induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [chartMatrix,
          Matrix.det_fin_two_of]
      pairwise_first_rows_independent := chart_first_row_cross_products_ne2 N
      z := fun i => Filtration2.indicator2 (Λ (N.equivFin.symm i).1)
      R := fun _ => 1
      int := fun _ => isIntegerStep_indicator _ }
  have hN : ∀ v, v ∈ N ↔ v ∈ Set.range fun i => (N.equivFin.symm i).1 := fun v =>
    ⟨fun hVMem => ⟨N.equivFin ⟨v, hVMem⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩
  have hg : ∀ i, D.ratio_scalar_descends i (point2 (N.equivFin.symm i).1) = 0 := fun i => by
    simp only [Data2.ratio_scalar_descends, D]
    induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [chartMatrix, point2]
  have hidx : D.stepIndex (N.card - 1) = 2 := by
    simp [Data2.stepIndex, Data2.degree2, D]
  have hs : point2 s ≠ 0 := by induction s using OnePoint.rec <;> simp [point2, Prod.ext_iff]
  rw [supportFiberLimit_eq_filtration p N _ s D _ hN hg (fun _ => rfl), Data2.supportFiltration_eval_step, hidx, Data2.eval_generatedFamily_eq_diagonal D 2 hs]
  exact SubmoduleModel.Sub.map_mono2 _ (le_trans (le_iInf fun i => le_chart_tensor_of_eval_le (h _ (N.equivFin.symm i).2)) (D.sections_le_saturatedFamily le_rfl))

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def diagonalPlane (M : FiniteRankModel.{0} K) : (doubledModel M).Sub (Fin 2) :=
  (flat (M := M.toSubmoduleModel)).symm (Sub.mapVector (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def joinedRays (M : FiniteRankModel.{0} K) (s : OnePoint K) : (doubledModel M).Sub Unit := (diagonalPlane M).map (evalRow (point2 s) 2)

def swappedCoordinates (s : OnePoint K) : Fin 2 → K := ![(point2 s).2, (point2 s).1]

private theorem flat_joinedRays_eq_map (s : OnePoint K) : flat (joinedRays M s : (M.toSubmoduleModel.power2 (Fin 2)).Sub Unit) =
    (⊤ : M.Sub Unit).mapVector fun q : Unit × Fin 2 => swappedCoordinates s q.2 := by
  refine (SubmoduleModel.flat_map (M := M.toSubmoduleModel) (evalRow (point2 s) 2) (diagonalPlane M)).trans ?_
  rw [diagonalPlane, flat.apply_symm_apply, SubmoduleModel.Sub.map_vectorImage]
  congr 1
  funext ⟨u, k⟩
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, powerMatrix, evalRow, swappedCoordinates, Fintype.sum_prod_type]

theorem mem_lineFamily_iff {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (joinedRays M s).1 ↔ ∃ w : M.W, x = fun _ k => swappedCoordinates s k • w := by
  show (fun p : Unit × Fin 2 => x p.1 p.2) ∈ (flat (joinedRays M s : (M.toSubmoduleModel.power2 (Fin 2)).Sub Unit)).1 ↔ _
  rw [flat_joinedRays_eq_map, SubmoduleModel.Sub.mem_vectorImage]
  simp [funext_iff]

theorem line_coordinate_det_ne_zero {s s' : OnePoint K} (h : s ≠ s') : swappedCoordinates s 0 * swappedCoordinates s' 1 - swappedCoordinates s 1 * swappedCoordinates s' 0 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [swappedCoordinates, point2,
      sub_eq_zero, eq_comm]

theorem lineFamily_inf_eq_bot {s s' : OnePoint K} (h : s ≠ s') : joinedRays M s ⊓ joinedRays M s' = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨w, rfl⟩ := mem_lineFamily_iff.1 hx.1
  obtain ⟨w', hw'⟩ := mem_lineFamily_iff.1 hx.2
  have e0 := congrFun (congrFun hw' ()) 0
  have e1 := congrFun (congrFun hw' ()) 1
  have hw : (swappedCoordinates s 0 * swappedCoordinates s' 1 - swappedCoordinates s 1 * swappedCoordinates s' 0) • w = 0 := by
    rw [sub_smul, mul_smul, mul_smul, smul_comm (swappedCoordinates s 0), smul_comm (swappedCoordinates s 1), e0, e1,
      smul_comm (swappedCoordinates s' 1), sub_self]
  rw [smul_eq_zero_iff_right (line_coordinate_det_ne_zero h)] at hw
  exact SubmoduleModel.Sub.mem_bot2.2 (by simp [hw]; rfl)

theorem dim_lineFamily (hM : M.mass2 = 1) (s : OnePoint K) : size2 (joinedRays M s) = 1 / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, swappedCoordinates s k = 1 := by
    induction s using OnePoint.rec <;> simp [swappedCoordinates, point2, Fin.exists_fin_two]
  rw [show size2 (M := doubledModel M) (joinedRays M s) = size2 (M := M) (flat (joinedRays M s : (M.toSubmoduleModel.power2 (Fin 2)).Sub Unit)) / 2
    from dim_doubled_eq_half_flat _, flat_joinedRays_eq_map, SubmoduleModel.Sub.mapVector, dim_map_of_injective, FiniteRankModel.dim_top, hM]
  · norm_num
  · intro x hx
    funext u
    simpa [arithmeticAction_apply, hk] using congrFun hx ((), k)

theorem mass_doubled (hM : M.mass2 = 1) : (doubledModel M).mass2 = 1 := by
  rw [FiniteRankModel.mass2, show size2 (M := doubledModel M) (⊤ : (doubledModel M).Sub Unit) =
    size2 (M := M) (flat (⊤ : (M.toSubmoduleModel.power2 (Fin 2)).Sub Unit)) / 2 from dim_doubled_eq_half_flat _, OrderIso.map_top, FiniteRankModel.dim_top, hM]
  norm_num

theorem lineFamily_invariant_compLeft (f : Module.End K M.W) (s : OnePoint K) : (joinedRays M s).BoundedTensorSublattice (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := mem_lineFamily_iff.1 hx
  exact mem_lineFamily_iff.2 ⟨f w, funext fun _ => funext fun k => map_smul f (swappedCoordinates s k) w⟩
end AuxiliaryTheory.PrimeCoordinates.BinaryValuation
