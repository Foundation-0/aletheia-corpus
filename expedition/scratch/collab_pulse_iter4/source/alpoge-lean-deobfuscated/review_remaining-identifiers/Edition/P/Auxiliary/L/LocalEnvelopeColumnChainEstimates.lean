/- Reading edition
Proves an integral bound for functions dominated by increments of an antitone function,
defines tower spans, and uses column chains of subspaces to bound slope coefficients by
dimension increments.
-/

module

public import P.Auxiliary.S.SpanOfBoundedElementsCalculus

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace IntegerMatrix2
open SubmoduleModel SubmoduleModel.Sub

theorem integral_le_shift_mul_bound {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g)
    (hStepAux5 : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have hIntegralUpperBound : ∀ T, c ≤ T → ∫ a in c..T, h a ≤ δ * g (c - δ) := fun T hT => by
    have hgs : IntervalIntegrable (fun a => g (a - δ)) volume c T :=
      (hg.comp_monotone fun _ _ hab => sub_le_sub_right hab δ).intervalIntegrable
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hT hh.intervalIntegrable
      (hgs.sub hg.intervalIntegrable) fun a ha => h₂ a ha.1).trans ?_
    rw [intervalIntegral.integral_sub hgs hg.intervalIntegrable,
      intervalIntegral.integral_comp_sub_right g δ,
      intervalIntegral.integral_interval_sub_interval_comm hg.intervalIntegrable
        hg.intervalIntegrable hg.intervalIntegrable]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hδ)
      hg.intervalIntegrable intervalIntegrable_const fun a (ha : a ∈ Set.Icc (c - δ) c) => hg ha.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h1
    linarith [intervalIntegral.integral_nonneg (μ := volume) (sub_le_self T hδ) fun a _ => hStepAux5 a]
  rw [← integral_add_compl (s := Set.Iic c) measurableSet_Iic hh, Set.compl_Iic]
  linarith [setIntegral_nonpos (μ := volume) measurableSet_Iic h₁, le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id)
    (Filter.eventually_atTop.2 ⟨c, hIntegralUpperBound⟩)]
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def towerSpan (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  columnImageSpan (intMatrixCast K v) fun i => (y i).step (a - β i)

theorem integrand_eq_dim_sub_rank (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    normalizedStepDimension v y β a = FiniteRankModel.size2 (towerSpan v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  unfold normalizedStepDimension towerSpan
  rw [columnSpan_eq_span_cast]
theorem antitone_shifted_span (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (towerSpan v y β) := by
  exact fun a a' haEq2 => shift_span_mono _ fun i => (y i).anti (by linarith)
theorem column_step_le_shifted_span (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).mapVector (fun j => (v j i : K)) ≤ towerSpan v y β a := by
  exact mapVector_le_columnSpan (M := M.toSubmoduleModel) (intMatrixCast K v) (fun i => (y i).step (a - β i)) i
theorem lower_tail_factor_le_two_div_pow [DecidableEq ρ] (hm : M.mass2 = 1) {v : Matrix ρ κ ℤ} (hWitness : HasStandardBasisColumns v)
    {y : κ → M.F}
    {β sh : κ → ℝ} (hShiftLift2 : ∀ β', integratedStepDimension v y β + ∑ i, sh i * (β' i - β i) ≤ integratedStepDimension v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (hStepAux5 : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).mapVector (fun j => (v j k : K)) ≤ towerSpan v y β a)
    (h₂ : ∀ a, c < a → FiniteRankModel.size2 (M := M)
      (towerSpan v y β a ⊔ ((y k).step (a - δ - β k)).mapVector fun j => (v j k : K)) -
      FiniteRankModel.size2 (towerSpan v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  obtain ⟨β', hβ'⟩ : ∃ β' : κ → ℝ, β' = β + Pi.single k δ := ⟨_, rfl⟩
  have hs : ∀ a, FiniteRankModel.size2 (towerSpan v y β' a) ≤
      FiniteRankModel.size2 (towerSpan v y β a ⊔ ((y k).step (a - δ - β k)).mapVector fun j => (v j k : K)) := fun a =>
    FiniteRankModel.dim_strictMono.monotone <| le_of_component_bounds fun i => by
      by_cases hi : i = k
      · rw [hi, show a - β' k = a - δ - β k by rw [hβ', Pi.add_apply, Pi.single_eq_same]; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (column_step_le_shifted_span v y β a i).trans le_sup_left
  have hi := integral_le_shift_mul_bound
    ((integrable_centered_column_dim hm hWitness y β').sub (integrable_centered_column_dim hm hWitness y β)) hg hStepAux5 hδ.le
    (fun a ha => by
      have := hs a
      rw [sup_eq_left.2 (h₁ a ha)] at this
      simp only [Pi.sub_apply, integrand_eq_dim_sub_rank]; linarith)
    (fun a ha => by simp only [Pi.sub_apply, integrand_eq_dim_sub_rank]; linarith [hs a, h₂ a ha])
  rw [integral_sub' (integrable_centered_column_dim hm hWitness y β') (integrable_centered_column_dim hm hWitness y β)] at hi
  have := hShiftLift2 β'
  rw [show ∑ i, sh i * (β' i - β i) = sh k * δ by simp [hβ', Pi.single_apply, mul_ite]] at this
  unfold integratedStepDimension at this
  exact le_of_mul_le_mul_right (by linarith) hδ
structure ColumnChain [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = columnImageSpan 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ mapVector (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def scaledExtendedFiltrations (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def extendedShifts (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem fromCols_one_has_basis_columns [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    HasStandardBasisColumns (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := by
  exact fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩
omit [Fintype ρ] [Fintype κ] in
theorem fromCols_one_cast_left [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]
namespace ColumnChain
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → M.Sub ρ}
  (h : ColumnChain y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (hTheta13 : 0 < ϑ)
include h

theorem le_succ2 (i : Fin n) : S i ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_left
theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (h.le_succ2 ⟨m, by omega⟩)
theorem image_le_of_bound (i : Fin n) : mapVector (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_right
theorem sum_dims_and_increments_eq_card (hm : M.mass2 = 1) :
    ∑ k, Sum.elim (fun j => FiniteRankModel.size2 ((y j).step (b j)))
      (fun i : Fin n => FiniteRankModel.size2 (S (i + 1)) - FiniteRankModel.size2 (S i)) k = Fintype.card ρ := by
  have e := Finset.sum_range_sub (fun i => FiniteRankModel.size2 (S i)) n
  rw [h.last, FiniteRankModel.dim_top, hm, mul_one, h.zero, dim_columnSpan_one, ← Fin.sum_univ_eq_sum_range] at e
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  linarith
include hξ hTheta13

theorem chain_le_shifted_span {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ towerSpan (Matrix.fromCols 1 v) (scaledExtendedFiltrations n y ξ) (extendedShifts n b ξ ϑ) a := by
  induction k with
  | zero =>
    refine h.zero.le.trans (le_of_component_bounds fun j => ?_)
    have hj := column_step_le_shifted_span (Matrix.fromCols 1 v) (scaledExtendedFiltrations n y ξ) (extendedShifts n b ξ ϑ) a (.inl j)
    rw [fromCols_one_cast_left] at hj
    simp only [scaledExtendedFiltrations, extendedShifts, Sum.elim_inl, Filtration2.smul_step_of_ne_zero hξ] at hj
    refine (vectorImage_mono _ ((y j).anti ?_)).trans hj
    rw [div_le_iff₀ (mod_cast pos_iff_ne_zero.2 hξ)]
    linarith [show a ≤ 0 by simpa using ha]
  | succ m ih =>
    have hm' : m < n := by omega
    refine (h.succ ⟨m, hm'⟩).le.trans
      (sup_le (ih (by omega) (ha.trans (by push_cast; linarith))) ?_)
    have hc := column_step_le_shifted_span (Matrix.fromCols 1 v) (scaledExtendedFiltrations n y ξ) (extendedShifts n b ξ ϑ) a (.inr ⟨m, hm'⟩)
    have hz : a - extendedShifts n b ξ ϑ (.inr ⟨m, hm'⟩) ≤ 0 := by
      simp only [extendedShifts, Sum.elim_inr, Fin.val_mk]; push_cast at ha; linarith
    rwa [show scaledExtendedFiltrations n y ξ (.inr ⟨m, hm'⟩) = 0 from rfl, Filtration2.zero_step, if_pos hz] at hc
variable (hm : M.mass2 = 1) {sh : ρ ⊕ Fin n → ℝ}
  (hShiftLift2 : ∀ β', integratedStepDimension (Matrix.fromCols 1 v) (scaledExtendedFiltrations n y ξ) (extendedShifts n b ξ ϑ) +
      ∑ i, sh i * (β' i - extendedShifts n b ξ ϑ i) ≤
    integratedStepDimension (Matrix.fromCols 1 v) (scaledExtendedFiltrations n y ξ) β')
include hm hShiftLift2

theorem right_subgradient_le_dim_increment (i : Fin n) : sh (.inr i) ≤ FiniteRankModel.size2 (S (i + 1)) - FiniteRankModel.size2 (S i) := by
  have hD0 : 0 ≤ FiniteRankModel.size2 (S (i + 1)) - FiniteRankModel.size2 (S i) :=
    sub_nonneg.2 (FiniteRankModel.dim_strictMono.monotone (h.le_succ2 i))
  refine (lower_tail_factor_le_two_div_pow
    (g := fun a => if a ≤ -(ϑ * ((i : ℕ) + 1)) then FiniteRankModel.size2 (S (i + 1)) - FiniteRankModel.size2 (S i) else 0)
    (c := -(ϑ * ((i : ℕ) + 1))) hm (fromCols_one_has_basis_columns v) hShiftLift2 (.inr i)
    (fun a a' _ => by beta_reduce; split_ifs <;> linarith)
    (fun a => by beta_reduce; split_ifs <;> linarith)
    hTheta13 (fun a ha => (vectorImage_mono _ le_top).trans ((h.image_le_of_bound i).trans
      (h.chain_le_shifted_span hξ hTheta13 (k := (i : ℕ) + 1) i.isLt (by push_cast; linarith)))) fun a ha => ?_).trans
    (by rw [if_pos (by linarith)])
  beta_reduce
  by_cases ha' : a ≤ -(ϑ * (i : ℕ))
  · rw [if_pos (by linarith), if_neg (not_le.2 ha)]
    exact (sub_le_sub_right
      (FiniteRankModel.dim_strictMono.monotone (sup_le_sup_left (vectorImage_mono _ le_top) _)) _).trans
      ((dim_sup_sub_antitone (h.chain_le_shifted_span hξ hTheta13 i.isLt.le ha') (mapVector (fun j => (v j i : K)) ⊤)).trans_eq
        (by rw [← h.succ i, sub_zero]))
  · push_neg at ha'
    have hz : ¬ (a - ϑ - extendedShifts n b ξ ϑ (.inr i) ≤ 0) := by
      simp only [extendedShifts, Sum.elim_inr]; push_neg; linarith
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 ha),
      show scaledExtendedFiltrations n y ξ (.inr i) = 0 from rfl, Filtration2.zero_step, if_neg hz,
      sup_eq_left.2 ((vectorImage_mono _ bot_le).trans
        (column_step_le_shifted_span (Matrix.fromCols 1 v) (scaledExtendedFiltrations n y ξ) (extendedShifts n b ξ ϑ) a (.inr i)))]
    simp
theorem left_subgradient_le_shifted_dim (j : ρ) : sh (.inl j) ≤ FiniteRankModel.size2 ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  refine (lower_tail_factor_le_two_div_pow (g := fun a => FiniteRankModel.size2 ((y j).step ((a - extendedShifts n b ξ ϑ (.inl j)) / ξ)))
    (c := -(ϑ * n)) (δ := 1) hm (fromCols_one_has_basis_columns v) hShiftLift2 (.inl j)
    (fun a a' haEq2 => FiniteRankModel.dim_strictMono.monotone ((y j).anti (by gcongr)))
    (fun a => FiniteRankModel.dim_nonneg _) one_pos
    (fun a ha => le_top.trans (h.last.symm.le.trans (h.chain_le_shifted_span hξ hTheta13 le_rfl ha)))
    fun a _ => ?_).trans
    (le_of_eq ?_)
  · have hb := column_step_le_shifted_span (Matrix.fromCols 1 v) (scaledExtendedFiltrations n y ξ) (extendedShifts n b ξ ϑ) a (.inl j)
    simp only [scaledExtendedFiltrations, Sum.elim_inl, Filtration2.smul_step_of_ne_zero hξ] at hb ⊢
    exact dim_sup_mapVector_sub_le _ ((y j).anti (by gcongr; linarith)) hb
  · congr 2
    simp only [extendedShifts, Sum.elim_inl]
    field_simp
    ring
end ColumnChain

theorem tendsto_dim_step_sub_div_exp (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => FiniteRankModel.size2 (y.step (b - c / Real.exp t))) atTop
      (𝓝 (FiniteRankModel.size2 (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (by gcongr)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (by linarith [div_pos hc (Real.exp_pos t)]))
    rw [y.left b]
    refine le_iInf₂ fun b' hb' => iInf_le_of_le (Real.log (c / (b - b'))) (y.anti ?_)
    rw [Real.exp_log (div_pos hc (sub_pos.2 hb')), div_div_cancel₀ hc.ne']
    linarith
  have := CompleteValuedLattice.tendsto_val_iInf hanti
  rwa [e] at this
end IntegerMatrix2
end AuxiliaryTheory
