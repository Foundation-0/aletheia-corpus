/- Reading edition
Builds an affine chart for modular point families by splitting coordinates into lattice
and complement parts, proves embedding, injectivity, Lipschitz and modelled-function
closure facts, and assembles a coordinate frame from toolkit hypotheses.
-/

import Mathlib
import P.AdditionalResults.M.ModularPointCountReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.PointCountReduction.ModularChartConstruction

noncomputable section

open Filter Topology ModularFiniteness.F ModularFiniteness.PointCountReduction

theorem eventually_one_le : ∀ᶠ m in PointCountHypotheses, 1 ≤ m :=
  Filter.Eventually.filter_mono (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    (eventually_ge_atTop 1)

theorem exists_point_of_eventually {α : Type} {T : ℕ → ℝ} (hT : ModularFiniteness.GL.baseMultiplicity T) {S : FinsetSequence α} (hB : EventuallyPowerLowerBound T S)
    {P : ℕ → α → Prop} (hP : On2 S P) : ∃ m x, x ∈ S m ∧ P m x := by
  obtain ⟨η, -, hb⟩ := hB
  obtain ⟨m, hm1, hPm2⟩ := (hb.and hP).exists
  have h0 : 0 < T m ^ η := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hT.2 m)) _
  have hc : 0 < (S m).card := by exact_mod_cast h0.trans_le hm1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
  exact ⟨m, x, hx, hPm2 x hx⟩

theorem total_degree_X_mul_C_le_one {σ : Type} (v : σ) (z : ℂ) :
    (MvPolynomial.X v * MvPolynomial.C z : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

theorem total_degree_X_le_one3 {σ : Type} (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

theorem model_relations_linear_holds : ModularFiniteness.PointCountReduction.modelRelationsLinear := by
  intro n k c c' pr a ζ l
  rcases l with e | l
  · simp only [AugmentedCoordinateModelBound, Sum.elim_inl]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (total_degree_X_mul_C_le_one _ _) (total_degree_X_le_one3 _))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (total_degree_X_mul_C_le_one _ _) (total_degree_X_le_one3 _))
  · simp only [AugmentedCoordinateModelBound, Sum.elim_inr]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (total_degree_X_le_one3 _))
    rw [MvPolynomial.totalDegree_C]
    exact zero_le_one

theorem model_relations_vanish_holds : ModularFiniteness.PointCountReduction.modelRelationsVanish := by
  intro n k c c' pr generators6 a d ζ h l
  obtain ⟨-, -, hBound48, hLin2⟩ := h
  rcases l with e | l
  · obtain ⟨-, hm, -⟩ := hBound48 e
    simp only [comm2] at hm
    simp only [AugmentedCoordinateModelBound, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    linear_combination hm
  · simp only [AugmentedCoordinateModelBound, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    linear_combination hLin2 l

theorem model_swap_property_holds : ModularFiniteness.PointCountReduction.modelSwapProperty := by
  intro n k c c' pr generators6 T a d d' ζ ζ' h h' hr
  obtain ⟨⟨hG, hIm, -, -⟩, -, hn, hReEq9, hImPos8⟩ := h
  obtain ⟨⟨-, -, hp', -⟩, hd', -, -, -⟩ := h'
  refine ⟨⟨hG, hIm, fun e => ⟨(hp' e).1, ?_, (hp' e).2.2⟩, fun l => ?_⟩, hd', hn, hReEq9, hImPos8⟩
  · have h1 := hr (Sum.inl e)
    simp only [AugmentedCoordinateModelBound, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C] at h1
    simp only [comm2]
    linear_combination h1
  · have h1 := hr (Sum.inr l)
    simp only [AugmentedCoordinateModelBound, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h1
    linear_combination h1

theorem bounded_solution_mono_bound {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ)} {T T' : ℝ} (hT : T ≤ T') {a : Fin c' → Fin k → ℤ}
    {d : MatrixCoeffIndex c c' → ℤ} {ζ : FinSumIndex n k → ℂ} (h : boundedModularSolution pr generators6 T a d ζ) : boundedModularSolution pr generators6 T' a d ζ :=
  ⟨h.1, fun e => (h.2.1 e).trans hT, fun v => (h.2.2.1 v).trans hT, h.2.2.2.1, h.2.2.2.2⟩

def concatCoords {n k : ℕ} (z : FinSumIndex n k → ℂ) : Fin (n + k) → ℂ := fun i => z (finSumFinEquiv.symm i)

theorem split_join_coords {n k : ℕ} (z : FinSumIndex n k → ℂ) : splitCoords (concatCoords z) = z := by
  funext v
  simp [splitCoords, concatCoords]

theorem split_coords_injective {n k : ℕ} {x y : Fin (n + k) → ℂ} (h : splitCoords x = splitCoords y) : x = y := by
  funext i
  have h1 := congrFun h (finSumFinEquiv.symm i)
  simpa [splitCoords] using h1

theorem atypical_of_algebraic_deformation {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ} {m : ℕ}
    {p : Fin (n + k) → ℂ} (h : hasAlgebraicDeformation (modularModel pr generators6 T a) m p) : hasAtypicalDeformation pr generators6 (a m) (splitCoords p) := by
  obtain ⟨d, ζ, hd, hζ, h0, hNonzero, hR, hH⟩ := h
  refine ⟨d, fun s => splitCoords (ζ s), hd, ?_, ?_, ?_, hR, hH⟩
  · rw [analyticAt_pi_iff]
    intro v
    have hp : AnalyticAt ℂ (fun x : Fin (n + k) → ℂ => x (finSumFinEquiv v)) (ζ 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
        (finSumFinEquiv v)).analyticAt _
    exact hp.comp hζ
  · show splitCoords (ζ 0) = splitCoords p
    rw [h0]
  · intro hZero2
    apply hNonzero
    filter_upwards [hZero2] with s hs
    exact split_coords_injective hs

theorem no_sequence_implies_count_holds : ModularFiniteness.PointCountReduction.noSequenceImpliesCount := by
  intro H n k c c' pr generators6 ε hε
  classical
  by_contra hNonzero
  have key : ∀ c0 : ℝ, ∃ T : ℝ, 1 ≤ T ∧ ∃ (a : Fin c' → Fin k → ℤ) (CellAssignment : Finset (FinSumIndex n k → ℂ)),
      (∀ ζ ∈ CellAssignment, ∃ d : MatrixCoeffIndex c c' → ℤ, boundedModularSolution pr generators6 T a d ζ) ∧ c0 * T ^ ε < (CellAssignment.card : ℝ) ∧
      ∀ p ∈ CellAssignment, ¬ hasAtypicalDeformation pr generators6 a p := by
    intro c0
    by_contra h'
    apply hNonzero
    refine ⟨c0, fun T hT a CellAssignment hAux hc => ?_⟩
    by_contra h''
    exact h' ⟨T, hT, a, CellAssignment, hAux, hc, fun p hp hA => h'' ⟨p, hp, hA⟩⟩
  choose T hOneLeT19 a CellAssignment hAux hc hA using fun m : ℕ => key (m : ℝ)
  choose G hG using hAux
  let T' : ℕ → ℝ := fun m => max (T m) m
  let S : SetSequence (n + k) 0 := fun m => (CellAssignment m).image (fun z => (concatCoords z, (0 : Fin 0 → ℂ)))
  let g : ℕ → X (n + k) 0 → MatrixCoeffIndex c c' → ℤ :=
    fun m x => if h : splitCoords x.1 ∈ CellAssignment m then G m (splitCoords x.1) h else 0
  refine H n k c c' pr generators6 T' a S g ?_ ?_ ?_
  · refine ⟨?_, fun m => le_trans (hOneLeT19 m) (le_max_left _ _)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) PointCountHypotheses atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
    have hx1 : splitCoords x.1 ∈ CellAssignment m := by
      rw [← hzx, split_join_coords]
      exact hz
    have hg : g m x = G m (splitCoords x.1) hx1 := dif_pos hx1
    refine ⟨?_, ?_⟩
    · show boundedModularSolution pr generators6 (T' m) (a m) (g m x) (splitCoords x.1)
      rw [hg]
      exact bounded_solution_mono_bound (le_max_left _ _) (hG m _ hx1)
    · intro hMem
      exact hA m _ hx1 (atypical_of_algebraic_deformation hMem)
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [eventually_one_le] with m hm
    have hcard : (S m).card = (CellAssignment m).card := by
      refine Finset.card_image_of_injective _ (fun z w hzw => ?_)
      have h1 := congrArg (fun x : X (n + k) 0 => splitCoords x.1) hzw
      simpa [split_join_coords] using h1
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hOneLeTPowEps : 1 ≤ T m ^ ε := Real.one_le_rpow (hOneLeT19 m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) hOneLeTPowEps
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (hOneLeT19 m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

theorem log_sq_le_rpow5 (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ (4 / η ^ 2) * x ^ η := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (η / 2) / (η / 2) :=
    Real.log_le_rpow_div (by linarith) (by linarith)
  have h2 : (x ^ (η / 2)) ^ 2 = x ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have hEtaNe3 : η ≠ 0 := hη.ne'
  calc Real.log x ^ 2 ≤ (x ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (4 / η ^ 2) * (x ^ (η / 2)) ^ 2 := by
      field_simp
      ring
    _ = _ := by rw [h2]

def imagPartRegion {N : ℕ} (T : ℕ → ℝ) (m : ℕ) (x : X N 0) (j : Fin N) : Fin 3 :=
  if BoxInputIndex T m < (x.1 j).im then 0 else if (x.1 j).im < -BoxInputIndex T m then 1 else 2

theorem box_input_index_nonneg (T : ℕ → ℝ) (m : ℕ) : 0 ≤ BoxInputIndex T m := by
  unfold BoxInputIndex
  positivity

theorem sign_normalization_holds : ModularFiniteness.PointCountReduction.signNormalization := by
  intro hP n k c c' pr generators6 T a S g hT hCond9 hSpecialLinear2 hMax
  classical
  let F : (Fin (n + k) → Fin 3) → SetSequence (n + k) 0 :=
    fun P m => (S m).filter (fun x => imagPartRegion T m x = P)
  obtain ⟨P, S', hs, hb, hsF⟩ := hP (X (n + k) 0) T hT.1 S (Fin (n + k) → Fin 3) F hSpecialLinear2
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, imagPartRegion T m x = P := fun m x hx =>
    (Finset.mem_filter.mp (hsF m hx)).2
  let σ : Fin (n + k) → ℝ := fun j => if P j = 1 then -1 else 1
  refine ⟨S', σ, hs, hb, ?_, ?_, ?_⟩
  · intro j
    by_cases h : P j = 1
    · right
      simp [σ, h]
    · left
      simp [σ, h]
  · intro i
    show (if P (Fin.castAdd k i) = 1 then (-1 : ℝ) else 1) = 1
    rw [if_neg]
    intro hPi
    obtain ⟨m, x, hx, hXSpec⟩ := exists_point_of_eventually hT hb (eventuallyOn_of_subfamily hCond9 hs)
    have hIm : 1 / 2 ≤ (x.1 (Fin.castAdd k i)).im := by
      have h1 := hXSpec.1.2.2.2.2 i
      simpa [splitCoords] using h1
    have hp1 : imagPartRegion T m x (Fin.castAdd k i) = 1 := by rw [hpat m x hx]; exact hPi
    unfold imagPartRegion at hp1
    have hL := box_input_index_nonneg T m
    split_ifs at hp1 with h1 h2
    · exact absurd hp1 (by decide)
    · linarith
    · exact absurd hp1 (by decide)
  · intro j hj
    have hPjNeTwo : P j = 2 → False := by
      intro h2
      apply hj
      rw [← hMax S' hs hb]
      show _ ∈ ModularFiniteness.GL.nearlyConstantImDirections T S'
      intro η hη
      refine ⟨4 / η ^ 2, Filter.Eventually.of_forall fun m' => ⟨0, fun y hy => ?_⟩⟩
      have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
          (y.1 j).im := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb'
          simp [Pi.single_eq_of_ne hb']
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      have hy2 : imagPartRegion T m' y j = 2 := by rw [hpat m' y hy]; exact h2
      unfold imagPartRegion at hy2
      have hb2 : |(y.1 j).im| ≤ BoxInputIndex T m' := by
        split_ifs at hy2 with h1 h2'
        · exact absurd hy2 (by decide)
        · exact absurd hy2 (by decide)
        · rw [abs_le]
          constructor <;> linarith
      rw [hsum, sub_zero]
      exact hb2.trans (log_sq_le_rpow5 η hη (T m') (hT.2 m'))
    refine Filter.Eventually.of_forall fun m x hx => ?_
    have hpj : imagPartRegion T m x j = P j := congrFun (hpat m x hx) j
    unfold imagPartRegion at hpj
    split_ifs at hpj with h1 h2
    · have hσ : σ j = 1 := by simp [σ, ← hpj]
      show BoxInputIndex T m < σ j * (x.1 j).im
      rw [hσ, one_mul]
      exact h1
    · have hσ : σ j = -1 := by simp [σ, ← hpj]
      show BoxInputIndex T m < σ j * (x.1 j).im
      rw [hσ]
      linarith
    · exact (hPjNeTwo hpj.symm).elim

section Asymptotics2

variable {N ℓ : ℕ} {T : ℕ → ℝ} {S : SetSequence N ℓ}

theorem modelled_of_eq {f g : ℕ → X N ℓ → ℂ} (h : isModelledFunction T S f) (e : f = g) : isModelledFunction T S g := e ▸ h

theorem modelled_const_one (hLimit8 : constCoordClosed) (hT : Tendsto T PointCountHypotheses atTop) : isModelledFunction T S (fun _ _ => (1 : ℂ)) :=
  (hLimit8 N ℓ T hT S).1

theorem modelled_coord (hLimit8 : constCoordClosed) (hT : Tendsto T PointCountHypotheses atTop) (i : Fin N) :
    isModelledFunction T S (fun _ x => x.1 i) :=
  (hLimit8 N ℓ T hT S).2 i

theorem modelled_const_mul (hAverage : scalarMulClosed) (hT : Tendsto T PointCountHypotheses atTop) (a : ℕ → ℂ) {f : ℕ → X N ℓ → ℂ}
    (hf : isModelledFunction T S f) : isModelledFunction T S (fun m x => a m * f m x) := hAverage N ℓ T hT S a f hf

theorem modelled_const (hAverage : scalarMulClosed) (hLimit8 : constCoordClosed) (hT : Tendsto T PointCountHypotheses atTop) (a : ℕ → ℂ) :
    isModelledFunction T S (fun m _ => a m) :=
  modelled_of_eq (modelled_const_mul hAverage hT a (modelled_const_one hLimit8 hT)) (by funext m x; simp)

theorem modelled_add (hSmallSubgroup : ClosedUnderAdd) (hT : Tendsto T PointCountHypotheses atTop) {f g : ℕ → X N ℓ → ℂ} (hf : isModelledFunction T S f)
    (hg : isModelledFunction T S g) : isModelledFunction T S (fun m x => f m x + g m x) := hSmallSubgroup N ℓ T hT S f g hf hg

theorem modelled_mul (h1b : ClosedUnderMul) (hT : Tendsto T PointCountHypotheses atTop) {f g : ℕ → X N ℓ → ℂ} (hf : isModelledFunction T S f)
    (hg : isModelledFunction T S g) : isModelledFunction T S (fun m x => f m x * g m x) := h1b N ℓ T hT S f g hf hg

theorem modelled_sub (hSmallSubgroup : ClosedUnderAdd) (hAverage : scalarMulClosed) (hT : Tendsto T PointCountHypotheses atTop) {f g : ℕ → X N ℓ → ℂ}
    (hf : isModelledFunction T S f) (hg : isModelledFunction T S g) : isModelledFunction T S (fun m x => f m x - g m x) :=
  modelled_of_eq (modelled_add hSmallSubgroup hT hf (modelled_const_mul hAverage hT (fun _ => -1) hg)) (by funext m x; ring)

theorem modelled_sum (hSmallSubgroup : ClosedUnderAdd) (hAverage : scalarMulClosed) (hLimit8 : constCoordClosed) (hT : Tendsto T PointCountHypotheses atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, isModelledFunction T S (f i)) :
    isModelledFunction T S (fun m x => ∑ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact modelled_of_eq (modelled_const hAverage hLimit8 hT (fun _ => 0)) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact modelled_of_eq (modelled_add hSmallSubgroup hT h1 h2) (by funext m x; rw [Finset.sum_insert ha])

theorem modelled_prod (h1b : ClosedUnderMul) (hLimit8 : constCoordClosed) (hT : Tendsto T PointCountHypotheses atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, isModelledFunction T S (f i)) :
    isModelledFunction T S (fun m x => ∏ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact modelled_of_eq (modelled_const_one hLimit8 hT) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact modelled_of_eq (modelled_mul h1b hT h1 h2) (by funext m x; rw [Finset.prod_insert ha])

theorem modelled_pow (h1b : ClosedUnderMul) (hLimit8 : constCoordClosed) (hT : Tendsto T PointCountHypotheses atTop) {f : ℕ → X N ℓ → ℂ}
    (hf : isModelledFunction T S f) (k : ℕ) : isModelledFunction T S (fun m x => f m x ^ k) := by
  induction k with
  | zero => exact modelled_of_eq (modelled_const_one hLimit8 hT) (by funext m x; simp)
  | succ k ih => exact modelled_of_eq (modelled_mul h1b hT ih hf) (by funext m x; ring)

theorem modelled_mvpoly_eval (hSmallSubgroup : ClosedUnderAdd) (h1b : ClosedUnderMul) (hAverage : scalarMulClosed) (hLimit8 : constCoordClosed)
    (hT : Tendsto T PointCountHypotheses atTop) {K : Type} [Fintype K] (a : K → ℕ → X N ℓ → ℂ)
    (ha : ∀ k, isModelledFunction T S (a k)) (Q : ℕ → MvPolynomial K ℂ) (δ : ℕ)
    (hQ : ∀ m, (Q m).totalDegree ≤ δ) :
    isModelledFunction T S (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) := by
  classical
  let A : Finset (K →₀ ℕ) := Finset.univ.image
    (fun α : K → Fin (δ + 1) => Finsupp.equivFunOnFinite.symm (fun k => (α k : ℕ)))
  have hsub : ∀ m, (Q m).support ⊆ A := by
    intro m d hd
    have h1 := MvPolynomial.le_totalDegree hd
    have hk : ∀ k, d k ≤ δ := by
      intro k
      by_cases hk : k ∈ d.support
      · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
          _ = d.sum (fun _ e => e) := rfl
          _ ≤ δ := h1.trans (hQ m)
      · rw [Finsupp.notMem_support_iff.mp hk]
        exact Nat.zero_le _
    refine Finset.mem_image.mpr ⟨fun k => ⟨d k, Nat.lt_succ_of_le (hk k)⟩, Finset.mem_univ _, ?_⟩
    ext k
    simp
  have e : (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) =
      fun m x => ∑ d ∈ A, (Q m).coeff d * ∏ k, a k m x ^ d k := by
    funext m x
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (hsub m) ?_
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [e]
  refine modelled_sum hSmallSubgroup hAverage hLimit8 hT A _ fun d _ => ?_
  exact modelled_const_mul hAverage hT (fun m => (Q m).coeff d)
    (modelled_prod h1b hLimit8 hT Finset.univ _ fun k _ => modelled_pow h1b hLimit8 hT (ha k) (d k))

theorem modelled_scaled_exp_linear (hT : ∀ m, 0 < T m) (A : ℕ → ℂ) (hA : ∀ m, A m ≠ 0)
    (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) : isModelledFunction T S (fun m x => A m * hIdem4 (L x.1)) := by
  let π : PointFamilyParameters ℓ := {
    r := 0
    p := 0
    lam := fun _ => 0
    c := fun _ => 0
    κ := fun j => Fin.elim0 j
    neZero3 := fun _ j => Fin.elim0 j
    tendsto2 := tendsto_const_nhds }
  refine ⟨π, fun w => hIdem4 (L w.2.2), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have h0 : ‖π.nu2 m x.2‖ = 0 := by
      rw [norm_eq_zero]
      funext j
      exact Fin.elim0 j
    show ‖π.nu2 m x.2‖ ≤ T m ^ (-C)
    rw [h0]
    exact Real.rpow_nonneg (hT m).le _
  · have han : AnalyticAt ℂ (fun w : π.W N => hIdem4 (L w.2.2)) 0 := by
      show AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) 0
      have hL : AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) => L w.2.2) 0 :=
        ((LinearMap.toContinuousLinearMap L).comp
          ((ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin N → ℂ)).comp
            (ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) ((Fin 0 → ℂ) × (Fin N → ℂ))))).analyticAt 0
      exact (analyticAt_const.mul hL).cexp'
    refine ⟨han, A, hA, Filter.Eventually.of_forall fun m x _ => ?_⟩
    exact Filter.Eventually.of_forall fun y => rfl

end Asymptotics2

def e4CuspFunction : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (ModularForm.E₄ : UpperHalfPlane → ℂ)

def discriminantCuspFunction : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : UpperHalfPlane → ℂ)

theorem e4_cusp_analytic_on_ball : AnalyticOnNhd ℂ e4CuspFunction (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem discriminant_cusp_analytic_on_ball : AnalyticOnNhd ℂ discriminantCuspFunction (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem qParam_one_eq_exp (w : ℂ) : Function.Periodic.qParam 1 w = hIdem4 w := by
  simp [Function.Periodic.qParam, hIdem4]

theorem e4_cusp_exp_eq (τ : UpperHalfPlane) : e4CuspFunction (hIdem4 τ) = ModularForm.E₄ τ := by
  rw [← qParam_one_eq_exp]
  exact SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ one_mem_strictPeriods_SL
    one_ne_zero

theorem discriminant_cusp_exp_eq (τ : UpperHalfPlane) : discriminantCuspFunction (hIdem4 τ) = ModularForm.discriminant τ := by
  rw [← qParam_one_eq_exp]
  exact SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
    one_ne_zero

theorem norm_exp_two_pi_i3 (w : ℂ) : ‖hIdem4 w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  rw [hIdem4, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_exp_two_pi_i_le_half (w : ℂ) (hw : 1 / 2 ≤ w.im) : ‖hIdem4 w‖ ≤ 1 / 2 := by
  rw [norm_exp_two_pi_i3]
  have hp := Real.pi_gt_three
  have h1 : -(2 * Real.pi * w.im) ≤ -1 := by nlinarith
  have h2 : Real.exp (-(2 * Real.pi * w.im)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
  have h3 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
  have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp (-1) := Real.exp_pos _
  nlinarith

theorem exp_two_pi_i_add5 (a b : ℂ) : hIdem4 (a + b) = hIdem4 a * hIdem4 b := by
  unfold hIdem4
  rw [mul_add, Complex.exp_add]

theorem exp_two_pi_i_ne_zero (w : ℂ) : hIdem4 w ≠ 0 := Complex.exp_ne_zero _

section Periods

variable {n s' ℓ : ℕ} (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
  (κ' : Fin n → Fin ℓ → ℚ)

theorem decomposition_coeff_eq_delta
    (hDecomp : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (j l : Fin n) :
    ∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l = if l = j then 1 else 0 := by
  have := congrFun (hDecomp j) l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this, Pi.single_apply]

theorem decomposition_recovers_coord
    (hDecomp : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (z : Fin n → ℂ) (j : Fin n) :
    ∑ i, (κ j i : ℂ) * ∑ l, (μ i l : ℂ) * z l + ∑ i, (κ' j i : ℂ) * ∑ l, (μ' i l : ℂ) * z l =
      z j := by
  have h1 : ∀ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) =
      if l = j then 1 else 0 := by
    intro l
    rw [decomposition_coeff_eq_delta μ μ' κ κ' hDecomp j l]
    split_ifs <;> simp
  have h2 : z j = ∑ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) * z l := by
    simp_rw [h1]
    simp
  rw [h2]
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem vector_eq_decomposition_sum
    (hDecomp : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (v : Fin n → ℚ) :
    v = ∑ k, (∑ j, v j * κ j k) • μ k + ∑ k, (∑ j, v j * κ' j k) • μ' k := by
  funext l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  have h : v l = ∑ j, v j * (∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l) := by
    simp_rw [decomposition_coeff_eq_delta μ μ' κ κ' hDecomp]
    simp
  rw [h]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem complement_dual_coeffs (Λ : Submodule ℚ (Fin n → ℚ))
    (hli : LinearIndependent ℚ μ) (hSpan26 : Submodule.span ℚ (Set.range μ) = Λ)
    (hDecomp : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (hcomp : ∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) (i : Fin ℓ) :
    (∀ k, ∑ j, μ' i j * κ j k = 0) ∧ (∀ k, ∑ j, μ' i j * κ' j k = if k = i then 1 else 0) := by
  classical
  have hWitness := vector_eq_decomposition_sum μ μ' κ κ' hDecomp (μ' i)
  set A : Fin s' → ℚ := fun k => ∑ j, μ' i j * κ j k with hA
  set B : Fin ℓ → ℚ := fun k => ∑ j, μ' i j * κ' j k with hB
  have hmem : (∑ k, (B k - if k = i then 1 else 0) • μ' k) ∈ Λ := by
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := hWitness
    have e : (∑ k, (B k - if k = i then 1 else 0) • μ' k) = -(∑ k, A k • μ k) := by
      have e2 : (∑ k, (if k = i then (1 : ℚ) else 0) • μ' k) = μ' i := by
        simp [ite_smul]
      simp only [sub_smul, Finset.sum_sub_distrib, e2]
      rw [hv']
      abel
    rw [e, ← hSpan26]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hB0 := hcomp _ hmem
  have hBIndicator : ∀ k, B k = if k = i then 1 else 0 := by
    intro k
    have := congrFun hB0 k
    simp only [Pi.zero_apply] at this
    linarith
  refine ⟨?_, hBIndicator⟩
  have hSumASmulZero : ∑ k, A k • μ k = 0 := by
    have e2 : (∑ k, B k • μ' k) = μ' i := by
      simp_rw [hBIndicator]
      simp [ite_smul]
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := hWitness
    rw [e2] at hv'
    have h3 : ∑ k, A k • μ k + μ' i = 0 + μ' i := by
      rw [zero_add]
      exact hv'.symm
    exact add_right_cancel h3
  exact fun k => (Fintype.linearIndependent_iff.mp hli) A hSumASmulZero k

end Periods

theorem support_degree_le_total_degree {K : Type} {F : MvPolynomial K ℂ} {d : K →₀ ℕ} (hd : d ∈ F.support)
    (k : K) : d k ≤ F.totalDegree := by
  have h1 := MvPolynomial.le_totalDegree hd
  by_cases hk : k ∈ d.support
  · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
      _ = d.sum (fun _ e => e) := rfl
      _ ≤ F.totalDegree := h1
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem rat_cast_sum_comm {n r : ℕ} (a : Fin n → ℚ) (b : Fin n → Fin r → ℚ) (v : Fin r → ℂ) :
    ∑ j, ((a j : ℚ) : ℂ) * ∑ k, ((b j k : ℚ) : ℂ) * v k =
      ∑ k, ((∑ j, a j * b j k : ℚ) : ℂ) * v k := by
  simp only [Finset.mul_sum, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem norm_rat_cast_eq_abs (q : ℚ) : ‖((q : ℚ) : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem norm_rat_comb_le {r : ℕ} (a : Fin r → ℚ) (v : Fin r → ℂ) :
    ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by
  calc ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ ∑ i, ‖((a i : ℚ) : ℂ) * v i‖ := norm_sum_le _ _
    _ = ∑ i, |((a i : ℚ) : ℝ)| * ‖v i‖ := by simp only [norm_mul, norm_rat_cast_eq_abs]
    _ ≤ ∑ i, |((a i : ℚ) : ℝ)| * ‖v‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by rw [Finset.sum_mul]

theorem row_abs_sum_le_total {n r : ℕ} (a : Fin n → Fin r → ℚ) (j : Fin n) :
    ∑ l, |((a j l : ℚ) : ℝ)| ≤ ∑ j', ∑ l', |((a j' l' : ℚ) : ℝ)| :=
  Finset.single_le_sum (f := fun j' => ∑ l', |((a j' l' : ℚ) : ℝ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

abbrev BlockCoordIndex (c c' s' ℓ : ℕ) : Type := MatrixCoeffIndex c c' ⊕ Fin s' ⊕ Fin ℓ

def blockCoordFun {n k c c' s' ℓ : ℕ} (T : ℕ → ℝ) (g : ℕ → X (n + k) 0 → MatrixCoeffIndex c c' → ℤ)
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ) :
    BlockCoordIndex c c' s' ℓ → ℕ → X (n + k) 0 → ℂ
  | Sum.inl e, m, x => ((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j
  | Sum.inr (Sum.inr l), m, x => (∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j) / ((T m : ℝ) : ℂ)

abbrev OutputIndex2 {n k : ℕ} (c c' : ℕ) (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ)) : Type :=
  MatrixCoeffIndex c c' ⊕ {F // F ∈ generators6} ⊕ Fin c ⊕ Fin c'

structure ZetaApproximationData (n k c c' : ℕ) where
  pr : Fin c → Fin n × Fin n
  generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ)
  T : ℕ → ℝ
  a : ℕ → Fin c' → Fin k → ℤ
  g : ℕ → X (n + k) 0 → MatrixCoeffIndex c c' → ℤ
  sq : Fin (n + k) → ℚ
  s' : ℕ
  ℓ : ℕ
  μ : Fin s' → Fin (n + k) → ℚ
  μ' : Fin ℓ → Fin (n + k) → ℚ
  κ : Fin (n + k) → Fin s' → ℚ
  κ' : Fin (n + k) → Fin ℓ → ℚ
  x0 : ℕ → X (n + k) 0
  Pm : MatrixCoeffIndex c c' → ℕ → MvPolynomial (MatrixCoeffIndex c c') ℂ

namespace ZetaApproximationData

variable {n k c c' : ℕ} (cd : ZetaApproximationData n k c c')

def bigN : ℕ := Fintype.card (BlockCoordIndex c c' cd.s' cd.ℓ)

def indexEquivFin : BlockCoordIndex c c' cd.s' cd.ℓ ≃ Fin cd.bigN := Fintype.equivFin _

def zetaCoordinate : BlockCoordIndex c c' cd.s' cd.ℓ → ℕ → X (n + k) 0 → ℂ := blockCoordFun cd.T cd.g cd.μ cd.μ'

def hScaledBound (y : X cd.bigN cd.ℓ) (p : BlockCoordIndex c c' cd.s' cd.ℓ) : ℂ := y.1 (cd.indexEquivFin p)

def centeredBlockValue (m : ℕ) (x : X (n + k) 0) (p : BlockCoordIndex c c' cd.s' cd.ℓ) : ℂ :=
  cd.zetaCoordinate p m x - cd.zetaCoordinate p m (cd.x0 m)

def linearCombination2 (x : X (n + k) 0) : Fin cd.ℓ → ℂ := fun l => ∑ j, ((cd.μ' l j : ℚ) : ℂ) * x.1 j

def copyIndex (m : ℕ) (x : X (n + k) 0) : X cd.bigN cd.ℓ :=
  (fun q => cd.centeredBlockValue m x (cd.indexEquivFin.symm q), cd.linearCombination2 x)

def hStepAux5 (m : ℕ) (e : MatrixCoeffIndex c c') : ℤ := cd.g m (cd.x0 m) e

def rescaledLatticeCoord (m : ℕ) (y : X cd.bigN cd.ℓ) (e : MatrixCoeffIndex c c') : ℂ :=
  ((cd.hStepAux5 m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * cd.hScaledBound y (Sum.inl e)

def basePoint4 (m : ℕ) : Fin (n + k) → ℂ := (cd.x0 m).1

def parameterCoord (m : ℕ) (i : Fin cd.s') : ℂ := ∑ j, ((cd.μ i j : ℚ) : ℂ) * cd.basePoint4 m j

def combinedPoint (m : ℕ) : Fin cd.ℓ → ℂ := cd.linearCombination2 (cd.x0 m)

def baseZeta (m : ℕ) (j : Fin (n + k)) : ℂ := ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.parameterCoord m i

def latticeLinearPart (j : Fin (n + k)) : (Fin cd.bigN → ℂ) →ₗ[ℂ] ℂ where
  toFun t := ∑ i, ((cd.κ j i : ℚ) : ℂ) * t (cd.indexEquivFin (Sum.inr (Sum.inl i)))
  map_add' t t' := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a t := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def coordinateFunctional (j : Fin (n + k)) : X cd.bigN cd.ℓ →ₗ[ℂ] ℂ where
  toFun y := cd.latticeLinearPart j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i
  map_add' y y' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

def zeta (m : ℕ) (y : X cd.bigN cd.ℓ) : Fin (n + k) → ℂ := fun j => cd.baseZeta m j + cd.coordinateFunctional j y

def linearPart3 : X cd.bigN cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ) := LinearMap.pi fun j => cd.coordinateFunctional j

def correctedZeta (m : ℕ) (t : Fin cd.bigN → ℂ) (j : Fin (n + k)) : ℂ :=
  cd.baseZeta m j + cd.latticeLinearPart j t + ∑ i, ((cd.κ' j i : ℚ) : ℂ) *
    (cd.combinedPoint m i + ((cd.T m : ℝ) : ℂ) * t (cd.indexEquivFin (Sum.inr (Sum.inr i))))

def hLin2 (m : ℕ) : X cd.bigN cd.ℓ →ₗ[ℂ] (Fin cd.ℓ → ℂ) where
  toFun y := fun l => y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.indexEquivFin (Sum.inr (Sum.inr l)))
  map_add' y y' := by
    funext l
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' a y := by
    funext l
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def expFirst (m : ℕ) (y : X cd.bigN cd.ℓ) (i : Fin n) : ℂ := hIdem4 (cd.zeta m y (Fin.castAdd k i))

def expSecond (m : ℕ) (y : X cd.bigN cd.ℓ) (j : Fin k) : ℂ :=
  hIdem4 (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j))

def branchSelector (D : ℕ) (m : ℕ) (y : X cd.bigN cd.ℓ) : FinSumIndex n k → ℕ → ℂ
  | Sum.inl i, e => (e4CuspFunction (cd.expFirst m y i) ^ 3) ^ e * discriminantCuspFunction (cd.expFirst m y i) ^ (D - e)
  | Sum.inr j, e => cd.expSecond m y j ^ (if cd.sq (Fin.natAdd n j) = 1 then e else D - e)

def convolveMatrix (D : ℕ) (m : ℕ) (y : X cd.bigN cd.ℓ) : FinSumIndex n k → ℂ
  | Sum.inl i => discriminantCuspFunction (cd.expFirst m y i) ^ D
  | Sum.inr j => if cd.sq (Fin.natAdd n j) = 1 then 1 else cd.expSecond m y j ^ D

def modularPolyValue (F : MvPolynomial (FinSumIndex n k) ℂ) (m : ℕ) (y : X cd.bigN cd.ℓ) : ℂ :=
  ∑ d ∈ F.support, F.coeff d * ∏ v, cd.branchSelector F.totalDegree m y v (d v)

def hScaledFixed : OutputIndex2 c c' cd.generators6 → ℕ → X cd.bigN cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.rescaledLatticeCoord m y) (cd.Pm e m)
  | Sum.inr (Sum.inl F), m, y => cd.modularPolyValue F.1 m y
  | Sum.inr (Sum.inr (Sum.inl e)), m, y =>
      cd.rescaledLatticeCoord m y (Sum.inl (e, 0, 0)) * cd.correctedZeta m y.1 (Fin.castAdd k (cd.pr e).1) +
        cd.rescaledLatticeCoord m y (Sum.inl (e, 0, 1)) - cd.correctedZeta m y.1 (Fin.castAdd k (cd.pr e).2) *
          (cd.rescaledLatticeCoord m y (Sum.inl (e, 1, 0)) * cd.correctedZeta m y.1 (Fin.castAdd k (cd.pr e).1) +
            cd.rescaledLatticeCoord m y (Sum.inl (e, 1, 1)))
  | Sum.inr (Sum.inr (Sum.inr l)), m, y =>
      ∑ j, ((cd.a m l j : ℤ) : ℂ) * cd.correctedZeta m y.1 (Fin.natAdd n j) - cd.rescaledLatticeCoord m y (Sum.inr l)

def Frame2 : ReductionData2 (modularModel cd.pr cd.generators6 cd.T cd.a) where
  bigN := cd.bigN
  ℓ := cd.ℓ
  numRelations := cd.ℓ
  add7 := Fintype.card (OutputIndex2 c c' cd.generators6)
  emb := cd.copyIndex
  basePoint11 := cd.rescaledLatticeCoord
  zeta := cd.zeta
  f := fun q => cd.hScaledFixed ((Fintype.equivFin (OutputIndex2 c c' cd.generators6)).symm q)
  h := cd.hLin2
  eg := fun e => cd.indexEquivFin (Sum.inl e)
  hStepAux5 := cd.hStepAux5
  SymplecticGrowth := cd.μ'

theorem chart_coord_embed (m : ℕ) (x : X (n + k) 0) (p : BlockCoordIndex c c' cd.s' cd.ℓ) :
    cd.hScaledBound (cd.copyIndex m x) p = cd.centeredBlockValue m x p := by
  simp [hScaledBound, copyIndex]

theorem scale_cast_ne_zero (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
  have := hT m
  exact_mod_cast (show cd.T m ≠ 0 by linarith)

theorem rescaled_coord_of_copy (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.rescaledLatticeCoord m (cd.copyIndex m x) = hBoxCompat (cd.g m x) := by
  funext e
  have hExpand16 := cd.scale_cast_ne_zero hT m
  simp only [rescaledLatticeCoord, chart_coord_embed, centeredBlockValue, zetaCoordinate, blockCoordFun, hStepAux5, hBoxCompat]
  field_simp
  ring

theorem lattice_coord_of_embed (m : ℕ) (x : X (n + k) 0) (i : Fin cd.s') :
    cd.parameterCoord m i + cd.hScaledBound (cd.copyIndex m x) (Sum.inr (Sum.inl i)) = ∑ l, ((cd.μ i l : ℚ) : ℂ) * x.1 l := by
  rw [chart_coord_embed]
  simp only [centeredBlockValue, zetaCoordinate, blockCoordFun, parameterCoord, basePoint4]
  ring

theorem complement_coord_of_embed (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) (l : Fin cd.ℓ) :
    cd.combinedPoint m l + ((cd.T m : ℝ) : ℂ) * cd.hScaledBound (cd.copyIndex m x) (Sum.inr (Sum.inr l)) = cd.linearCombination2 x l := by
  have hExpand16 := cd.scale_cast_ne_zero hT m
  rw [chart_coord_embed]
  simp only [centeredBlockValue, zetaCoordinate, blockCoordFun, combinedPoint, linearCombination2]
  field_simp
  ring

theorem zeta_linear_part_eq (j : Fin (n + k)) (y : X cd.bigN cd.ℓ) :
    cd.coordinateFunctional j y = ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.hScaledBound y (Sum.inr (Sum.inl i)) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl

theorem zeta_eq_base_add_linear (m : ℕ) (y : X cd.bigN cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = cd.baseZeta m j + cd.latticeLinearPart j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  simp only [zeta, coordinateFunctional, LinearMap.coe_mk, AddHom.coe_mk, add_assoc]

theorem zeta_eq_lattice_expansion (m : ℕ) (y : X cd.bigN cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = ∑ i, ((cd.κ j i : ℚ) : ℂ) * (cd.parameterCoord m i + cd.hScaledBound y (Sum.inr (Sum.inl i))) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zeta, zeta_linear_part_eq, baseZeta]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem zeta_eq_base_add_map (m : ℕ) (y : X cd.bigN cd.ℓ) : cd.zeta m y = cd.baseZeta m + cd.linearPart3 y := by
  funext j
  simp [zeta, linearPart3]

theorem zeta_of_copy
    (hDecomp : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (x : X (n + k) 0) : cd.zeta m (cd.copyIndex m x) = x.1 := by
  funext j
  rw [zeta_eq_lattice_expansion]
  simp_rw [cd.lattice_coord_of_embed m x]
  exact decomposition_recovers_coord cd.μ cd.μ' cd.κ cd.κ' hDecomp x.1 j

theorem block_defect_of_copy (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.hLin2 m (cd.copyIndex m x) = cd.combinedPoint m := by
  funext l
  have h1 := cd.complement_coord_of_embed hT m x l
  simp only [hScaledBound] at h1
  show cd.linearCombination2 x l - ((cd.T m : ℝ) : ℂ) * (cd.copyIndex m x).1 (cd.indexEquivFin (Sum.inr (Sum.inr l))) = cd.combinedPoint m l
  linear_combination -h1

theorem zeta_eq_corrected_of_defect (m : ℕ) (y : X cd.bigN cd.ℓ) (hh : cd.hLin2 m y = cd.combinedPoint m) :
    cd.correctedZeta m y.1 = cd.zeta m y := by
  funext j
  have e : ∀ i, y.2 i = cd.combinedPoint m i + ((cd.T m : ℝ) : ℂ) * y.1 (cd.indexEquivFin (Sum.inr (Sum.inr i))) := by
    intro i
    have h1 := congrFun hh i
    change y.2 i - ((cd.T m : ℝ) : ℂ) * y.1 (cd.indexEquivFin (Sum.inr (Sum.inr i))) = cd.combinedPoint m i at h1
    linear_combination h1
  rw [zeta_eq_base_add_linear]
  simp only [correctedZeta, e]

theorem split_coords_inl (x : Fin (n + k) → ℂ) (i : Fin n) : splitCoords x (Sum.inl i) = x (Fin.castAdd k i) := by
  simp [splitCoords]

theorem split_coords_inr (x : Fin (n + k) → ℂ) (j : Fin k) : splitCoords x (Sum.inr j) = x (Fin.natAdd n j) := by
  simp [splitCoords]

theorem modular_poly_value_eq_eval_mul (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (F : MvPolynomial (FinSumIndex n k) ℂ)
    (m : ℕ) (y : X cd.bigN cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im) :
    cd.modularPolyValue F m y = MvPolynomial.eval (modular_uniform_below_budget (splitCoords (cd.zeta m y))) F *
      ∏ v, cd.convolveMatrix F.totalDegree m y v := by
  rw [modularPolyValue, MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have hle := support_degree_le_total_degree hd v
  rcases v with i | j
  · simp only [branchSelector, convolveMatrix, modular_uniform_below_budget, Sum.elim_inl, split_coords_inl, expFirst]
    have e1 : e4CuspFunction (hIdem4 (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      e4_cusp_exp_eq ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have e2 : discriminantCuspFunction (hIdem4 (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      discriminant_cusp_exp_eq ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have hNonzero := ModularForm.discriminant_ne_zero ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    rw [e1, e2, ModularFiniteness.jComplex, dif_pos (h i), ModularUnlikelyIntersections.jScaled]
    generalize ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = e at *
    generalize ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = dl at *
    have hp : dl ^ F.totalDegree = dl ^ d (Sum.inl i) * dl ^ (F.totalDegree - d (Sum.inl i)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hp, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hNonzero)]
  · simp only [branchSelector, convolveMatrix, modular_uniform_below_budget, Sum.elim_inr, split_coords_inr, expSecond]
    rcases hsq (Fin.natAdd n j) with h1 | h1
    · rw [if_pos h1, if_pos h1, h1]
      simp
    · have hn : cd.sq (Fin.natAdd n j) ≠ 1 := by rw [h1]; norm_num
      rw [if_neg hn, if_neg hn, h1]
      have hinv : hIdem4 (cd.zeta m y (Fin.natAdd n j)) *
          hIdem4 (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = 1 := by
        rw [← exp_two_pi_i_add5]
        push_cast
        rw [show cd.zeta m y (Fin.natAdd n j) + -1 * cd.zeta m y (Fin.natAdd n j) = 0 by ring]
        simp [hIdem4]
      generalize hIdem4 (cd.zeta m y (Fin.natAdd n j)) = A at *
      generalize hIdem4 (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = B at *
      have hp : B ^ F.totalDegree = B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hp, show A ^ d (Sum.inr j) * (B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j)) =
        (A * B) ^ d (Sum.inr j) * B ^ (F.totalDegree - d (Sum.inr j)) by ring, hinv, one_pow,
        one_mul]

theorem denominator_factor_ne_zero (m : ℕ) (y : X cd.bigN cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im)
    (D : ℕ) (v : FinSumIndex n k) : cd.convolveMatrix D m y v ≠ 0 := by
  rcases v with i | j
  · simp only [convolveMatrix, expFirst]
    rw [discriminant_cusp_exp_eq ⟨cd.zeta m y (Fin.castAdd k i), h i⟩]
    exact pow_ne_zero _ (ModularForm.discriminant_ne_zero _)
  · simp only [convolveMatrix]
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ (exp_two_pi_i_ne_zero _)

end ZetaApproximationData

namespace ZetaApproximationData

variable {n k c c' : ℕ} (cd : ZetaApproximationData n k c c')

def isAdmissiblePoint (m : ℕ) (x : X (n + k) 0) : Prop :=
  boundedModularSolution cd.pr cd.generators6 (cd.T m) (cd.a m) (cd.g m x) (splitCoords x.1) ∧
    ∀ e, MvPolynomial.eval (hBoxCompat (cd.g m x)) (cd.Pm e m) = 0

def CoordinateFamily (S' : SetSequence (n + k) 0) (m : ℕ) : Prop :=
  cd.x0 m ∈ S' m ∧ ∀ x ∈ S' m, cd.isAdmissiblePoint m x

theorem mem_image_iff4 {S' : SetSequence (n + k) 0} {m : ℕ} {y : X cd.bigN cd.ℓ} :
    y ∈ cd.Frame2.xLeft S' m ↔ ∃ x ∈ S' m, cd.copyIndex m x = y := by
  simp only [ReductionData2.xLeft, Frame2]
  exact Finset.mem_image

theorem on_coord_image_of_on {S' : SetSequence (n + k) 0} {P : ℕ → X cd.bigN cd.ℓ → Prop}
    (h : On2 S' (fun m x => P m (cd.copyIndex m x))) : On2 (cd.Frame2.xLeft S') P :=
  h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := cd.mem_image_iff4.1 hy
    exact hm x hx

theorem corrected_zeta_of_copy (hT : ∀ m, 1 ≤ cd.T m)
    (hDecomp : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i) (m : ℕ) (x : X (n + k) 0) :
    cd.correctedZeta m (cd.copyIndex m x).1 = x.1 := by
  rw [cd.zeta_eq_corrected_of_defect m _ (cd.block_defect_of_copy hT m x), cd.zeta_of_copy hDecomp]

theorem output_vanishes_on_embed (hT : ∀ m, 1 ≤ cd.T m)
    (hDecomp : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : SetSequence (n + k) 0)
    (hEventualSet : ∀ᶠ m in PointCountHypotheses, cd.CoordinateFamily S' m) (G : OutputIndex2 c c' cd.generators6) :
    On2 S' (fun m x => cd.hScaledFixed G m (cd.copyIndex m x) = 0) := by
  filter_upwards [hEventualSet] with m hm x hx
  obtain ⟨hDataZ, hP⟩ := hm.2 x hx
  obtain ⟨⟨hRe, hIm, hBound48, hLin2⟩, -, -, -, -⟩ := hDataZ
  rcases G with e | F | e | l
  · simp only [hScaledFixed]
    rw [cd.rescaled_coord_of_copy hT]
    exact hP e
  · simp only [hScaledFixed]
    have hImPos8 : ∀ i, 0 < (cd.zeta m (cd.copyIndex m x) (Fin.castAdd k i)).im := by
      intro i
      rw [cd.zeta_of_copy hDecomp]
      have := hIm i
      rwa [split_coords_inl] at this
    rw [cd.modular_poly_value_eq_eval_mul hsq F.1 m _ hImPos8, cd.zeta_of_copy hDecomp, hRe F.1 F.2, zero_mul]
  · simp only [hScaledFixed]
    rw [cd.corrected_zeta_of_copy hT hDecomp, cd.rescaled_coord_of_copy hT]
    have hM := (hBound48 e).2.1
    simp only [comm2, split_coords_inl] at hM
    linear_combination hM
  · simp only [hScaledFixed]
    rw [cd.corrected_zeta_of_copy hT hDecomp, cd.rescaled_coord_of_copy hT]
    have hL := hLin2 l
    simp only [split_coords_inr] at hL
    linear_combination hL

theorem signed_zeta_expansion (m : ℕ) (y : X cd.bigN cd.ℓ) (j : Fin (n + k)) :
    ((cd.sq j : ℚ) : ℂ) * cd.zeta m y j = ((cd.sq j : ℚ) : ℂ) * cd.baseZeta m j +
      (((cd.sq j : ℚ) : ℂ) • cd.latticeLinearPart j) y.1 + ∑ i, ((cd.sq j * cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zeta_eq_base_add_linear, LinearMap.smul_apply, smul_eq_mul]
  simp only [Rat.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem output_function_modelled (hSmallSubgroup : ClosedUnderAdd) (h1b : ClosedUnderMul) (hAverage : scalarMulClosed) (hLimit8 : constCoordClosed) (hTGrowth : ModularFiniteness.GL.baseMultiplicity cd.T)
    (hq : ModularFiniteness.GL.qExpansionModelled) (S'' : SetSequence cd.bigN cd.ℓ) (hbase : Base cd.T S'')
    (hKappaLeft : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in PointCountHypotheses, ‖hIdem4 (cd.baseZeta m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      On2 S'' (fun m y => BoxInputIndex cd.T m < (cd.baseZeta m (Fin.castAdd k i) + cd.latticeLinearPart (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im))
    (hKappaRight : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      On2 S'' (fun m y => BoxInputIndex cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im))
    (δ : ℕ) (hDegBound22 : ∀ e m, (cd.Pm e m).totalDegree ≤ δ) (G : OutputIndex2 c c' cd.generators6) :
    isModelledFunction cd.T S'' (cd.hScaledFixed G) := by
  have hT := hTGrowth.1
  have hTPos18 : ∀ m, 0 < cd.T m := fun m => lt_of_lt_of_le one_pos (hTGrowth.2 m)
  have hParamFamily : ∀ p, isModelledFunction cd.T S'' (fun _ y => cd.hScaledBound y p) := fun p => modelled_coord hLimit8 hT (cd.indexEquivFin p)
  have aG : ∀ e, isModelledFunction cd.T S'' (fun m y => cd.rescaledLatticeCoord m y e) := fun e =>
    modelled_add hSmallSubgroup hT (modelled_const hAverage hLimit8 hT _) (modelled_const_mul hAverage hT _ (hParamFamily _))
  have hFstFamily : ∀ j, isModelledFunction cd.T S'' (fun _ y => cd.latticeLinearPart j y.1) := fun j =>
    modelled_of_eq (modelled_sum hSmallSubgroup hAverage hLimit8 hT Finset.univ
      (fun i _ y => ((cd.κ j i : ℚ) : ℂ) * cd.hScaledBound y (Sum.inr (Sum.inl i)))
      fun i _ => modelled_const_mul hAverage hT (fun _ => ((cd.κ j i : ℚ) : ℂ)) (hParamFamily _)) (by funext m y; rfl)
  have hIndexedFstFamily : ∀ j, isModelledFunction cd.T S'' (fun m y => cd.correctedZeta m y.1 j) := by
    intro j
    refine modelled_of_eq (modelled_add hSmallSubgroup hT (modelled_add hSmallSubgroup hT (modelled_const hAverage hLimit8 hT
      (fun m => cd.baseZeta m j)) (hFstFamily j)) (modelled_sum hSmallSubgroup hAverage hLimit8 hT Finset.univ
        (fun i m y => ((cd.κ' j i : ℚ) : ℂ) * (cd.combinedPoint m i + ((cd.T m : ℝ) : ℂ) *
          cd.hScaledBound y (Sum.inr (Sum.inr i))))
        fun i _ => modelled_const_mul hAverage hT (fun _ => ((cd.κ' j i : ℚ) : ℂ))
          (modelled_add hSmallSubgroup hT (modelled_const hAverage hLimit8 hT (fun m => cd.combinedPoint m i))
            (modelled_const_mul hAverage hT (fun m => ((cd.T m : ℝ) : ℂ)) (hParamFamily _))))) ?_
    funext m y
    rfl
  have hAnalyticInput : ∀ (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (Metric.ball 0 1) → ∀ i,
      isModelledFunction cd.T S'' (fun m y => φ (cd.expFirst m y i)) := by
    intro φ hφ i
    refine modelled_of_eq (hq cd.bigN cd.ℓ cd.T hTGrowth S'' hbase (fun m => cd.baseZeta m (Fin.castAdd k i))
      (cd.latticeLinearPart (Fin.castAdd k i)) (cd.κ' (Fin.castAdd k i)) φ hφ (hKappaLeft i)) ?_
    funext m y
    rw [expFirst, zeta_eq_base_add_linear]
  have hIndexedFamily : ∀ j, isModelledFunction cd.T S'' (fun m y => cd.expSecond m y j) := by
    intro j
    rcases hKappaRight j with h0 | h1
    · refine modelled_of_eq (modelled_scaled_exp_linear hTPos18 (fun m => hIdem4 (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) *
        cd.baseZeta m (Fin.natAdd n j))) (fun m => exp_two_pi_i_ne_zero _)
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.latticeLinearPart (Fin.natAdd n j))) ?_
      funext m y
      rw [expSecond, cd.signed_zeta_expansion, ← exp_two_pi_i_add5]
      congr 1
      simp [h0]
    · have hThresholdLt : On2 S'' (fun m y => BoxInputIndex cd.T m <
          ((fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.baseZeta m (Fin.natAdd n j)) m +
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.latticeLinearPart (Fin.natAdd n j)) y.1 +
            ∑ i, (((fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) i : ℚ) : ℂ) *
              y.2 i).im) := by
        refine h1.mono fun m hm y hy => ?_
        have h2 : BoxInputIndex cd.T m <
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im := hm y hy
        rw [cd.signed_zeta_expansion] at h2
        exact h2
      refine modelled_of_eq (hq cd.bigN cd.ℓ cd.T hTGrowth S'' hbase
        (fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.baseZeta m (Fin.natAdd n j))
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.latticeLinearPart (Fin.natAdd n j))
        (fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) id analyticOnNhd_id
        (Or.inr hThresholdLt)) ?_
      funext m y
      rw [expSecond, cd.signed_zeta_expansion]
      rfl
  rcases G with e | F | e | l
  · exact modelled_of_eq (modelled_mvpoly_eval hSmallSubgroup h1b hAverage hLimit8 hT (fun e' m y => cd.rescaledLatticeCoord m y e') aG
      (fun m => cd.Pm e m) δ (fun m => hDegBound22 e m)) (by funext m y; rfl)
  · refine modelled_sum hSmallSubgroup hAverage hLimit8 hT _ _ fun d _ => modelled_const_mul hAverage hT _ ?_
    refine modelled_prod h1b hLimit8 hT _ _ fun v _ => ?_
    rcases v with i | j
    · exact modelled_of_eq (modelled_mul h1b hT (modelled_pow h1b hLimit8 hT
        (modelled_pow h1b hLimit8 hT (hAnalyticInput e4CuspFunction e4_cusp_analytic_on_ball i) 3) _) (modelled_pow h1b hLimit8 hT (hAnalyticInput discriminantCuspFunction discriminant_cusp_analytic_on_ball i) _))
        (by funext m y; rfl)
    · exact modelled_of_eq (modelled_pow h1b hLimit8 hT (hIndexedFamily j) _) (by funext m y; rfl)
  · exact modelled_of_eq (modelled_sub hSmallSubgroup hAverage hT (modelled_add hSmallSubgroup hT
      (modelled_mul h1b hT (aG _) (hIndexedFstFamily _)) (aG _))
      (modelled_mul h1b hT (hIndexedFstFamily _) (modelled_add hSmallSubgroup hT (modelled_mul h1b hT (aG _) (hIndexedFstFamily _)) (aG _))))
      (by funext m y; rfl)
  · exact modelled_of_eq (modelled_sub hSmallSubgroup hAverage hT (modelled_sum hSmallSubgroup hAverage hLimit8 hT Finset.univ _
      fun j _ => modelled_const_mul hAverage hT (fun m => ((cd.a m l j : ℤ) : ℂ)) (hIndexedFstFamily _)) (aG _))
      (by funext m y; rfl)

end ZetaApproximationData

namespace ZetaApproximationData

variable {n k c c' : ℕ} (cd : ZetaApproximationData n k c c')

def Label2 : ℝ := ∑ j, ∑ i, |((cd.κ j i : ℚ) : ℝ)|

def complementCoeffMass : ℝ := ∑ j, ∑ i, |((cd.κ' j i : ℚ) : ℝ)|

theorem lattice_coeff_mass_nonneg : 0 ≤ cd.Label2 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem complement_coeff_mass_nonneg : 0 ≤ cd.complementCoeffMass :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem norm_lattice_linear_le (j : Fin (n + k)) (t : Fin cd.bigN → ℂ) : ‖cd.latticeLinearPart j t‖ ≤ cd.Label2 * ‖t‖ := by
  have h1 : ‖cd.latticeLinearPart j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) *
      ‖fun i => t (cd.indexEquivFin (Sum.inr (Sum.inl i)))‖ := norm_rat_comb_le (cd.κ j) _
  have h2 : ‖fun i => t (cd.indexEquivFin (Sum.inr (Sum.inl i)))‖ ≤ ‖t‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun i => norm_le_pi_norm t _
  calc ‖cd.latticeLinearPart j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) * ‖t‖ :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    _ ≤ cd.Label2 * ‖t‖ := mul_le_mul_of_nonneg_right (row_abs_sum_le_total cd.κ j) (norm_nonneg _)

theorem norm_zeta_linear_le (j : Fin (n + k)) (y : X cd.bigN cd.ℓ) : ‖cd.coordinateFunctional j y‖ ≤ (cd.Label2 + cd.complementCoeffMass) * ‖y‖ := by
  have e : cd.coordinateFunctional j y = cd.latticeLinearPart j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl
  have h1 := cd.norm_lattice_linear_le j y.1
  have h2 : ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ ≤ cd.complementCoeffMass * ‖y.2‖ :=
    (norm_rat_comb_le (cd.κ' j) y.2).trans
      (mul_le_mul_of_nonneg_right (row_abs_sum_le_total cd.κ' j) (norm_nonneg _))
  have h3 := norm_fst_le y
  have h4 := norm_snd_le y
  rw [e]
  calc ‖cd.latticeLinearPart j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖
      ≤ ‖cd.latticeLinearPart j y.1‖ + ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ := norm_add_le _ _
    _ ≤ cd.Label2 * ‖y.1‖ + cd.complementCoeffMass * ‖y.2‖ := add_le_add h1 h2
    _ ≤ cd.Label2 * ‖y‖ + cd.complementCoeffMass * ‖y‖ := add_le_add (mul_le_mul_of_nonneg_left h3 cd.lattice_coeff_mass_nonneg)
        (mul_le_mul_of_nonneg_left h4 cd.complement_coeff_mass_nonneg)
    _ = (cd.Label2 + cd.complementCoeffMass) * ‖y‖ := by ring

theorem norm_zeta_map_le (y : X cd.bigN cd.ℓ) : ‖cd.linearPart3 y‖ ≤ (cd.Label2 + cd.complementCoeffMass) * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg cd.lattice_coeff_mass_nonneg cd.complement_coeff_mass_nonneg)
    (norm_nonneg _))).2 fun j => cd.norm_zeta_linear_le j y

theorem zeta_affine_power_bound (hTendsto18 : Tendsto cd.T PointCountHypotheses atTop) :
    ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ (zeta7 : Fin (n + k) → ℂ) (projMap3 : X cd.bigN cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ)),
      (∀ x, cd.zeta m x = zeta7 + projMap3 x) ∧ ∀ x, ‖projMap3 x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [hTendsto18.eventually_ge_atTop (cd.Label2 + cd.complementCoeffMass)] with m hm
  refine ⟨cd.baseZeta m, cd.linearPart3, fun x => cd.zeta_eq_base_add_map m x, fun x => ?_⟩
  rw [Real.rpow_one]
  exact (cd.norm_zeta_map_le x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem chart_embed_inj_on
    (hDecomp : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (A : Set (X (n + k) 0)) : Set.InjOn (cd.copyIndex m) A := by
  intro x _ x' _ h
  have h1 : x.1 = x'.1 := by rw [← cd.zeta_of_copy hDecomp m x, ← cd.zeta_of_copy hDecomp m x', h]
  exact Prod.ext h1 (Subsingleton.elim _ _)

theorem complement_coords_from_zeta (Λ : Submodule ℚ (Fin (n + k) → ℚ)) (hli : LinearIndependent ℚ cd.μ)
    (hSpan26 : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (hDecomp : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0) (m : ℕ)
    (y : X cd.bigN cd.ℓ) : y.2 = fun i => ∑ j, ((cd.μ' i j : ℚ) : ℂ) * cd.zeta m y j := by
  funext i
  simp_rw [zeta_eq_lattice_expansion]
  rw [show (∑ j, ((cd.μ' i j : ℚ) : ℂ) * (∑ k, ((cd.κ j k : ℚ) : ℂ) *
      (cd.parameterCoord m k + cd.hScaledBound y (Sum.inr (Sum.inl k))) + ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k)) =
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ j k : ℚ) : ℂ) *
        (cd.parameterCoord m k + cd.hScaledBound y (Sum.inr (Sum.inl k))) +
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k from by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _]
  rw [rat_cast_sum_comm (fun j => cd.μ' i j) cd.κ (fun k => cd.parameterCoord m k + cd.hScaledBound y (Sum.inr (Sum.inl k))),
    rat_cast_sum_comm (fun j => cd.μ' i j) cd.κ' y.2]
  obtain ⟨hA, hB⟩ := complement_dual_coeffs cd.μ cd.μ' cd.κ cd.κ' Λ hli hSpan26 hDecomp hcomp i
  simp only [hA, hB]
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem continuous_zeta_coord (m : ℕ) (j : Fin (n + k)) :
    Continuous fun y : X cd.bigN cd.ℓ => cd.zeta m y j := by
  have : (fun y : X cd.bigN cd.ℓ => cd.zeta m y j) = fun y => cd.baseZeta m j + cd.coordinateFunctional j y := rfl
  rw [this]
  exact continuous_const.add (cd.coordinateFunctional j).continuous_of_finiteDimensional

theorem continuous_rescaled_coord (m : ℕ) (e : MatrixCoeffIndex c c') :
    Continuous fun y : X cd.bigN cd.ℓ => cd.rescaledLatticeCoord m y e := by
  have : (fun y : X cd.bigN cd.ℓ => cd.rescaledLatticeCoord m y e) =
      fun y => ((cd.hStepAux5 m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.indexEquivFin (Sum.inl e)) := rfl
  rw [this]
  fun_prop

theorem defect_constant_on_image (hT : ∀ m, 1 ≤ cd.T m) (S' : SetSequence (n + k) 0) :
    ∀ᶠ m in PointCountHypotheses, ∀ x ∈ cd.Frame2.xLeft S' m, ∀ x' ∈ cd.Frame2.xLeft S' m, cd.Frame2.h m x = cd.Frame2.h m x' := by
  refine Filter.Eventually.of_forall fun m y hy y' hy' => ?_
  obtain ⟨x, -, rfl⟩ := cd.mem_image_iff4.1 hy
  obtain ⟨x', -, rfl⟩ := cd.mem_image_iff4.1 hy'
  show cd.hLin2 m (cd.copyIndex m x) = cd.hLin2 m (cd.copyIndex m x')
  rw [cd.block_defect_of_copy hT, cd.block_defect_of_copy hT]

theorem complement_coords_lipschitz (hT : ∀ m, 1 ≤ cd.T m) : ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∀ x x' : X cd.bigN cd.ℓ,
    ‖x.2 - x'.2‖ ≤ cd.T m ^ C * (‖x.1 - x'.1‖ + ‖cd.hLin2 m x - cd.hLin2 m x'‖) := by
  refine ⟨1, Filter.Eventually.of_forall fun m y y' => ?_⟩
  have hOneLeT19 := hT m
  rw [Real.rpow_one]
  set w := y - y' with hw
  have hw1 : y.1 - y'.1 = w.1 := rfl
  have hSndSub : y.2 - y'.2 = w.2 := rfl
  have hLinSub : cd.hLin2 m y - cd.hLin2 m y' = cd.hLin2 m w := by rw [hw, map_sub]
  rw [hw1, hSndSub, hLinSub]
  have hNormTCast : ‖((cd.T m : ℝ) : ℂ)‖ = cd.T m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hk : ∀ l, ‖w.2 l‖ ≤ ‖cd.hLin2 m w‖ + cd.T m * ‖w.1‖ := by
    intro l
    have e1 : cd.hLin2 m w l = w.2 l - ((cd.T m : ℝ) : ℂ) * w.1 (cd.indexEquivFin (Sum.inr (Sum.inr l))) := rfl
    have e : w.2 l = cd.hLin2 m w l + ((cd.T m : ℝ) : ℂ) * w.1 (cd.indexEquivFin (Sum.inr (Sum.inr l))) := by
      rw [e1]
      ring
    rw [e]
    calc _ ≤ ‖cd.hLin2 m w l‖ + ‖((cd.T m : ℝ) : ℂ) * w.1 (cd.indexEquivFin (Sum.inr (Sum.inr l)))‖ :=
          norm_add_le _ _
      _ ≤ ‖cd.hLin2 m w‖ + cd.T m * ‖w.1‖ := by
        rw [norm_mul, hNormTCast]
        exact add_le_add (norm_le_pi_norm _ l)
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by linarith))
  have hWitness : ‖w.2‖ ≤ ‖cd.hLin2 m w‖ + cd.T m * ‖w.1‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (by linarith) (norm_nonneg _)))).2 hk
  have ha := norm_nonneg (cd.hLin2 m w)
  have hb := norm_nonneg w.1
  nlinarith [mul_le_mul_of_nonneg_right hOneLeT19 ha]

theorem output_zero_of_frame_zero {m : ℕ} {y : X cd.bigN cd.ℓ} (hf : ∀ i, cd.Frame2.f i m y = 0) (G : OutputIndex2 c c' cd.generators6) :
    cd.hScaledFixed G m y = 0 := by
  have := hf (Fintype.equivFin (OutputIndex2 c c' cd.generators6) G)
  simpa [Frame2] using this

end ZetaApproximationData

namespace ZetaApproximationData

variable {n k c c' : ℕ} (cd : ZetaApproximationData n k c c')

theorem local_uniform_power_comparison (hT : ∀ m, 1 ≤ cd.T m)
    (hDecomp : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : SetSequence (n + k) 0)
    (hEventualSet : ∀ᶠ m in PointCountHypotheses, cd.CoordinateFamily S' m) :
    ∀ᶠ m in PointCountHypotheses, ∀ x₀ ∈ cd.Frame2.xLeft S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.Frame2.f i m x = 0) →
      cd.Frame2.h m x = cd.Frame2.h m x₀ →
        (modularModel cd.pr cd.generators6 cd.T cd.a).UniformPowerComparison m (cd.Frame2.basePoint11 m x) (cd.Frame2.zeta m x) := by
  filter_upwards [hEventualSet] with m hm y₀ hy₀
  obtain ⟨x, hx, rfl⟩ := cd.mem_image_iff4.1 hy₀
  obtain ⟨hDataZ, -⟩ := hm.2 x hx
  obtain ⟨⟨-, hIm, hBound48, -⟩, -, -, -, -⟩ := hDataZ
  have hDecompAtX := cd.zeta_of_copy hDecomp m x
  have hg0 := cd.rescaled_coord_of_copy hT m x
  have hEventuallyImPos : ∀ᶠ y in 𝓝 (cd.copyIndex m x), ∀ i : Fin n, 0 < (cd.zeta m y (Fin.castAdd k i)).im := by
    refine Filter.eventually_all.2 fun i => ?_
    have h0 : 0 < (cd.zeta m (cd.copyIndex m x) (Fin.castAdd k i)).im := by
      rw [hDecompAtX]
      have := hIm i
      rwa [split_coords_inl] at this
    exact ((Complex.continuous_im.comp (cd.continuous_zeta_coord m _)).tendsto _).eventually
      (lt_mem_nhds h0)
  have h_det : ∀ᶠ y in 𝓝 (cd.copyIndex m x), ∀ e : Fin c,
      cd.rescaledLatticeCoord m y (Sum.inl (e, 0, 0)) * cd.rescaledLatticeCoord m y (Sum.inl (e, 1, 1)) -
        cd.rescaledLatticeCoord m y (Sum.inl (e, 0, 1)) * cd.rescaledLatticeCoord m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    have hc : Continuous fun y => cd.rescaledLatticeCoord m y (Sum.inl (e, 0, 0)) * cd.rescaledLatticeCoord m y (Sum.inl (e, 1, 1)) -
        cd.rescaledLatticeCoord m y (Sum.inl (e, 0, 1)) * cd.rescaledLatticeCoord m y (Sum.inl (e, 1, 0)) :=
      ((cd.continuous_rescaled_coord m _).mul (cd.continuous_rescaled_coord m _)).sub
        ((cd.continuous_rescaled_coord m _).mul (cd.continuous_rescaled_coord m _))
    have h0 : cd.rescaledLatticeCoord m (cd.copyIndex m x) (Sum.inl (e, 0, 0)) * cd.rescaledLatticeCoord m (cd.copyIndex m x) (Sum.inl (e, 1, 1)) -
        cd.rescaledLatticeCoord m (cd.copyIndex m x) (Sum.inl (e, 0, 1)) * cd.rescaledLatticeCoord m (cd.copyIndex m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
      rw [hg0]
      exact (hBound48 e).1
    exact hc.continuousAt.eventually_ne h0
  have hEventuallyPair : ∀ᶠ y in 𝓝 (cd.copyIndex m x), ∀ e : Fin c, (cd.pr e).1 = (cd.pr e).2 →
      cd.rescaledLatticeCoord m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : (cd.pr e).1 = (cd.pr e).2
    · have h0 : cd.rescaledLatticeCoord m (cd.copyIndex m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
        rw [hg0]
        exact (hBound48 e).2.2 he
      exact ((cd.continuous_rescaled_coord m _).continuousAt.eventually_ne h0).mono fun y hy _ => hy
    · exact Filter.Eventually.of_forall fun y h => absurd h he
  filter_upwards [hEventuallyImPos, h_det, hEventuallyPair] with y hImPos8 hDetNe26 hNonvan2 hf hh
  have hfG := cd.output_zero_of_frame_zero hf
  change cd.hLin2 m y = cd.hLin2 m (cd.copyIndex m x) at hh
  have hzf : cd.correctedZeta m y.1 = cd.zeta m y := cd.zeta_eq_corrected_of_defect m y (hh.trans (cd.block_defect_of_copy hT m x))
  show satisfiesModularSystem cd.pr cd.generators6 (cd.a m) (cd.rescaledLatticeCoord m y) (splitCoords (cd.zeta m y))
  refine ⟨fun F hF => ?_, fun i => ?_, fun e => ⟨hDetNe26 e, ?_, hNonvan2 e⟩, fun l => ?_⟩
  · have h1 := hfG (Sum.inr (Sum.inl ⟨F, hF⟩))
    simp only [hScaledFixed] at h1
    rw [cd.modular_poly_value_eq_eval_mul hsq F m y hImPos8] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Finset.prod_ne_zero_iff.mpr fun v _ =>
      cd.denominator_factor_ne_zero m y hImPos8 _ v)
  · rw [split_coords_inl]
    exact hImPos8 i
  · have h2 := hfG (Sum.inr (Sum.inr (Sum.inl e)))
    simp only [hScaledFixed] at h2
    rw [hzf] at h2
    simp only [comm2, split_coords_inl]
    linear_combination h2
  · have h3 := hfG (Sum.inr (Sum.inr (Sum.inr l)))
    simp only [hScaledFixed] at h3
    rw [hzf] at h3
    simp only [split_coords_inr]
    linear_combination h3

theorem local_injectivity_of_chart (hT : ∀ m, 1 ≤ cd.T m) (Λ : Submodule ℚ (Fin (n + k) → ℚ))
    (hli : LinearIndependent ℚ cd.μ) (hSpan26 : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (hDecomp : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0)
    (hinj : ∀ u : Fin cd.s' → ℂ, Function.Injective fun pair : (Fin cd.s' → ℂ) × (Fin cd.ℓ → ℂ) =>
        fun j => ∑ i, ((cd.κ j i : ℚ) : ℂ) * (u i + pair.1 i) + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * pair.2 i)
    (S' : SetSequence (n + k) 0) :
    ∀ᶠ m in PointCountHypotheses, ∀ x₀ ∈ cd.Frame2.xLeft S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.Frame2.f i m x = 0) →
      cd.Frame2.h m x = cd.Frame2.h m x₀ → cd.Frame2.basePoint11 m x = cd.Frame2.basePoint11 m x₀ →
        cd.Frame2.zeta m x = cd.Frame2.zeta m x₀ → x = x₀ := by
  refine Filter.Eventually.of_forall fun m y₀ _ =>
    Filter.Eventually.of_forall fun y _ hh hg hz => ?_
  change cd.hLin2 m y = cd.hLin2 m y₀ at hh
  change cd.rescaledLatticeCoord m y = cd.rescaledLatticeCoord m y₀ at hg
  change cd.zeta m y = cd.zeta m y₀ at hz
  have hExpand16 := cd.scale_cast_ne_zero hT m
  have h2 : y.2 = y₀.2 := by
    rw [cd.complement_coords_from_zeta Λ hli hSpan26 hDecomp hcomp m y, cd.complement_coords_from_zeta Λ hli hSpan26 hDecomp hcomp m y₀, hz]
  have hτ : (fun i => cd.hScaledBound y (Sum.inr (Sum.inl i))) = fun i => cd.hScaledBound y₀ (Sum.inr (Sum.inl i)) := by
    have := @hinj (cd.parameterCoord m) (fun i => cd.hScaledBound y (Sum.inr (Sum.inl i)), y.2)
      (fun i => cd.hScaledBound y₀ (Sum.inr (Sum.inl i)), y₀.2) (by
        funext j
        have e1 := cd.zeta_eq_lattice_expansion m y j
        have e2 := cd.zeta_eq_lattice_expansion m y₀ j
        simp only
        rw [← e1, ← e2, hz])
    exact congrArg Prod.fst this
  have h1 : y.1 = y₀.1 := by
    funext q
    obtain ⟨p, rfl⟩ := cd.indexEquivFin.surjective q
    change cd.hScaledBound y p = cd.hScaledBound y₀ p
    rcases p with e | i | l
    · have := congrFun hg e
      simp only [rescaledLatticeCoord] at this
      exact mul_left_cancel₀ hExpand16 (add_left_cancel this)
    · exact congrFun hτ i
    · have := congrFun hh l
      change y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.indexEquivFin (Sum.inr (Sum.inr l))) =
        y₀.2 l - ((cd.T m : ℝ) : ℂ) * y₀.1 (cd.indexEquivFin (Sum.inr (Sum.inr l))) at this
      rw [h2] at this
      exact mul_left_cancel₀ hExpand16 (sub_right_injective this)
  exact Prod.ext h1 h2

end ZetaApproximationData

theorem bounded_solution_coord_bounds {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ)} {T : ℝ} {a : Fin c' → Fin k → ℤ}
    {d : MatrixCoeffIndex c c' → ℤ} {y : Fin (n + k) → ℂ} (h : boundedModularSolution pr generators6 T a d (splitCoords y)) (j : Fin (n + k)) :
    ‖y j‖ ≤ T ∧ |(y j).re| ≤ 1 := by
  have h1 := h.2.2.1 (finSumFinEquiv.symm j)
  have h2 := h.2.2.2.1 (finSumFinEquiv.symm j)
  simp only [splitCoords, Equiv.apply_symm_apply] at h1 h2
  exact ⟨h1, h2⟩

theorem block_coord_concentration {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ}
    {S : SetSequence (n + k) 0} {g : ℕ → X (n + k) 0 → MatrixCoeffIndex c c' → ℤ} {s' ℓ : ℕ}
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ)
    (hOneLeT19 : ∀ m, 1 ≤ T m) (hDominance3 : On2 S (fun m x => boundedModularSolution pr generators6 (T m) (a m) (g m x) (splitCoords x.1)))
    (hμ : ∀ i, μ i ∈ ModularFiniteness.GL.Loc T S) (p : BlockCoordIndex c c' s' ℓ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖blockCoordFun T g μ μ' p m x - c0‖ ≤ C * T m ^ η := by
  intro η hη
  have hOneLeTPowEta : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (hOneLeT19 m) hη.le
  rcases p with e | i | l
  · refine ⟨1, ?_⟩
    filter_upwards [hDominance3] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have hb := (hm x hx).2.1 e
    have hTPos18 : 0 < T m := by linarith [hOneLeT19 m]
    simp only [blockCoordFun, sub_zero, one_mul]
    rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTPos18]
    exact ((div_le_one hTPos18).2 hb).trans (hOneLeTPowEta m)
  · have hL : μ i ∈ ModularFiniteness.GL.nearlyConstantImDirections T S := hμ i
    obtain ⟨C, hC⟩ := hL η hη
    refine ⟨(∑ j, |((μ i j : ℚ) : ℝ)|) + |C|, ?_⟩
    filter_upwards [hC, hDominance3] with m hc hr
    obtain ⟨c0, hc0⟩ := hc
    refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
    have hDataZ := hr x hx
    simp only [blockCoordFun]
    set w : ℂ := ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j with hw
    have hReEq9 : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re := by
      simp [hw, Complex.re_sum, Complex.mul_re]
    have hImPos8 : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).im - c0 := by
      simp [hw, Complex.im_sum, Complex.mul_im]
    have h1 : |∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have : |(x.1 j).re| ≤ 1 := (bounded_solution_coord_bounds hDataZ j).2
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans_eq (mul_one _)
    have h2 := hc0 x hx
    have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [hOneLeTPowEta m])
    calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
          |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (∑ j, |((μ i j : ℚ) : ℝ)|) + |C| * T m ^ η := by
          rw [hReEq9, hImPos8]
          exact add_le_add h1 (h2.trans h3)
      _ ≤ ((∑ j, |((μ i j : ℚ) : ℝ)|) + |C|) * T m ^ η := by
          have := hOneLeTPowEta m
          have hB : 0 ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith
  · refine ⟨∑ j, |((μ' l j : ℚ) : ℝ)|, ?_⟩
    filter_upwards [hDominance3] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have hTPos18 : 0 < T m := by linarith [hOneLeT19 m]
    have hB : 0 ≤ ∑ j, |((μ' l j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hb : ‖x.1‖ ≤ T m :=
      (pi_norm_le_iff_of_nonneg hTPos18.le).2 fun j => (bounded_solution_coord_bounds (hm x hx) j).1
    simp only [blockCoordFun, sub_zero]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTPos18, div_le_iff₀ hTPos18]
    calc ‖∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j‖ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * ‖x.1‖ :=
          norm_rat_comb_le _ _
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m := mul_le_mul_of_nonneg_left hb hB
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m ^ η * T m :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB (hOneLeTPowEta m)) hTPos18.le

theorem frame_from_toolkit_holds : ModularFiniteness.PointCountReduction.frameFromToolkit := by
  intro hcell hq hAuxInput hSmallSubgroup h1b hAverage hLimit8 hStageInput pf pc n k c c' pr generators6 T a S g σ hTGrowth hCond9 hSpecialLinear2 hσ hFinalInput
    hLocalBound Pm δ hDegBound22 hPolyVanish2
  obtain ⟨s', ℓ, μ, μ', κ, κ', hFamilySpec, hli, hSpan26, hDecomp, hDecompAux, hcomp, hCompAux⟩ :=
    hAuxInput (n + k) (ModularFiniteness.GL.Loc T S)
  have hOneLeT19 : ∀ m, 1 ≤ T m := hTGrowth.2
  have hTendsto18 : Tendsto T PointCountHypotheses atTop := hTGrowth.1
  have hμ : ∀ i, μ i ∈ ModularFiniteness.GL.Loc T S := fun i => hSpan26 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hDominance3 : On2 S (fun m x => boundedModularSolution pr generators6 (T m) (a m) (g m x) (splitCoords x.1)) :=
    on_mono hCond9 (fun m x h => h.1)
  obtain ⟨S', x0, η', hsub, hCellSubsetSpec, hEtaNe3, hx0, hcb⟩ := hcell pf pc (X (n + k) 0) T hTGrowth S
    (Fintype.card (BlockCoordIndex c c' s' ℓ))
    (fun q => blockCoordFun T g μ μ' ((Fintype.equivFin (BlockCoordIndex c c' s' ℓ)).symm q))
    (fun q => block_coord_concentration μ μ' hOneLeT19 hDominance3 hμ _) hSpecialLinear2
  let cd : ZetaApproximationData n k c c' :=
    ⟨pr, generators6, T, a, g, fun j => if σ j = 1 then 1 else -1, s', ℓ, μ, μ', κ, κ', x0, Pm⟩
  have hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1 := by
    intro j
    show (if σ j = 1 then (1 : ℚ) else -1) = 1 ∨ (if σ j = 1 then (1 : ℚ) else -1) = -1
    split_ifs
    · left; rfl
    · right; rfl
  have hSqCastEqSigma : ∀ j, ((cd.sq j : ℚ) : ℝ) = σ j := by
    intro j
    show (((if σ j = 1 then (1 : ℚ) else -1 : ℚ)) : ℝ) = σ j
    rcases hσ j with h | h
    · rw [if_pos h, h]
      simp
    · rw [if_neg (by rw [h]; norm_num), h]
      simp
  have hEventualSet : ∀ᶠ m in PointCountHypotheses, cd.CoordinateFamily S' m := by
    filter_upwards [hx0, hDominance3, Filter.eventually_all.2 hPolyVanish2] with m h0 hr hp
    exact ⟨h0, fun x hx => ⟨hr x (hsub m hx), fun e => hp e x (hsub m hx)⟩⟩
  have hbase : Base T (cd.Frame2.xLeft S') := by
    refine ⟨η', hEtaNe3, cd.on_coord_image_of_on ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [hOneLeT19 m]) _)).2
      fun q => hm q x hx
  have hKappaLeft : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in PointCountHypotheses, ‖hIdem4 (cd.baseZeta m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      On2 (cd.Frame2.xLeft S') (fun m y => BoxInputIndex cd.T m < (cd.baseZeta m (Fin.castAdd k i) +
        cd.latticeLinearPart (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im) := by
    intro i
    by_cases hj : (Pi.single (Fin.castAdd k i) (1 : ℚ) : Fin (n + k) → ℚ) ∈ ModularFiniteness.GL.Loc T S
    · left
      have hk := (hDecompAux _).1 hj
      refine ⟨hk, ?_⟩
      filter_upwards [hx0, hDominance3] with m h0 hr
      have hz := hr (x0 m) (hsub m h0)
      have e : cd.baseZeta m (Fin.castAdd k i) = (x0 m).1 (Fin.castAdd k i) := by
        have := decomposition_recovers_coord μ μ' κ κ' hDecomp (x0 m).1 (Fin.castAdd k i)
        rw [hk] at this
        simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
          add_zero] at this
        exact this
      rw [e]
      have hImPos8 := hz.2.2.2.2 i
      rw [ZetaApproximationData.split_coords_inl] at hImPos8
      exact norm_exp_two_pi_i_le_half _ hImPos8
    · right
      refine cd.on_coord_image_of_on ?_
      filter_upwards [eventuallyOn_of_subfamily (hLocalBound _ hj) hsub] with m hm x hx
      have h1 : BoxInputIndex T m < σ (Fin.castAdd k i) * (x.1 (Fin.castAdd k i)).im := hm x hx
      rw [hFinalInput i, one_mul] at h1
      show BoxInputIndex T m < (cd.baseZeta m (Fin.castAdd k i) + cd.latticeLinearPart (Fin.castAdd k i) (cd.copyIndex m x).1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * (cd.copyIndex m x).2 l).im
      rw [← cd.zeta_eq_base_add_linear m (cd.copyIndex m x) _, cd.zeta_of_copy hDecomp m x]
      exact h1
  have hKappaRight : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      On2 (cd.Frame2.xLeft S') (fun m y => BoxInputIndex cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im) := by
    intro j
    by_cases hj : (Pi.single (Fin.natAdd n j) (1 : ℚ) : Fin (n + k) → ℚ) ∈ ModularFiniteness.GL.Loc T S
    · exact Or.inl ((hDecompAux _).1 hj)
    · right
      refine cd.on_coord_image_of_on ?_
      filter_upwards [eventuallyOn_of_subfamily (hLocalBound _ hj) hsub] with m hm x hx
      have h1 : BoxInputIndex T m < σ (Fin.natAdd n j) * (x.1 (Fin.natAdd n j)).im := hm x hx
      show BoxInputIndex T m < (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m (cd.copyIndex m x) (Fin.natAdd n j)).im
      rw [cd.zeta_of_copy hDecomp m x, ← Complex.ofReal_ratCast, Complex.im_ofReal_mul, hSqCastEqSigma]
      exact h1
  refine ⟨S', cd.Frame2, hsub, hCellSubsetSpec, ?_, ?_⟩
  · exact {
      inj := fun m => cd.chart_embed_inj_on hDecomp m _
      base := hbase
      filtration3 := fun q => cd.output_function_modelled hSmallSubgroup h1b hAverage hLimit8 hTGrowth hq _ hbase hKappaLeft hKappaRight δ hDegBound22 _
      definable := fun q => cd.on_coord_image_of_on (cd.output_vanishes_on_embed hOneLeT19 hDecomp hsq S' hEventualSet _)
      embedding2 := fun e => ⟨Fintype.equivFin (OutputIndex2 c c' generators6) (Sum.inl e), fun m x => by
        show cd.hScaledFixed ((Fintype.equivFin (OutputIndex2 c c' cd.generators6)).symm
          (Fintype.equivFin (OutputIndex2 c c' cd.generators6) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      firstMem := fun m x _ => cd.rescaled_coord_of_copy hOneLeT19 m x
      decompMem := fun m x _ => cd.zeta_of_copy hDecomp m x
      egInjective := fun e e' h => Sum.inl_injective (cd.indexEquivFin.injective h)
      applyEq := fun m x e => rfl
      cardLe3 := cd.zeta_affine_power_bound hTendsto18
      coeff_operator_eigen_eq := fun m x => cd.complement_coords_from_zeta _ hli hSpan26 hDecomp hcomp m x
      finrank_add_eq := by
        show ℓ + Module.finrank ℚ (ModularFiniteness.GL.Loc T S) = n + k
        rw [← hSpan26, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      linearComboNotMem := fun index hκ hm => hκ (hcomp index hm)
      rankLe := le_rfl
      separated2 := cd.defect_constant_on_image hOneLeT19 S'
      h_bound := fun _ => cd.complement_coords_lipschitz hOneLeT19
      encode := cd.local_uniform_power_comparison hOneLeT19 hDecomp hsq S' hEventualSet
      torsion_card_eq_of_base_change := cd.local_injectivity_of_chart hOneLeT19 _ hli hSpan26 hDecomp hcomp hCompAux S' }
  · unfold ReductionData2.hasSplitHeight
    exact ⟨rfl, fun l => cd.indexEquivFin (Sum.inr (Sum.inr l)), fun m x l => rfl⟩

end

end ModularFiniteness.PointCountReduction.ModularChartConstruction
