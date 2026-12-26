/- Reading edition
Combines pivoted factorizations and the product formula to bound diagonal logarithmic sums
below, then controls finite scale contributions by coordinate heights.
-/

import P.Arithmetic.R.RelativeHeightInequalityAndDescent
import P.Arithmetic.P.PairedTorsionStageConstruction

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module
open ArithmeticCore.One (lead LeadingMinorPivotBounds)

section MatrixSection
variable {R ι : Type} [CommRing R] {n : ℕ}

private lemma lead_mul_diagonal (N : Matrix ι (Fin n) R) (D : Fin n → R) (τ : Fin n → ι)
    (i : Fin (n + 1)) :
    lead (N * Matrix.diagonal D) τ i = lead N τ i * ∏ k : Fin i, D (Fin.castLE i.is_le k) := by
  unfold lead
  rw [show (N * Matrix.diagonal D).submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le) =
      N.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le) *
        Matrix.diagonal fun k => D (Fin.castLE i.is_le k) by
    ext a b; simp [Matrix.mul_diagonal]]
  rw [Matrix.det_mul, Matrix.det_diagonal]

private lemma lead_eq_of_initial_columns_eq {s : ℕ} (N : Matrix ι (Fin n) R) (ν : Matrix ι (Fin s) R)
    (hsn : s ≤ n) (j : Fin (s + 1))
    (hN : ∀ l (k : Fin n) (hk : (k : ℕ) < j), N l k = ν l ⟨k, by omega⟩) (τ : Fin n → ι) :
    lead N τ ⟨j, by omega⟩ = lead ν (τ ∘ Fin.castLE hsn) j :=
  congrArg Matrix.det (Matrix.ext fun _ q => hN _ _ q.isLt)

private lemma restrict_extended_row_order {s : ℕ} (hsn : s ≤ n) (τ' : Fin s → ι) (τ₀ : Fin n → ι) :
    (fun i : Fin n => if h : (i : ℕ) < s then τ' ⟨i, h⟩ else τ₀ i) ∘ Fin.castLE hsn = τ' := by
  funext k; simp [k.isLt]

private lemma sum_fin_split_castLE (f : Fin n → ℝ) (j : ℕ) (h : j ≤ n) :
    ∑ i, f i = ∑ k : Fin j, f (Fin.castLE h k) + ∑ i : Fin n with j ≤ i.val, f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => j ≤ i.val),
    add_comm]
  congr 1
  refine (Finset.sum_bij (fun k _ => Fin.castLE h k) (by simp) (fun a _ b _ hab =>
    Fin.castLE_injective h hab) ?_ (by simp)).symm
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
  exact ⟨⟨i, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma absoluteValue_unit_mul {L : Type} [Field L] (w : AbsoluteValue L ℝ) (u : ℤˣ) (x : L) :
    w (((u : ℤ) : L) * x) = w x := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma abs_lead_last_eq_abs_det {L : Type} [Field L] [Fintype ι] [DecidableEq ι]
    (w : AbsoluteValue L ℝ) (M : Matrix ι (Fin n) L) (τ e : Fin n ≃ ι) :
    w (lead M τ (Fin.last n)) = w (M.submatrix e id).det := by
  have h : M.submatrix τ id = (M.submatrix e id).submatrix (τ.trans e.symm) id := by
    ext a b; simp
  change w (M.submatrix τ id).det = _
  rw [h, Matrix.det_permute, absoluteValue_unit_mul]

private lemma sum_log_diag_tail_eq_log_lead_sub {L : Type} [Field L] (w : AbsoluteValue L ℝ) {M : Matrix ι (Fin n) L}
    {τ : Fin n ≃ ι} {Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L}
    (hF : PivotedFactorizationConditions M τ Y B) (hl : ∀ i, lead M τ i ≠ 0) (j : ℕ) (hj : j ≤ n) :
    ∑ i : Fin n with j ≤ i.val, Real.log (w (B i i)) =
      Real.log (w (lead M τ (Fin.last n))) - Real.log (w (lead M τ ⟨j, by omega⟩)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun m => Real.log (w (lead M τ ⟨min m n, by omega⟩)) :=
    ⟨_, rfl⟩
  have key : ∀ i : Fin n, Real.log (w (B i i)) = f (i + 1) - f i := by
    intro i
    have h1 : B i i = lead M τ i.succ / lead M τ i.castSucc := by
      rw [eq_div_iff (hl _)]; exact hF.2.2.1 i
    have e1 : (⟨min (i + 1) n, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext (by simp)
    have e2 : (⟨min i n, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext (by simp)
    simp only [hf, e1, e2, h1, map_div₀]
    exact Real.log_div (w.pos (hl _)).ne' (w.pos (hl _)).ne'
  have hFLast : f n = Real.log (w (lead M τ (Fin.last n))) := by
    have h3 : (⟨min n n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (min_self n)
    rw [hf]; dsimp only; rw [h3]
  have hFj : f j = Real.log (w (lead M τ ⟨j, by omega⟩)) := by
    have h4 : (⟨min j n, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext (min_eq_left hj)
    rw [hf]; dsimp only; rw [h4]
  rw [← hFLast, ← hFj, Finset.sum_filter]
  calc ∑ i : Fin n, (if j ≤ (i : ℕ) then Real.log (w (B i i)) else 0)
      = ∑ i : Fin n, (f (max ((i : ℕ) + 1) j) - f (max (i : ℕ) j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [key, max_eq_left (by omega), max_eq_left h]
        · rw [max_eq_right (by omega), max_eq_right (by omega), sub_self]
    _ = f (max n j) - f (max 0 j) := by
        rw [Fin.sum_univ_eq_sum_range (fun m => f (max (m + 1) j) - f (max m j)) n]
        exact Finset.sum_range_sub (fun m => f (max m j)) n
    _ = f n - f j := by rw [max_eq_left hj, max_eq_right (Nat.zero_le _)]
end MatrixSection

section Point
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type} (d : HeightSetup F s r)

omit [NumberField F] in
private lemma det_rectangle_place_matrix (κ : RectangleRepresentation (Fin s ⊕ Fin r)) (u : F) :
    (rectanglePlaceMatrix κ u).det = if κ.kind = 1 then ((κ.e κ.i₀ : F) / u)⁻¹ else 1 := by
  unfold rectanglePlaceMatrix
  split_ifs
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have h := Matrix.det_updateCol_sum (1 : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) κ.i₀
      fun l => (κ.e l : F) / u
    simp only [Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Matrix.det_one] at h
    rw [h]
  · exact Matrix.det_one

private lemma det_rectangle_place_matrix_ne_zero {κ : RectangleRepresentation (Fin s ⊕ Fin r)} {W : ℕ} (hκ : κ.IsAdmissible12 W) {u : F}
    (hu : u ≠ 0) : (rectanglePlaceMatrix κ u).det ≠ 0 := by
  rw [det_rectangle_place_matrix]
  split_ifs with h1
  · exact inv_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr (hκ.2.2 h1)) hu)
  · exact one_ne_zero

private lemma scale_pos3 : 0 < d.scale_transfer_props := Nat.ceil_pos.mpr (Real.exp_pos _)

private lemma scale_ne_zero3 (b : Bool) : d.inverseScale2 b ≠ 0 := by
  unfold HeightSetup.inverseScale2; split_ifs
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr (scale_pos3 d).ne')
  · exact one_ne_zero

private lemma det_scaled_stage_matrix (ch : StageChoices s r φ) (κ : RectangleRepresentation (Fin s ⊕ Fin r)) (j : ℕ) :
    ((d.scaledStageMatrix ch κ j).submatrix finSumFinEquiv.symm id).det =
      (rectanglePlaceMatrix κ (d.u κ.real)).det *
        ((d.eventual_base_mem (ch.π j) j).submatrix finSumFinEquiv.symm id).det *
        ∏ k, d.inverseScale2 κ.real ^ d.size j k := by
  unfold HeightSetup.scaledStageMatrix
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,
    Matrix.submatrix_mul _ _ _ finSumFinEquiv.symm _ finSumFinEquiv.symm.bijective,
    Matrix.submatrix_id_id, Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_diagonal]

private lemma mul_stage_initial_columns_eq (ch : StageChoices s r φ) (Φ : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F)
    (j : ℕ) (hjs : j ≤ s) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) (hk : (k : ℕ) < j) :
    (Φ * d.eventual_base_mem (ch.π j) j) l k = (Φ * d.ν) l ⟨k, by omega⟩ := by
  have hKLt : (k : ℕ) < s := by omega
  simp [Matrix.mul_apply, HeightSetup.eventual_base_mem, hk, hKLt]

private lemma log_abs_lead_scaled_stage_matrix (ch : StageChoices s r φ) (w : AbsoluteValue F ℝ)
    (κ : RectangleRepresentation (Fin s ⊕ Fin r)) (j : ℕ) (τ : Fin (s + r) ≃ Fin s ⊕ Fin r)
    (h1 : (rectanglePlaceMatrix κ (d.u κ.real)).det ≠ 0)
    (h2 : ((d.eventual_base_mem (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    Real.log (w (lead (d.scaledStageMatrix ch κ j) τ (Fin.last _))) =
      Real.log (w (rectanglePlaceMatrix κ (d.u κ.real)).det) +
        Real.log (w ((d.eventual_base_mem (ch.π j) j).submatrix finSumFinEquiv.symm id).det) +
        ∑ k, (d.size j k : ℝ) * Real.log (w (d.inverseScale2 κ.real)) := by
  have hA := (w.pos h1).ne'
  have hB := (w.pos h2).ne'
  have hC : ∀ k, w (d.inverseScale2 κ.real ^ d.size j k) ≠ 0 :=
    fun k => (w.pos (pow_ne_zero _ (scale_ne_zero3 d _))).ne'
  rw [abs_lead_last_eq_abs_det w _ τ finSumFinEquiv.symm, det_scaled_stage_matrix, map_mul, map_mul, map_prod,
    Real.log_mul (mul_ne_zero hA hB) (Finset.prod_ne_zero_iff.mpr fun k _ => hC k),
    Real.log_mul hA hB, Real.log_prod fun k _ => hC k]
  simp only [map_pow, Real.log_pow]

private lemma scaled_stage_pivot_properties (hMinorBound2 : LeadingMinorPivotBounds) (hPivotFactor : TriangularFactorization) {g : ℕ}
    {ch : StageChoices s r φ} (hC : AdmissibleChartChoices d g ch) (w : AbsoluteValue F ℝ)
    {κ : RectangleRepresentation (Fin s ⊕ Fin r)} (hκ : κ.IsAdmissible12 d.W) (hu : d.u κ.real ≠ 0) (j : Fin (s + 1)) :
    (∀ i, lead (d.scaledStageMatrix ch κ j) (choosePivotOrder w (d.scaledStageMatrix ch κ j)) i ≠ 0) ∧
    (∀ i l, w (ArithmeticCore.One.minor3 (d.scaledStageMatrix ch κ j) (choosePivotOrder w (d.scaledStageMatrix ch κ j)) i l) ≤
      w (lead (d.scaledStageMatrix ch κ j) (choosePivotOrder w (d.scaledStageMatrix ch κ j)) i.succ)) ∧
    PivotedFactorizationConditions (d.scaledStageMatrix ch κ j) (choosePivotOrder w (d.scaledStageMatrix ch κ j))
      (d.stageFactorization ch (ch.cls κ fun j => choosePivotOrder w (d.scaledStageMatrix ch κ j)) j).1
      (d.stageFactorization ch (ch.cls κ fun j => choosePivotOrder w (d.scaledStageMatrix ch κ j)) j).2 := by
  set M := d.scaledStageMatrix ch κ j with hM
  have hLeadNe : lead M finSumFinEquiv.symm (Fin.last _) ≠ 0 := by
    change (M.submatrix finSumFinEquiv.symm id).det ≠ 0
    rw [hM, det_scaled_stage_matrix]
    exact mul_ne_zero (mul_ne_zero (det_rectangle_place_matrix_ne_zero hκ hu) (hC.2.2.1 j))
      (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (scale_ne_zero3 d _))
  obtain ⟨τ, hτ, hTauSpec⟩ := hMinorBound2 F _ w _ M _ hLeadNe
  have hspec : (∀ i, lead M (choosePivotOrder w M) i ≠ 0) ∧
      ∀ i l, w (ArithmeticCore.One.minor3 M (choosePivotOrder w M) i l) ≤ w (lead M (choosePivotOrder w M) i.succ) :=
    Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
      (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (ArithmeticCore.One.minor3 M τ i l) ≤ w (lead M τ i.succ))
      ⟨τ, hτ, fun i l => (hTauSpec i).1 l⟩
  refine ⟨hspec.1, hspec.2, ?_⟩
  have hOrderEq : ch.order (ch.cls κ fun j => choosePivotOrder w (d.scaledStageMatrix ch κ j))
      (Fin.ofNat _ (j : ℕ)) = choosePivotOrder w M := by
    rw [(hC.2.1 κ hκ _).2]
    simp [hM]
  unfold HeightSetup.stageFactorization
  rw [(hC.2.1 κ hκ _).1, hOrderEq, ← hM]
  unfold reductionPair
  rw [ite_eq_left_of_eq_true _ _ (eq_true hspec.1)]
  obtain ⟨Y, B, hYBSpec⟩ := hPivotFactor F _ _ M _ hspec.1
  exact Classical.epsilon_spec (p := fun p : _ × _ => PivotedFactorizationConditions M (choosePivotOrder w M) p.1 p.2)
    ⟨(Y, B), hYBSpec⟩

private lemma sum_log_places_eq_zero5 {x : F} (hx : x ≠ 0) (T : Finset (FinitePlace F))
    (hT : ∀ w ∉ T, w x = 1) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) + ∑ w ∈ T, Real.log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun w hw => by
    by_contra h'; exact hw (hT w h')] at h
  have hI : ∀ w : InfinitePlace F, w x ^ w.mult ≠ 0 := fun w => pow_ne_zero _ (w.1.pos hx).ne'
  have hF : ∀ w : FinitePlace F, w x ≠ 0 := fun w => (w.1.pos hx).ne'
  have := congrArg Real.log h
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => hI w)
    (Finset.prod_ne_zero_iff.mpr fun w _ => hF w), Real.log_prod fun w _ => hI w,
    Real.log_prod fun w _ => hF w, Real.log_one] at this
  simpa [Real.log_pow] using this
end Point

theorem diagonal_log_sum_lower_bound : DiagonalLogSumLowerBound := by
  classical
  intro hMinorBound2 hPivotFactor F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC j
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -, -⟩ := hP
  obtain ⟨hu, hKappa, hκ₁, -⟩ := hK
  have hjn : (j : ℕ) ≤ s + r := by omega
  have hjs : (j : ℕ) ≤ s := by omega
  have hδ := hC.2.2.1 j
  have hI := fun w : InfinitePlace F => scaled_stage_pivot_properties d hMinorBound2 hPivotFactor hC w.1 (hKappa w).1 (hu _).1 j
  have hF := fun w : FinitePlace F => scaled_stage_pivot_properties d hMinorBound2 hPivotFactor hC w.1 (hκ₁ w).1 (hu _).1 j
  obtain ⟨T, hST, hT⟩ : ∃ T : Finset (FinitePlace F), S ⊆ T ∧ ∀ w ∉ T,
      ∀ τ i, lead (d.eventual_base_mem (ch.π j) j) τ i ≠ 0 → w (lead (d.eventual_base_mem (ch.π j) j) τ i) = 1 := by
    have hX : (⋃ p : (Fin (s + r) → Fin s ⊕ Fin r) × Fin (s + r + 1),
        {w : FinitePlace F | lead (d.eventual_base_mem (ch.π j) j) p.1 p.2 ≠ 0 ∧
          w (lead (d.eventual_base_mem (ch.π j) j) p.1 p.2) ≠ 1}).Finite := by
      refine Set.finite_iUnion fun p => ?_
      by_cases h : lead (d.eventual_base_mem (ch.π j) j) p.1 p.2 = 0
      · simp [h]
      · exact (FinitePlace.hasFiniteMulSupport h).subset fun w hw => hw.2
    refine ⟨S ∪ hX.toFinset, Finset.subset_union_left, fun w hw τ i hNotMem => ?_⟩
    by_contra h
    exact hw (Finset.mem_union_right _
      (hX.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨(τ, i), hNotMem, h⟩)))
  have hStageEq : ∀ w : FinitePlace F, d.scaledStageMatrix ch (d.κ₁ w) j =
      rectanglePlaceMatrix (d.κ₁ w) (d.u false) * d.eventual_base_mem (ch.π j) j := by
    intro w; simp [HeightSetup.scaledStageMatrix, HeightSetup.inverseScale2, (hκ₁ w).2.1]
  have hStageEqOut : ∀ w : FinitePlace F, w ∉ S → d.scaledStageMatrix ch (d.κ₁ w) j = d.eventual_base_mem (ch.π j) j := by
    intro w hw
    have h0 : (d.κ₁ w).kind ≠ 1 := by rw [(hκ₁ w).2.2.1 hw]; decide
    rw [hStageEq, rectanglePlaceMatrix]; simp [h0]
  have hMI : ∀ w : InfinitePlace F, d.scaledStageMatrix ch (d.integerShift w) j =
      (1 : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) * d.eventual_base_mem (ch.π j) j * Matrix.diagonal fun k =>
          ((d.scale_transfer_props : F)⁻¹) ^ d.size j k := by
    intro w
    have h2 : (d.integerShift w).kind ≠ 1 := by rw [(hKappa w).2.2.1]; decide
    simp [HeightSetup.scaledStageMatrix, rectanglePlaceMatrix, h2, HeightSetup.inverseScale2, (hKappa w).2.1]
  obtain ⟨logInf, hLogInfDef⟩ : ∃ f : InfinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.scaledStageMatrix ch (d.integerShift w) j) (choosePivotOrder w.1 (d.scaledStageMatrix ch (d.integerShift w) j))
      ⟨j, by omega⟩)) := ⟨_, rfl⟩
  obtain ⟨logInfAlt, hnI⟩ : ∃ f : InfinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.scaledStageMatrix ch (d.integerShift w) j) (choosePivotOrder w.1 (d.scaledStageMatrix ch (d.integerShift w) j))
      (Fin.last _))) := ⟨_, rfl⟩
  obtain ⟨lF, hLogFinDef⟩ : ∃ f : FinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.scaledStageMatrix ch (d.κ₁ w) j) (choosePivotOrder w.1 (d.scaledStageMatrix ch (d.κ₁ w) j))
      ⟨j, by omega⟩)) := ⟨_, rfl⟩
  obtain ⟨logFin, hLogFinSpec⟩ : ∃ f : FinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.scaledStageMatrix ch (d.κ₁ w) j) (choosePivotOrder w.1 (d.scaledStageMatrix ch (d.κ₁ w) j))
      (Fin.last _))) := ⟨_, rfl⟩
  have hSizeEq : d.negLogDiagonalSum ch j =
      -(∑ w : InfinitePlace F, (w.mult : ℝ) * (logInfAlt w - logInf w) + ∑ w ∈ T, (logFin w - lF w)) := by
    have hInfSum : ∀ w : InfinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.stageFactorization ch (d.infinitePlaceClass ch w) j).2 i i)) = logInfAlt w - logInf w := by
      intro w; rw [hnI, hLogInfDef]; exact sum_log_diag_tail_eq_log_lead_sub w.1 (hI w).2.2 (hI w).1 j hjn
    have hFinSum : ∀ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.stageFactorization ch (d.finitePlaceClass ch w) j).2 i i)) = logFin w - lF w := by
      intro w; rw [hLogFinSpec, hLogFinDef]; exact sum_log_diag_tail_eq_log_lead_sub w.1 (hF w).2.2 (hF w).1 j hjn
    have hsupp : ∀ w ∉ T, logFin w - lF w = 0 := by
      intro w hw
      have hl := (hF w).1
      rw [hStageEqOut w fun h => hw (hST h)] at hl
      rw [hLogFinSpec, hLogFinDef]; dsimp only
      rw [hStageEqOut w fun h => hw (hST h), hT w hw _ _ (hl _), hT w hw _ _ (hl _), Real.log_one,
        sub_self]
    unfold HeightSetup.negLogDiagonalSum
    simp_rw [hInfSum, hFinSum]
    rw [finsum_eq_sum_of_support_subset (s := T) _ fun w hw => ?_]
    by_contra h; exact hw (hsupp w h)
  obtain ⟨δ, hDeltaDef⟩ : ∃ x : F, x = ((d.eventual_base_mem (ch.π j) j).submatrix finSumFinEquiv.symm id).det :=
    ⟨_, rfl⟩
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hInfLog : ∀ w : InfinitePlace F,
      logInfAlt w = Real.log (w δ) - ∑ k, (d.size j k : ℝ) * d.logScale5 := by
    intro w
    have h2 : (d.integerShift w).kind ≠ 1 := by rw [(hKappa w).2.2.1]; decide
    have hs : w.1 (d.inverseScale2 true) = (d.scale_transfer_props : ℝ)⁻¹ := by
      simp only [HeightSetup.inverseScale2, ↓reduceIte, map_inv₀]; exact congrArg _ (w.map_natCast _)
    rw [hnI, hDeltaDef]; dsimp only
    refine (log_abs_lead_scaled_stage_matrix d ch w.1 _ _ _ (det_rectangle_place_matrix_ne_zero (hKappa w).1 (hu _).1) hδ).trans ?_
    rw [det_rectangle_place_matrix, (hKappa w).2.1, hs]
    simp [h2, Real.log_inv, HeightSetup.logScale5]
    rfl
  have hFinLog : ∀ w : FinitePlace F, logFin w =
      (if (d.κ₁ w).kind = 1 then Real.log (w (d.u false)) else 0) + Real.log (w δ) := by
    intro w
    rw [hLogFinSpec, hDeltaDef]; dsimp only
    refine (log_abs_lead_scaled_stage_matrix d ch w.1 _ _ _ (det_rectangle_place_matrix_ne_zero (hκ₁ w).1 (hu _).1) hδ).trans ?_
    rw [det_rectangle_place_matrix, (hκ₁ w).2.1]
    simp only [HeightSetup.inverseScale2, Bool.false_eq_true, ite_false, map_one, Real.log_one,
      mul_zero, Finset.sum_const_zero, add_zero]
    congr 1
    split_ifs with h1
    · have he : w.1 ((d.κ₁ w).e (d.κ₁ w).i₀ : F) = 1 := ((hκ₁ w).2.2.2.2.2 h1).2
      show Real.log (w.1 _) = Real.log (w.1 _)
      rw [map_inv₀, map_div₀, he, one_div, inv_inv]
    · simp
  have hProdFormula := sum_log_places_eq_zero5 (hDeltaDef ▸ hδ) T fun w hw => by
    rw [hDeltaDef]; exact hT w hw finSumFinEquiv.symm (Fin.last _) hδ
  have hKindSum : ∑ w ∈ T, (if (d.κ₁ w).kind = 1 then Real.log (w (d.u false)) else 0) =
      -finiteKindOneLogSum d S := by
    unfold finiteKindOneLogSum
    rw [neg_neg, Finset.sum_filter]
    refine (Finset.sum_subset hST fun w _ hw => ?_).symm
    have h0 : (d.κ₁ w).kind ≠ 1 := by rw [(hκ₁ w).2.2.1 hw]; decide
    simp [h0]
  have hN : ∑ w : InfinitePlace F, (w.mult : ℝ) * logInfAlt w + ∑ w ∈ T, logFin w =
      -(finrank ℚ F * ∑ k, (d.size j k : ℝ) * d.logScale5) - finiteKindOneLogSum d S := by
    simp only [hInfLog, hFinLog, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, hKindSum]
    rw [← Finset.sum_mul, hm]
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ k : Fin j, (d.size j (Fin.castLE hjn k) : ℝ) := ⟨_, rfl⟩
  have hfin : ∀ w ∈ T, ∀ τ : Fin s → Fin s ⊕ Fin r,
      w (lead (rectanglePlaceMatrix (d.κ₁ w) (d.u false) * d.ν) τ j) ≤ Real.exp (lF w) := by
    intro w _ τ
    have hcol : ∀ l (k : Fin (s + r)) (hk : (k : ℕ) < j), d.scaledStageMatrix ch (d.κ₁ w) j l k =
        (rectanglePlaceMatrix (d.κ₁ w) (d.u false) * d.ν) l ⟨k, by omega⟩ := by
      intro l k hk; rw [hStageEq]; exact mul_stage_initial_columns_eq d ch _ j hjs l k hk
    have hle := ((hF w).2.2.2.2.2.2.2 w.1 (hF w).2.1 1
      (Or.inr ⟨le_rfl, fun a b => map_add_le_max w a b⟩)).2.2
      (fun i : Fin (s + r) => if h : (i : ℕ) < s then τ ⟨i, h⟩ else
        choosePivotOrder w.1 (d.scaledStageMatrix ch (d.κ₁ w) j) i) ⟨j, by omega⟩
    rw [lead_eq_of_initial_columns_eq _ _ (Nat.le_add_right s r) j hcol, restrict_extended_row_order, one_mul] at hle
    rw [hLogFinDef]; dsimp only
    exact hle.trans_eq (Real.exp_log (w.1.pos ((hF w).1 _))).symm
  have hinf : ∀ (w : InfinitePlace F) (τ : Fin s → Fin s ⊕ Fin r), w (lead d.ν τ j) ≤
      Real.exp ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 + logInf w + Q * d.logScale5) := by
    intro w τ
    have hcol : ∀ l (k : Fin (s + r)) (hk : (k : ℕ) < j),
        ((1 : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) * d.eventual_base_mem (ch.π j) j) l k =
          d.ν l ⟨k, by omega⟩ := by
      intro l k hk; rw [mul_stage_initial_columns_eq d ch 1 j hjs l k hk, Matrix.one_mul]
    have hle := ((hI w).2.2.2.2.2.2.2 w.1 (hI w).2.1 ((2 : ℝ) ^ (s + r) ^ 2)
      (Or.inl le_rfl)).2.2
      (fun i : Fin (s + r) => if h : (i : ℕ) < s then τ ⟨i, h⟩ else
        choosePivotOrder w.1 (d.scaledStageMatrix ch (d.integerShift w) j) i) ⟨j, by omega⟩
    have hlead : lead (d.scaledStageMatrix ch (d.integerShift w) j)
        (fun i : Fin (s + r) => if h : (i : ℕ) < s then τ ⟨i, h⟩ else
          choosePivotOrder w.1 (d.scaledStageMatrix ch (d.integerShift w) j) i) ⟨j, by omega⟩ =
        lead d.ν τ j * ∏ k : Fin j, ((d.scale_transfer_props : F)⁻¹) ^ d.size j (Fin.castLE hjn k) := by
      rw [hMI w, lead_mul_diagonal, lead_eq_of_initial_columns_eq _ _ (Nat.le_add_right s r) j hcol,
        restrict_extended_row_order]
    have hScalePos : (0 : ℝ) < d.scale_transfer_props := Nat.cast_pos.mpr (scale_pos3 d)
    have hP : w.1 (∏ k : Fin j, ((d.scale_transfer_props : F)⁻¹) ^ d.size j (Fin.castLE hjn k)) =
        Real.exp (-(Q * d.logScale5)) := by
      have hs : w.1 ((d.scale_transfer_props : F)⁻¹) = (d.scale_transfer_props : ℝ)⁻¹ := by
        rw [map_inv₀]; exact congrArg _ (w.map_natCast _)
      rw [map_prod, hQ, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_pow, hs, HeightSetup.logScale5, ← mul_neg, ← Real.log_inv, Real.exp_nat_mul,
        Real.exp_log (inv_pos.mpr hScalePos)]
    rw [hlead, map_mul, hP] at hle
    have hb : Real.exp (logInf w) = w.1 (lead (d.scaledStageMatrix ch (d.integerShift w) j)
        (choosePivotOrder w.1 (d.scaledStageMatrix ch (d.integerShift w) j)) ⟨j, by omega⟩) := by
      rw [hLogInfDef]; exact Real.exp_log (w.1.pos ((hI w).1 _))
    have h2 : Real.exp ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2) = 2 ^ (s + r) ^ 2 := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    rw [Real.exp_add, Real.exp_add, h2, hb]
    calc w (lead d.ν τ j)
        = w.1 (lead d.ν τ j) * Real.exp (-(Q * d.logScale5)) * Real.exp (Q * d.logScale5) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hMinSpec := hMin.2.2.2.2 j T lF _ hfin hinf
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at hMinSpec
  have hInfSumEq : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 + logInf w + Q * d.logScale5) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * logInf w +
        finrank ℚ F * ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 + Q * d.logScale5) := by
    rw [← hm, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hsplit := sum_fin_split_castLE (fun k => (d.size j k : ℝ) * d.logScale5) j hjn
  have hQs : ∑ k : Fin j, (d.size j (Fin.castLE hjn k) : ℝ) * d.logScale5 = Q * d.logScale5 := by
    rw [hQ, Finset.sum_mul]
  rw [hQs] at hsplit
  rw [hSizeEq]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hInfSumEq] at hMinSpec
  rw [hsplit] at hN
  linarith

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module
open StatementData (ht)

namespace FiniteScaleLogSumBound

variable {F : Type} [Field F] [NumberField F]

theorem sum_abs_log_le_twice_log_height (S : Finset (FinitePlace F)) {y : F} (hy : y ≠ 0) :
    ∑ w ∈ S, |Real.log (w y)| ≤ 2 * Height.logHeight₁ y := by
  have key : ∀ z : F, z ≠ 0 → ∑ w ∈ S, Real.posLog (w z) ≤ Height.logHeight₁ z := by
    intro z hz
    classical
    have hfin : (Function.support fun w : FinitePlace F => Real.posLog (w z)).Finite := by
      refine (FinitePlace.hasFiniteMulSupport hz).subset ?_
      intro w hw
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      intro h1
      exact hw (by rw [h1]; simp)
    have h1 : ∑ w ∈ S, Real.posLog (w z) ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w z) := by
      rw [finsum_eq_sum_of_support_subset _ (s := S ∪ hfin.toFinset) (by
        intro w hw; simpa using Or.inr hw)]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Real.posLog_nonneg)
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v z) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    rw [NumberField.logHeight₁_eq]
    linarith
  have e : ∑ w ∈ S, |Real.log (w y)| =
      ∑ w ∈ S, Real.posLog (w y) + ∑ w ∈ S, Real.posLog (w y⁻¹) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.abs_log_eq_posLog_add_posLog_inv, map_inv₀]
  rw [e, two_mul]
  have := key y hy
  have := key y⁻¹ (inv_ne_zero hy)
  rw [Height.logHeight₁_inv] at this
  linarith

theorem neg_log_le_abs_log_of_zpow_ratio (w : FinitePlace F) {y u : F} (hy : y ≠ 0) (hu : u ≠ 0) {e : ℤ}
    (he : e ≠ 0) (h₁ : w (y * u ^ (-e)) ≤ 1) (h₂ : w (u ^ e / y) ≤ 1) :
    -Real.log (w u) ≤ |Real.log (w y)| := by
  have hy' : 0 < w y := w.pos_iff.mpr hy
  have hu' : 0 < w u := w.pos_iff.mpr hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have l₁ := Real.log_le_log (by positivity) h₁
  have l₂ := Real.log_le_log (by positivity) h₂
  rw [Real.log_one, Real.log_mul hy'.ne' (zpow_pos hu' _).ne', Real.log_zpow] at l₁
  rw [Real.log_one, Real.log_div (zpow_pos hu' _).ne' hy'.ne', Real.log_zpow] at l₂
  have hLogEq : Real.log (w y) = e * Real.log (w u) := by push_cast at l₁; linarith
  have hE : (1 : ℝ) ≤ |(e : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs he
  rw [hLogEq, abs_mul]
  calc -Real.log (w u) ≤ |Real.log (w u)| := neg_le_abs _
    _ = 1 * |Real.log (w u)| := (one_mul _).symm
    _ ≤ |(e : ℝ)| * |Real.log (w u)| := mul_le_mul_of_nonneg_right hE (abs_nonneg _)

end FiniteScaleLogSumBound

open FiniteScaleLogSumBound in
theorem finite_scale_log_sum_bound : FiniteScaleLogSumBound := by
  intro F ι _ _ _ _ K D W x J u integerShift κ₁ S hx hK
  obtain ⟨hu, -, h1, -⟩ := hK
  have hloc : ∀ w ∈ S.filter (fun w => (κ₁ w).kind = 1),
      -Real.log (w (u false)) ≤ ∑ l, |Real.log (w (x l))| := by
    intro w hw
    have hk := (Finset.mem_filter.mp hw).2
    obtain ⟨⟨-, -, hWThird⟩, -, -, -, hb, -⟩ := h1 w
    obtain ⟨b₁, b₂⟩ := hb (κ₁ w).i₀
    calc -Real.log (w (u false)) ≤ |Real.log (w (x (κ₁ w).i₀))| :=
          neg_log_le_abs_log_of_zpow_ratio w (hx _) (hu false).1 (hWThird hk) b₁ (by simpa [hk] using b₂)
      _ ≤ ∑ l, |Real.log (w (x l))| :=
          Finset.single_le_sum (f := fun l => |Real.log (w (x l))|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  calc -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false)))
      = ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (u false)) := by
        rw [Finset.sum_neg_distrib]
    _ ≤ ∑ w ∈ S with (κ₁ w).kind = 1, ∑ l, |Real.log (w (x l))| := Finset.sum_le_sum hloc
    _ ≤ ∑ w ∈ S, ∑ l, |Real.log (w (x l))| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = ∑ l, ∑ w ∈ S, |Real.log (w (x l))| := Finset.sum_comm
    _ ≤ ∑ l, 2 * Height.logHeight₁ (x l) :=
        Finset.sum_le_sum fun l _ => sum_abs_log_le_twice_log_height S (hx l)
    _ = 2 * finrank ℚ F * ∑ l, ht (x l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [StatementData.ht]
        field_simp

end ArithmeticCore.FixedDegree2

end
