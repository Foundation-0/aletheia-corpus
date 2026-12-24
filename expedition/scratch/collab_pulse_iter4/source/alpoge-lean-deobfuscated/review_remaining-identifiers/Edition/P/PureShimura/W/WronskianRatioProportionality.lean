/- Reading edition
Shows that proportional ratio identities force one vector to be a scalar multiple of
another and assembles the resulting proportionality statement from earlier parameter
bounds.
-/

import P.PureShimura.B.BoundedJetLinearRelations

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.RationalPeriodMap
open Matrix PureShimura2.ModelValuationsAndHeights.K
open W (IsBoundedAlgebraic HasBoundedRepresentative HolomorphicGrowth domainComplexDimension directionalJetDet)

theorem ne_zero_and_exists_smul_of_proportional {κ : Type} {a b : κ → ℂ} {i : κ} (n : a i ≠ 0) (h : ∀ l, b l * a i = b i * a l) : a ≠ 0 ∧ ∃ s : ℂ, b = s • a :=
  ⟨fun z => n (congrFun z i), b i / a i, funext fun l => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, h]⟩

theorem lam : LambdaPowerConstancyStage := fun base pr li n => by
  obtain ⟨c₁, li⟩ := li n
  obtain ⟨c, nu⟩ := exists_pow_bound_with_upper_bound n c₁
  refine ⟨c, fun D r M w z Δ hDown hDelta E r' u β Q S B hConstZero hβ hQ hFormulaEq hLinIndep sp hS => ?_⟩
  obtain ⟨cd, ch⟩ := ex base hβ
  obtain ⟨-, M0, hMSpec, hWSpec, wr'⟩ := E.pos
  have en : domainComplexDimension D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans hDown
  have hPr := fun J => (pr D M w r z β J M0 hMSpec E.coordForm hβ).1
  have hΔ : Δ * M ^ D.n ^ 2 * w ^ domainComplexDimension D ≤ (Δ + 1) ^ (1 + n ^ 2 + n) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul Δ.le_succ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos
      (Nat.pow_le_pow_left hDown 2)))) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos en))
  have hBound : (domainComplexDimension D + 1) * ((Δ + 1) ^ (1 + n ^ 2 + n) * (domainComplexDimension D + 1) ^ domainComplexDimension D * 1) ≤ traceOrthogonalCenter n Δ :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right n.succ_pos en))))
  have eZ : domainComplexDimension D + 1 ≤ traceOrthogonalCenter n Δ := (Nat.le_mul_of_pos_right _ (by positivity)).trans hBound
  have hDeltaLe : Δ + 1 ≤ traceOrthogonalCenter n Δ := ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((mul_one _).ge.trans (Nat.le_mul_of_pos_left _ (by omega))))).trans hBound
  obtain ⟨V, hZLeV, hAuxB, hV⟩ := nu Δ B hConstZero
  obtain ⟨V₀, hVZeroMem, hVZeroBound, hVZeroAux⟩ := nu Δ 0 le_rfl
  generalize traceOrthogonalCenter n Δ = Z at hBound eZ hDeltaLe hZLeV hVZeroMem
  have hWLeZ : w ≤ Z := by omega
  have rZ : r ≤ Z := by omega
  have hNonneg : ∀ V : ℝ, 0 ≤ V → 0 ≤ cubicTagBound n V := fun V h => by unfold cubicTagBound b1; positivity
  have hSumLeQ : Z * (Z * Z + 1) + (Z * (Z * Z + 1) + Z * (Z * (Z * (Z * Z)))) ≤ Q := le_trans (Nat.cast_le (α := ℝ).1 (by
    have := hNonneg V₀ hVZeroBound
    rw [add_zero] at hVZeroAux
    push_cast
    exact le_trans (by gcongr) ((le_add_of_nonneg_left (by positivity)).trans hVZeroAux))) hQ
  have mZ : w * (domainComplexDimension D + 1) + 1 ≤ Z * Z + 1 := by gcongr
  have m0 : 0 < w * (domainComplexDimension D + 1) + 1 := Nat.succ_pos _
  have hMulLe := Nat.mul_le_mul hWLeZ mZ
  have hWZLe : w * Z ≤ Z * (Z * Z + 1) := Nat.mul_le_mul hWLeZ ((Nat.le_mul_self Z).trans (Nat.le_succ _))
  choose! t t0 ht using fun y m => (hS y m).1.2
  obtain ⟨I, hI⟩ := E.theta_tangent_eq_zero_of_proportional β hβ _ (EntrywiseAnalyticAt.P.base_point_mem_domain (D := D))
  obtain ⟨d, d1, G, g1, ⟨x, hx, g2⟩, hGSpec⟩ := exists_proportional_bounded_weighted_sections ch E hFormulaEq (fun y m => ⟨t0 y m, fun i => W.CramerKernelSpan.mono (ht y m i) hAuxB⟩) hΔ hBound (by omega) hZLeV en hI
    rZ eZ fun J => (hPr J).1.1
  have hNestedMulLe := Nat.mul_le_mul hWLeZ (Nat.mul_le_mul hWLeZ d1)
  have hSpanSingle : ∀ i, D.IsAutomorphicForm M _ (u · i) := fun i => (sp _).2 ⟨Pi.single i 1, fun y _ => (single_one_dotProduct i _).symm⟩
  have hDim := E.dim M _ _ _ M0 hSpanSingle hLinIndep
  have hBLeAux := hConstZero.trans hAuxB
  have hCastLeV : ∀ {a : ℕ}, a ≤ Z → (a : ℝ) ≤ V := fun h => (Nat.cast_le.2 h).trans hZLeV
  have hOneLeV : 1 ≤ V := Nat.cast_one.symm.trans_le (hCastLeV (by omega))
  have hCastLeVSq : ((w * (domainComplexDimension D + 1) + 1 : ℕ) : ℝ) ≤ V * V + 1 := (Nat.cast_le.2 mZ).trans (by push_cast; gcongr)
  have hCastLeVCube : ((w * (w * (domainComplexDimension D + 1) + 1) : ℕ) : ℝ) ≤ V * (V * V + 1) := (Nat.cast_le.2 hMulLe).trans (by push_cast; gcongr)
  have hRLe : (r' : ℝ) ≤ V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n := (Nat.cast_le.2 hDim).trans (by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
    exact mul_le_mul (mul_le_mul (hCastLeV (by omega)) ((pow_le_pow_left₀ (by positivity) (hCastLeV (by omega)) _).trans (pow_le_pow_right₀ hOneLeV
      (Nat.pow_le_pow_left hDown 2))) (by positivity) hBLeAux) ((pow_le_pow_left₀ (by positivity) (add_le_add hCastLeVCube le_rfl) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) en)) (by positivity) (by positivity))
  have p1 : 0 ≤ V * (V * (V * b1 (n + 2) V + V)) := by unfold b1; positivity
  have p2 : B ≤ (V * V + 1) * V := hAuxB.trans (le_mul_of_one_le_left hBLeAux (le_add_of_nonneg_left (by positivity)))
  have L : ∀ (κ : Type) [Fintype κ] (h g : Vec2 D.n ℝ → κ → ℂ) (k' : ℕ), (Fintype.card κ : ℝ) ≤ V ^ (n + 1) →
      w * (w * (domainComplexDimension D + 1) + 1) + w * k' ≤ Q → (∀ j, BoundedWeightedSection M w k' S t (g · j) (cubicTagBound n V) ∧ D.IsAutomorphicForm M (w * (w * (domainComplexDimension D + 1) + 1)) (h · j)) →
      (∀ y ∈ D.X, ∃ i, h y i ≠ 0 ∧ ∀ l, g y l * h y i = g y i * h y l) → (∃ y ∈ D.X, ∃ i, g y i ≠ 0) → ∃ lam : ℂ, lam ≠ 0 ∧
        ∀ y ∈ S, ∀ s : ℂ, (∀ i, IsBoundedAlgebraic B (s * u y i)) → ∀ j, IsBoundedAlgebraic ((Δ + B + 2) ^ c) (s * (lam * h y j)) := fun κ _ h g k' a1 a2 a3 hIterAckFour ⟨y, hy, i, hYI⟩ => by
    have e := (Fintype.equivFin κ).symm
    obtain ⟨lam, a, hLamSpec, l1, hRoutingLower⟩ := li D r M w z Δ hDown hDelta E _ r' _ u (fun y j => h y (e j)) (fun y j => g y (e j)) (w * k') S _ (hNonneg V hBLeAux)
      ⟨hFormulaEq.1, fun k l => hFormulaEq.2 k (l.trans a2)⟩ hSpanSingle hLinIndep (fun j => ⟨(a3 _).1.1, (sp _).1 (a3 _).2⟩) (fun y hy => by
        obtain ⟨i, b1, hISpec⟩ := hIterAckFour y hy
        obtain ⟨i, rfl⟩ := e.surjective i
        exact ne_zero_and_exists_smul_of_proportional (i := i) b1 fun l => hISpec _) ⟨y, hy, fun o => hYI ((congrArg _ (e.apply_symm_apply i)).symm.trans (congrFun o _))⟩
      fun y m => ⟨(hS y m).2.imp_right (Exists.imp fun s => And.imp_right fun k i => W.CramerKernelSpan.mono (k i) (p2.trans (le_add_of_nonneg_left p1))),
        fun o => ⟨o, _, pow_ne_zero k' (t0 y m), fun j => (a3 _).1.2 y m⟩⟩
    refine ⟨lam, hLamSpec, fun y m s hs j => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [hRoutingLower y (hFormulaEq.1 m) j, ← smul_eq_mul, ← dotProduct_smul]
    have := hNonneg V hBLeAux
    have := hCastLeV (a := Δ) (by omega)
    exact W.CramerKernelSpan.mono (isBoundedAlgebraic_dotProduct (l1 j) (u := s • u y) hs) (le_trans (add_le_add hRLe (add_le_add (by gcongr) hAuxB))
      ((le_add_of_nonneg_right (by positivity)).trans hV))
  have hExistsNonzero : ∀ y ∈ D.X, ∃ i, z y i ≠ 0 := fun y hy => Function.ne_iff.1 fun o => let ⟨J, hIndexJ⟩ := E.theta_tangent_eq_zero_of_proportional β hβ y hy
    hIndexJ (det_eq_zero_of_column_eq_zero 0 fun j => congrFun o (J j))
  have hPowSpan : ∀ i, D.IsAutomorphicForm M (w * (w * (domainComplexDimension D + 1) + 1)) fun y => z y i ^ (w * (domainComplexDimension D + 1) + 1) := fun i => by
    rw [mul_comm w]; exact homogeneous_pow3 (E.coordForm i) _
  obtain ⟨l₁, n₁, h₁⟩ := L (Fin r) (fun y i => z y i ^ (w * (domainComplexDimension D + 1) + 1)) (fun y i => z y i ^ (w * (domainComplexDimension D + 1) + 1)) (w * (domainComplexDimension D + 1) + 1)
    (by rw [Fintype.card_fin]; exact (hCastLeV rZ).trans (le_self_pow₀ hOneLeV n.succ_ne_zero)) (by omega) (fun i => ⟨⟨hPowSpan i, fun y m => by
      rw [← mul_pow]
      exact W.CramerKernelSpan.mono (W.CramerKernelSpan.pow (ht y m i) _) ((mul_le_mul hCastLeVSq hAuxB hConstZero (by positivity)).trans (le_add_of_nonneg_left p1))⟩, hPowSpan i⟩)
    (fun y hy => (hExistsNonzero y hy).imp fun i o => ⟨pow_ne_zero _ o, fun l => mul_comm _ _⟩) ⟨x, hx, (hExistsNonzero x hx).imp fun i o => pow_ne_zero _ o⟩
  obtain ⟨l₂, n₂, h₂⟩ := L (Fin (domainComplexDimension D + 1) → Fin r) (fun y J => directionalJetDet D β (fun x => z x ∘ J) y ^ w) (fun y J => G J y ^ w) (w * d) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) (hCastLeV rZ) _).trans (pow_le_pow_right₀ hOneLeV (by omega))) (by omega)
    (fun J => ⟨((g1 J).pow w).mono ((mul_le_mul_of_nonneg_right (hCastLeV hWLeZ) (by unfold b1; positivity)).trans
      (le_add_of_nonneg_right (by positivity))), homogeneous_pow3 (hPr J) w⟩)
    (fun y hy => (E.theta_tangent_eq_zero_of_proportional β hβ y hy).imp fun J o => ⟨pow_ne_zero _ o, fun J' => by rw [← mul_pow, ← mul_pow, hGSpec J' J y hy]⟩)
    ⟨x, hx, I, pow_ne_zero _ g2⟩
  refine ⟨l₂ / l₁, hβ, div_ne_zero n₂ n₁, S, hFormulaEq, fun y m => ?_⟩
  obtain ⟨-, s, s0, hs⟩ := (hS y m).2
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (s * l₁) m0
  refine ⟨l, fun o => mul_ne_zero s0 n₁ (by rw [← hl, o, zero_pow m0.ne']), fun i => exists_root_of_pow_eq m0 (by positivity) ?_, fun J => ?_⟩
  · rw [mul_pow, hl, mul_assoc]
    exact h₁ y m s hs i
  · rw [hl, mul_assoc, ← mul_assoc l₁, mul_div_cancel₀ _ n₁]
    exact h₂ y m s hs J

end PureShimura2.ModelValuationsAndHeights.RationalPeriodMap
