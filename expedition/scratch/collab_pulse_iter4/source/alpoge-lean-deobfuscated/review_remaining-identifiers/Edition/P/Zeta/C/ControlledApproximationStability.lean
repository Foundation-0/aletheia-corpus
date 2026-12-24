/- Reading edition
Shows that controlled approximation of graded families is preserved by pullback, addition,
scaling, reweighting, pushing forward, modulus changes, truncated normalization and
stacking with quadratic error combination.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
import P.ZeroEstimates.L.LinearFormJetHeightBounds
import P.ZeroEstimates.I.IndependentBoxSumIdentities
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConstructionsAndMaps
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem ControlledApprox.comap2 {f : Γ' → Γ} (hf : isBalancedMap f) {y y' : StructuralData w Γ} {e : ℝ} (h : ControlledApprox y y' e) :
    ControlledApprox (comap2 f hf y) (comap2 f hf y') e := by
  intro X hX
  exact h _ (nondegenerate_comp_balanced hf X hX)

theorem ControlledApprox.add {y y' z z' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e) (h' : ControlledApprox z z' e') :
    ControlledApprox (add y z) (add y' z') (e + e') := by
  intro X hX
  show dist (y.Y X ⊞₂ z.Y X) (y'.Y X ⊞₂ z'.Y X) ≤ e + e'
  exact (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem ControlledApprox.smul (c : ℝ≥0) {y y' : StructuralData w Γ} {e : ℝ} (h : ControlledApprox y y' e) :
    ControlledApprox (y.smul c) (y'.smul c) (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [AuxiliaryTheory.MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

theorem ControlledApprox.reweight (ρ : ℝ≥0) (φ : Γ → Θ) {y y' : StructuralData w Γ} {e : ℝ} (h : ControlledApprox y y' e) :
    ControlledApprox (reweight ρ φ y) (reweight ρ φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o))
    (y'.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)) ≤ e
  refine (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

theorem ControlledApprox.push [Nonempty Φ] {y y' : StructuralData w (Γ × Φ)} {e : ℝ} (h : ControlledApprox y y' e) : ControlledApprox (push y) (push y') e := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep Φ hX.1
  have hex : ∃ U : SampleDomain → Φ, Uniform2 (pair2 X U) := ⟨U, nondegenerate_pair_iff.2 ⟨hX, hU, hind.symm⟩⟩
  show dist (pushY y X) (pushY y' X) ≤ e
  simp only [pushY, dif_pos hex]
  exact (TowerApproximation.dist_proj_le2 X _ _).trans (h _ hex.choose_spec)

theorem ControlledApprox.cutOutInWeight (θ : ℝ≥0) {y y' : StructuralData w Γ} {e : ℝ} (h : ControlledApprox y y' e) :
    ControlledApprox (cutOutInWeight θ y) (cutOutInWeight θ y') e := by
  intro X hX
  exact (AuxiliaryTheory.PrimeCoordinates.dist_weight_cut_le ((y.fix X hX).fixed_by_finite_coord_stabilizer hX.1) ((y'.fix X hX).fixed_by_finite_coord_stabilizer hX.1) θ).trans (h X hX)

theorem ControlledApprox.doubleReweightAndCut (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → Φ) {y y' : StructuralData w Γ} {e : ℝ} (h : ControlledApprox y y' e) :
    ControlledApprox (doubleReweightAndCut ρ φ ψ y) (doubleReweightAndCut ρ φ ψ y') e :=
  ControlledApprox.cutOutInWeight ρ (ControlledApprox.reweight ρ ψ (ControlledApprox.reweight ρ φ h))

end One

section PrimeParameters3

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem isBalanced_combine_left {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    isBalancedMap fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => liftAdd a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // liftAdd a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [liftAdd]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [liftAdd] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

private theorem isBalanced_combine_right {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    isBalancedMap fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => liftAdd a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // liftAdd a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [liftAdd]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [liftAdd] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem controlledApprox_liftModulus (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : StructuralData w (∀ α, ZMod (q α))}
    {e : ℝ} (h : ControlledApprox y y' e) : ControlledApprox (liftModulusFamily θ q' y) (liftModulusFamily θ q' y') e := by
  intro V hV
  have hu : Uniform2 fun o => liftAdd (V o).1 (V o).2 := hV.comp isBalanced_combine_left
  show dist (y.Y (fun o => liftAdd (V o).1 (V o).2) ⊞₂ θ • partitionValue w.A.toEquivariantModel fun o => (V o).2)
    (y'.Y (fun o => liftAdd (V o).1 (V o).2) ⊞₂ θ • partitionValue w.A.toEquivariantModel fun o => (V o).2) ≤ e
  refine (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

private theorem controlledApprox_projectModulus (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : StructuralData w (∀ α, ZMod (q α))}
    {e : ℝ} (h : ControlledApprox y y' e) : ControlledApprox (swapLiftModulusFamily ρ q' y) (swapLiftModulusFamily ρ q' y') e := by
  intro V hV
  have hu : Uniform2 fun o => liftAdd (V o).2 (V o).1 := hV.comp isBalanced_combine_right
  show dist (y.Y (fun o => liftAdd (V o).2 (V o).1) ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => (V o).2)
    (y'.Y (fun o => liftAdd (V o).2 (V o).1) ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => (V o).2) ≤ e
  refine (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

theorem ControlledApprox.changeModulus (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : StructuralData w (∀ α, ZMod (q α))} {e : ℝ}
    (h : ControlledApprox y y' e) : ControlledApprox (changeModulus θ q' y) (changeModulus θ q' y') e :=
  ControlledApprox.push (ControlledApprox.doubleReweightAndCut 2 Prod.fst Prod.snd (controlledApprox_liftModulus θ q' h))

theorem ControlledApprox.restrict2 (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : StructuralData w (∀ α, ZMod (q α))}
    {e : ℝ} (h : ControlledApprox y y' e) : ControlledApprox (restrict2 ρ q' y) (restrict2 ρ q' y') e :=
  ControlledApprox.push (controlledApprox_projectModulus ρ q' h)

end PrimeParameters3

section SaturatedFiltration

variable {Γ : Type} [Fintype Γ] {k : ℕ}

private theorem dist_normalizeTrunc_smul_le (y y' : w.A.M.F) (t : ℝ≥0) (R : ℕ) :
    dist (LocalModels.normalizeTrunc R (t • y)) (LocalModels.normalizeTrunc R (t • y')) ≤ t * dist y y' + 2 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hDistNormalizeTruncLeOne : ∀ u : w.A.M.F, dist (u.truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R u) ≤ 1 := by
    intro u
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos (u.truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c : dist ((t • y).truncate2 (R : ℝ≥0)) ((t • y').truncate2 (R : ℝ≥0)) ≤ t * dist y y' := by
    have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul (t • y) (t • y')
    simp only [NNReal.coe_one, one_mul] at h
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul] at h
    exact h
  have h4 := dist_triangle4 (LocalModels.normalizeTrunc R (t • y)) ((t • y).truncate2 (R : ℝ≥0)) ((t • y').truncate2 (R : ℝ≥0))
    (LocalModels.normalizeTrunc R (t • y'))
  linarith [dist_comm (LocalModels.normalizeTrunc R (t • y)) ((t • y).truncate2 (R : ℝ≥0)), hDistNormalizeTruncLeOne (t • y), hDistNormalizeTruncLeOne (t • y')]

theorem ControlledApprox.averagedStructuralData {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z z' : Fin k → StructuralData w Γ} {e : ℝ} (h : ∀ v, ControlledApprox (z v) (z' v) e) :
    ControlledApprox (averagedStructuralData hν pt t R z) (averagedStructuralData hν pt t R z') (e + 2 / t) := by
  classical
  intro X hX
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hTRealPos : (0 : ℝ) < t := by exact_mod_cast ht
  have hkCastPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hKMulTPos : (0 : ℝ) < k * t := mul_pos hkCastPos hTRealPos
  have hTruncDistLe : ∀ v, dist (LocalModels.normalizeTrunc R (t • (z v).Y X)) (LocalModels.normalizeTrunc R (t • (z' v).Y X)) ≤ t * e + 2 :=
    fun v => (dist_normalizeTrunc_smul_le _ _ t R).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (h v X hX) t.2) 2)
  obtain ⟨hg, -⟩ := hCoeffBound15
  have hPtNeZero : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = truncatedChartData hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = truncatedChartData hν t R z' X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have hDZEq : ∀ v, D.z v = LocalModels.normalizeTrunc R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have hDPrimeZEq : ∀ v, D'.z v = LocalModels.normalizeTrunc R (t • (z' v).Y X) := fun v => by rw [hD']; rfl
  have hGradedEstimate := LocalModels.dist_supportFiltration_eval_le D D' hgg _ hPtNeZero
  have hSumDistLe : ∑ v, dist (D.z v) (D'.z v) ≤ k * (t * e + 2) := by
    calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * e + 2) :=
          Finset.sum_le_sum fun v _ => by rw [hDZEq, hDPrimeZEq]; exact hTruncDistLe v
      _ = k * (t * e + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hFiberComparison := Filtration2.dist_truncation_le hm (D.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (families2 : Fin k → StructuralData w Γ) (datum4 : LocalModels.Data2 w.A.M k), datum4 = truncatedChartData hν t R families2 X →
      (TransferCertificate.averagedStructuralData hν pt t R families2).Y X = ((k : ℝ≥0) * t)⁻¹ • (datum4.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2 := by
    intro families2 datum4 hx
    rw [hx]
    rfl
  rw [hY z D hD, hY z' D' hD', AuxiliaryTheory.MetricCone.dist_smul_smul]
  have hInvKMulTCoe : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) = e + 2 / t := by
    field_simp
  rw [hInvKMulTCoe]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) :=
        mul_le_mul_of_nonneg_left (hFiberComparison.trans (hGradedEstimate.trans hSumDistLe)) (inv_nonneg.mpr hKMulTPos.le)
    _ = e + 2 / t := h5

end SaturatedFiltration

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

theorem ControlledApprox.stack {F F' : ∀ α, StructuralData w (Γ α)} {e : σ → ℝ} (h : ∀ α, ControlledApprox (F α) (F' α) (e α)) :
    ControlledApprox (StructuralData.stack F) (StructuralData.stack F') (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have hNondegenerateIndep : (∀ α, Uniform2 fun o => X o α) ∧ mutuallyIndep fun α o => X o α :=
    (nondegenerate_family_iff (E := fun α o => X o α)).mp hX
  have hsq := ZeroEstimates.dist_finset_box_sum_sq_eq_sum_of_indep w.A hNondegenerateIndep.2 (fun α => (F α).Y fun o => X o α) (fun α => (F' α).Y fun o => X o α)
    (fun α => ⟨(F α).fix _ (hNondegenerateIndep.1 α), (F α).mean _ (hNondegenerateIndep.1 α)⟩)
    (fun α => ⟨(F' α).fix _ (hNondegenerateIndep.1 α), (F' α).mean _ (hNondegenerateIndep.1 α)⟩)
  show dist (coneSum Finset.univ fun α => (F α).Y fun o => X o α)
    (coneSum Finset.univ fun α => (F' α).Y fun o => X o α) ≤ Real.sqrt (∑ α, e α ^ 2)
  calc dist (coneSum Finset.univ fun α => (F α).Y fun o => X o α)
        (coneSum Finset.univ fun α => (F' α).Y fun o => X o α)
      = Real.sqrt (dist (coneSum Finset.univ fun α => (F α).Y fun o => X o α)
          (coneSum Finset.univ fun α => (F' α).Y fun o => X o α) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ = Real.sqrt (∑ α, dist ((F α).Y fun o => X o α) ((F' α).Y fun o => X o α) ^ 2) := by rw [hsq]
    _ ≤ Real.sqrt (∑ α, e α ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (h α _ (hNondegenerateIndep.1 α)) 2)

end Pi

end TransferCertificate

end ZetaTheory
