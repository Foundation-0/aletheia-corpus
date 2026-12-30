import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.FiltrationSteps.Laws
import AbcConjecture.NumberFields.LiouvilleRule.FrameBasic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep wtN AdmissibleWeights)
open AbcNumberFields.G (Blk BlockVariableName)

variable {ι : Type} [Finite ι] [DecidableEq ι]

private theorem quarter_le_gram_wt {n : ℕ} {dep : ι → ℕ} (hdep : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : Blk dep → ℝ≥0) (β : Blk dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * gram (BlockVariableName dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * gram (BlockVariableName dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ gram (BlockVariableName dep) n κ x y := by
      unfold gram
      split_ifs <;> positivity
    positivity
  have hj : G.Blk.j β < n := G.j_lt hdep β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * gram (BlockVariableName dep) n κ x y * G.wt dep s t y := by
    intro b u hu hub
    set x₀ : BlockVariableName dep × Fin n := ((β, b), ⟨G.Blk.j β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, hub]
    have hg : gram (BlockVariableName dep) n κ x₀ x₀ = ((G.Blk.j β : ℕ) + 1) * κ := by
      simp [gram, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.Blk.j β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.Blk.j β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.Blk.j β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.Blk.j β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * gram (BlockVariableName dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * gram (BlockVariableName dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            gram (BlockVariableName dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

private theorem d1_step_le_abs {L : Type*} [RkLat L] (w : Fil L) (x x' : ℝ) :
    ValLat.d1 (w.step x) (w.step x') ≤ |ValLat.val (w.step x) - ValLat.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [ValLat.d1_comm, ValLat.d1_of_le (w.anti h)]
    exact le_abs_self _
  · rw [ValLat.d1_of_le (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem trackStepOf : TrackStepOf := by
  intro mostK _ _ mildK A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hNT, hNV, hNS, -⟩ := AbcNumberFields.E.Steps.oneIndexStepLaws_holds
  obtain ⟨hMild, hRep⟩ := hy
  obtain ⟨hWd, hdeg⟩ := (mildK K hK).step c y l hMild
  have hlam := hK.lam_pos
  refine ⟨hWd, ?_, ?_⟩
  · have h100 : (100 : ℝ) ≤ K.D₀ := by
      have := hK.mul_pow_le (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.J_ge.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (mostK K.S).mono hRep (by push_cast; nlinarith [hK.mu_nonneg]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have hE' : HatAt ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E hE'
  have hU : Unif (fun ω α => E α ω) := hE.1
  have hJ := (K.S.cont P hP).jets
  set w := K.S.pt (frW K dep z) (G.wt dep s t) P E with hwdef
  have hsm : K.S.pt (frW K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    hJ.smul E _ _ _ hU hF
  have hNpos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with hy'def
  have hd : dist (A.reduceFiltration₂ P y') w ≤ K.er 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ hNpos.ne' w).symm
    rw [hy'def, Host.reduceFiltration_smul, hw', ← hsm, HCone.dist_smul]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.reduceFiltration₂ P y) (K.S.pt (frW K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.er 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.er 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.law = ProbabilityTheory.gaussianReal 0 (nrm w ^ 2).toNNReal :=
    hJ.normal E _ _ hU hF
  set v : ℝ≥0 := (nrm w ^ 2).toNNReal with hvdef
  have hv : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have hgram : nrm w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * gram (BlockVariableName dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← HCone.coneInner_self]
      exact hJ.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := quarter_le_gram_wt (fun l => (hS.depth_pos_and_le l).2) K.S.κ K.S.κ_nonneg s t β hβ
    rw [hvdef, Real.coe_toNNReal _ (sq_nonneg _), hgram]
    obtain ⟨k1, -⟩ := hK.kap
    linarith
  have hv0 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hv
  have hvpos : 0 < v := by exact_mod_cast hv0
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul hv0.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have hsq' : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul hv0.le]
    exact hsq
  have hstep : y'.step ((l : ℝ) / N) = y.step l := by
    rw [hy'def, Fil.smul_step (inv_ne_zero hNpos.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.geomScale_pos 35
  have hR := hNS _ (A.reduceFiltration₂ P y') w v (K.er 52) (K.er 35) ((l : ℝ) / N) hvpos hr hnorm hd
  rw [Host.reduceFiltration_step, hstep] at hR
  have hshift : ValLat.d1 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (d1_step_le_abs w _ _).trans ?_
    rw [hNV _ w v hvpos hnorm, hNV _ w v hvpos hnorm]
    refine (hNT _ _ _ (Real.sqrt_pos.2 hv0)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hlam]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl hlam.le]
  have hratio : K.er 52 / K.er 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.pow_pos' 17).ne',
      ← hK.pow_mul_geomScale (a := 17) (i := 35) (j := 52) rfl]
    ring
  have hsq2 : 2 * (K.er 52 / K.er 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [hratio, div_pow, one_pow, ← pow_mul]
    ring
  have hrad : 2 * K.er 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq') (hK.pow_pos' 35)]
    have h1 := hK.pow_mul_geomScale (a := 35) (i := 0) (j := 35) rfl
    rw [Ctx.Nums.geomScale_zero] at h1
    linarith
  have hsmall : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.pow_pos' 32
    have e34 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have e35 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have hQ2 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.Q_ge' hK.Q_ge' (by norm_num) hK.Q_pos.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have hQ3 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul hQ2 hK.Q_ge' (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [e34, e35, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ2
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ3
    linarith
  change ValLat.d1 (A.red P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc ValLat.d1 (A.red P (y.step l)) (w.step b)
      ≤ ValLat.d1 (A.red P (y.step l)) (w.step ((l : ℝ) / N)) +
          ValLat.d1 (w.step ((l : ℝ) / N)) (w.step b) :=
        ValLat.d1_triangle _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
