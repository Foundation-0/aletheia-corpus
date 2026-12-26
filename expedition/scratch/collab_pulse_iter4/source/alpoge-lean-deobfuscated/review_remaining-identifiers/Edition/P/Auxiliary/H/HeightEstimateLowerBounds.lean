/- Reading edition
Builds local approximation data with small error bounds and combines them to show the log
balanced word count and Gram pairings against weighted families are bounded above by the
height function D.
-/

module
public import P.Auxiliary.C.ChainStepDistanceEstimates
public import P.Auxiliary.A.AdmissiblePathPairAsymptotics
import P.Auxiliary.C.CoprimeBlockFixedPointApproximation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels

private theorem exists_secondErrorBound_small (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ secondErrorBound n r ≤ 1 ∧ c * secondErrorBound n r ≤ ε := by
  have hc : Tendsto (fun r => c * secondErrorBound n r) atTop (𝓝 0) := by
    simpa using (tendsto_family_error_zero n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendsto_family_error_zero n).eventually (ge_mem_nhds one_pos)).and
    (hc.eventually (ge_mem_nhds hε)))).exists

private theorem exists_small_param (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have c₁ : Continuous fun v : ℝ => v * M := continuous_id.mul continuous_const
  have c₂ : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) := c₁.tendsto' 0 0 (zero_mul M)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    c₂.tendsto' 0 0 (by rw [Real.zero_rpow (by norm_num), mul_zero])
  obtain ⟨v, hWitness, h₁, h₂⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (((h₁.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)).and
      ((h₂.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)))).exists
  exact ⟨v, hWitness, h₁, h₂⟩

private theorem rpow_three_quarters_le {m v T : ℝ} (hm : 0 ≤ m) (hWitness : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : m ^ (3 / 4 : ℝ) * v = (m * v) ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow hm hWitness.le, mul_assoc, ← Real.rpow_add hWitness]
    norm_num
  rw [split]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg hm hWitness.le) h (by norm_num))
    (Real.rpow_nonneg hWitness.le _)

namespace HeightEstimateModel
variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)
set_option linter.unusedVariables false in
theorem exists_local_approx (hn : 0 < R.n) (d : Datum3 R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.ExpBounded (constantLift N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toHeightModel.LocalPointData, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.heightFunctional d x - ε * norm2 x ≤ τ.weightedBusemannSlopeSum x := by
  set S := ∑ k, norm2 (ExpBounds.logDeriv2 W d k)
  set T := ∑ k, d.t k
  set q := √W.toHeightModel.topGram
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hT : 0 ≤ T := Finset.sum_nonneg fun k _ => (d.t_pos k).le
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨T * (S + q), fun N hN hNCond ε hε => ?_⟩
  obtain ⟨r, hr, hr1, hrε⟩ := exists_secondErrorBound_small R.n (T * q) (half_pos hε)
  obtain ⟨v, hWitness, hvSmall, hvBound⟩ := exists_small_param S (5 * (S + q) * T ^ (3 / 4 : ℝ)) (half_pos hε)
  obtain ⟨τ, hcop, hm, hApprox, hBlockBound⟩ := ExpBounds.exists_local_data_approx_blocks W d hN hNCond hr hWitness
  have he : 0 ≤ secondErrorBound R.n r := by unfold secondErrorBound; positivity
  have hMulNonneg : 0 ≤ (τ.m : ℝ) * v := mul_nonneg (Nat.cast_nonneg _) hWitness.le
  have hSumLe : S + secondErrorBound R.n r * q ≤ S + q := by nlinarith
  refine ⟨τ, fun k => Eventually.of_forall (hcop k), ?_, ?_, fun x => ?_⟩
  · calc τ.bound = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (S + secondErrorBound R.n r * q) := by
          rw [HeightModel.LocalPointData.bound, hApprox]; ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (S + q) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (rpow_three_quarters_le (Nat.cast_nonneg _) hWitness hm) (by norm_num))
            hSumLe (add_nonneg hS (mul_nonneg he hq)) ?_
          exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hT _) (Real.rpow_nonneg hWitness.le _))
      _ = 5 * (S + q) * T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by ring
      _ ≤ ε := by linarith
  · calc (τ.m : ℝ) * τ.𝔞 = ((τ.m : ℝ) * v) * (S + secondErrorBound R.n r * q) := by rw [hApprox]; ring
      _ ≤ T * (S + q) := mul_le_mul hm hSumLe (add_nonneg hS (mul_nonneg he hq)) hT
  · have small : v * S + T * (secondErrorBound R.n r * q) ≤ ε := by
      have : T * (secondErrorBound R.n r * q) = T * q * secondErrorBound R.n r := by ring
      linarith
    have := mul_le_mul_of_nonneg_right small (dist_nonneg : 0 ≤ norm2 x)
    linarith [hBlockBound x]

theorem weightedInner_le_height (hn : 0 < R.n) (d : Datum3 R) (x : W.X) : W.heightFunctional d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.exists_local_approx hn d
  have one : R.ExpBounded (constantLift fun _ => 1) := by
    have e : constantLift (fun _ => 1) = fun _ => (1 : ℤ) := funext fun _ => Nat.cast_one
    rw [e]
    exact GrowthScale.exponential_bound_const 1
  have hx : 0 ≤ norm2 x := dist_nonneg
  have hApproxEps : ∀ ε > 0, W.heightFunctional d x ≤ W.D x + 2 * ε * norm2 x := fun ε hε => by
    obtain ⟨τ, -, hb, -, hg⟩ := hC _ one (fun _ => one_pos) ε hε
    have := mul_le_mul_of_nonneg_right hb hx
    linarith [W.bound3 τ x, hg x]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hpos : 0 < 2 * norm2 x + 1 := by linarith
  have h := hApproxEps (δ / (2 * norm2 x + 1)) (div_pos hδ hpos)
  have : 2 * (δ / (2 * norm2 x + 1)) * norm2 x ≤ δ := by
    rw [show 2 * (δ / (2 * norm2 x + 1)) * norm2 x = δ * (2 * norm2 x) / (2 * norm2 x + 1) by ring,
      div_le_iff₀ hpos]
    nlinarith
  linarith

theorem sum_weighted_inner_le_height (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.BoxLaw (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.budget (z α)) (hu : R.UniformResiduesBelowDepth Z t) (x : W.X) :
    ∑ α, t α * pairing2 x (W.toHeightModel.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let d : Datum3 R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, matrixBlock := id, Z := fun α => Z α.1, z := fun α => z α.1,
      t := fun α => t α.1, t_pos := fun α => α.2,
      card := fun k => (Finset.card_le_one.2 fun a ha b hb => by simp_all).trans (by norm_num)
      hCoordFamily := fun k => by
        have hDataZ : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
        have hz : (fun α : {a : {α // 0 < t α} // id a = k} => z α.1.1) = fun _ => z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => z a.1) α.2
        show R.JointBoxLaw (fun α : {a // id a = k} => Z α.1.1) fun α => z α.1.1
        rw [hDataZ, hz]
        exact (h k.1).comp ⟨fun _ => (), fun a b _ => Subtype.ext (a.2.trans b.2.symm)⟩
      lowerLt := fun α => α.2.trans_le (ht α.1).2
      exists_uniform_multiplier_of_lifts := fun Q hQ hMemAll =>
        hu.comp (fun α i => (h α).1 () i) (Function.Embedding.subtype _) Q hQ (fun k => (hMemAll k).1)
          fun k => Or.inr (hMemAll k).2 }
  have block : ∀ k : {α // 0 < t α},
      W.K (fun α : {a // id a = k} => Z α.1.1) (fun p => top R.n 1 p.2) = W.toHeightModel.ζ 1 (Z k.1) := by
    intro k
    have hDataZ : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
      funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
    let e : {a : {α // 0 < t α} // id a = k} ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => ⟨k, rfl⟩, left_inv := fun a => Subtype.ext a.2.symm,
        right_inv := fun _ => rfl }
    rw [hDataZ]
    exact W.toHeightModel.combination_reindex_equiv (HeightModel.StructuralData.of_joint_box_law (h k.1)) e fun p => top R.n 1 p.2
  have lam : W.heightFunctional d x = ∑ α, t α * pairing2 x (W.toHeightModel.ζ 1 (Z α)) := by
    rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hNeZero =>
      lt_of_le_of_ne (ht α).1 fun h0 => hNeZero (by rw [← h0, zero_mul]),
      Finset.sum_subtype (p := fun α => 0 < t α) _ (fun α => by simp)]
    exact Finset.sum_congr rfl fun k _ => by rw [← block k]
  exact lam ▸ W.weightedInner_le_height hn d x

theorem height_combination_eq_sum (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, mass2 R.n W.κ (fun j => w (α, j)) * R.budget (z α) := by
  refine le_antisymm (W.toHeightModel.height_combination_le_sum h.coordinate2 (HeightModel.StructuralData.of_joint_box_law h).2 w) ?_
  have low := W.sum_weighted_inner_le_height hn h.coordinate2 (fun α => ⟨(h.2.1 α).budget_mem_Ico.1, le_rfl⟩) h.modular_uniform_below_budget (W.K Z w)
  calc ∑ α, mass2 R.n W.κ (fun j => w (α, j)) * R.budget (z α)
      = ∑ α, R.budget (z α) * pairing2 (W.K Z w) (W.toHeightModel.ζ 1 (Z α)) := Finset.sum_congr rfl fun α _ => by
        rw [W.toHeightModel.gram_combination_zeta_eq_mass (HeightModel.StructuralData.of_joint_box_law h), mul_comm]
    _ ≤ _ := low

theorem flat_univ_of_depth_pos (hn : 0 < R.n) {𝔭 : Place2} (h : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) : W.toHeightModel.DefectFreeFamilies 𝔭 Set.univ := by
  intro σ _ Z z hc _
  have hF := HeightModel.StructuralData.of_joint_box_law hc
  refine W.toHeightModel.isFlat_of_additive_height h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ s
  rw [← W.toHeightModel.combination_smul hF, ← W.toHeightModel.combination_add hF, W.height_combination_eq_sum hn hc, W.height_combination_eq_sum hn hc,
    W.height_combination_eq_sum hn hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [mass2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, add_mul,
    Finset.sum_add_distrib]
end HeightEstimateModel

end AuxiliaryTheory.GrowthScaleModels
