/- Reading edition
Establishes invariance, cancellation and additivity properties of the support fibre limit,
using monotone bounded reparametrizations such as floors, scalings and clamps of
filtration steps.
-/

module
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
public import P.Auxiliary.I.IndependentSystemsGenericFiberAdditivity
import P.PrimeCoordinates.S.ScalarActionLimitHelpers

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels LimitEstimates
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → TriBits M) (s : OnePoint K)

omit [Infinite K] in
private theorem coe_prime_pow_pos (f : ℕ) : (0 : ℝ) < ((p : ℝ≥0) ^ f : ℝ≥0) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 (prime_pow_nnreal_ne_zero p f))

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] in
private theorem pow_add_smul_eq_natCast_smul (f : ℕ) (x : TriBits M) :
    (p : ℝ≥0) ^ (f + f) • x = ((p ^ f : ℕ) : ℝ≥0) • ((p : ℝ≥0) ^ f • x) := by
  rw [smul_smul]
  congr 1
  push_cast
  ring

theorem norm_support_fiber_le_of_map {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (s') :
    norm2 (supportFiberLimit p N z s) ≤ norm2 (supportFiberLimit p N (fun v => d.toFiltration3 (z v)) s') := by
  have key : ∀ f, norm2 (supportFiberLimit p N (fun v => component2 p f (z v)) s) ≤
      norm2 (supportFiberLimit p N (fun v => d.toFiltration3 (component2 p f (z v))) s') := by
    intro f
    obtain ⟨D, hD⟩ := exists_shiftedStep_representation p N f z
    obtain ⟨D', hD'⟩ := exists_rep_of_scaled_integer_steps p N f (y := fun v => d.toFiltration3 (component2 p f (z v))) fun v _ =>
      ⟨p ^ f * f, by rw [← d.transfer_smul]; exact LimitEstimates.is_integer_step_to_filtration d (isIntegerStep_smul_shiftedStep p f (z v))⟩
    have h := norm_support_genericFiber_le_of_map d D D' (hD'.g.trans hD.g.symm)
        (fun v => by rw [hD'.z, hD.z, d.transfer_smul])
      _ _ (pointToModel_ne_zero (invFrobeniusPow p f s)) (pointToModel_ne_zero (invFrobeniusPow p f s'))
    rw [hD.fib, hD'.fib, normOf_smul, normOf_smul] at h
    exact le_of_mul_le_mul_left h (coe_prime_pow_pos p f)
  have cn : Continuous (norm2 : TriBits M → ℝ) := continuous_id.dist continuous_const
  have hNormFromZeroContinuous : Continuous (norm2 : TriBits M' → ℝ) := continuous_id.dist continuous_const
  have lo := (cn.tendsto _).comp (tendsto_shiftedStep_support_fiber p N z s)
  have hi := (hNormFromZeroContinuous.tendsto _).comp (tendsto_supportFiberLimit2 p N (y := fun f v => d.toFiltration3 (component2 p f (z v)))
    (fun v _ => (d.lipschitz_one_transfer.continuous.tendsto _).comp (tendsto_rescaled_truncation p (z v))) s')
  exact le_of_tendsto_of_tendsto' lo hi key

theorem support_fiber_cancels_on_steps {n n' : TriBits M} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) :
    Filtration2.CancelsOnSteps n n' (supportFiberLimit p N z s) := fun a =>
  supportFiberLimit_step_mem p N (𝒟 := {S | Filtration2.IsCellSplit n n' S}) hn.compatible_elements_closed.2.1 hn.compatible_elements_closed.1
    hn.compatible_elements_closed.2.2.2.2 (fun D hD q hq b =>
        cancelsOnSteps_support_genericFiber n n' hn D (fun v => hD v) q hq b) hk s a

omit [Infinite K] in
private theorem comp_step_eq_of_threshold {φ : ℝ → ℝ} (h : Filtration2.MonotoneWithLinearGrowth φ) (x : TriBits M) {a c : ℝ}
    (hc : ∀ b, a ≤ φ b ↔ c ≤ b) :
    (Filtration2.comp φ h x).step a = x.step c := by
  rw [Filtration2.step_comp]
  exact le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb))
      (le_iSup₂_of_le c ((hc c).2 le_rfl) le_rfl)

private theorem frobeniusData_neg_comp_neg {φ : ℝ → ℝ} (h : Filtration2.MonotoneWithLinearGrowth φ) : Filtration2.MonotoneWithLinearGrowth fun a => -φ (-a) :=
  ⟨fun _ _ hab => neg_le_neg (h.mono (neg_le_neg hab)), h.linear_growth.imp fun _ hC a =>
      by simpa using hC (-a)⟩

private theorem frobeniusData_floor : Filtration2.MonotoneWithLinearGrowth fun a : ℝ => ((⌊a⌋ : ℤ) : ℝ) :=
  ⟨fun _ _ h => Int.cast_le.2 (Int.floor_mono h), 1, fun a => abs_le.2
    ⟨by linarith [Int.lt_floor_add_one a, neg_abs_le a], by linarith [Int.floor_le a, le_abs_self a]⟩⟩

private theorem frobenius_data_mul_left (t : ℝ≥0) : Filtration2.MonotoneWithLinearGrowth fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg a]) t.2⟩

private theorem frobenius_data_clamp (A : ℝ≥0) : Filtration2.MonotoneWithLinearGrowth fun a => max (-(A : ℝ)) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

omit [Infinite K] in
private theorem step_one_zero_eq_comp (x : TriBits M) : x.discretize 1 0 one_pos = Filtration2.comp _ frobeniusData_floor x :=
  Filtration2.ext (funext fun a => by
    rw [Filtration2.step_discretize, comp_step_eq_of_threshold _ x fun b => Int.ceil_le.symm.trans Int.le_floor]
    simp)

omit [CharP K p] [PerfectRing K p] in
private theorem pow_add_mul_div_pow_eq (f : ℕ) (x : ℝ≥0) :
    (p : ℝ≥0) ^ (f + f) * (x / (p : ℝ≥0) ^ f) = x * (p : ℝ≥0) ^ f := by
  have := prime_pow_nnreal_ne_zero p f
  rw [pow_add]
  field_simp

private theorem support_fiber_add_discrete_shifts {n n' : TriBits M} (hn : Filtration2.IsOpposite n n')
    (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    supportFiberLimit p N (fun v => component2 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • component2 p f n) s =
      supportFiberLimit p N (fun v => component2 p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • component2 p f n := by
  have l₁ := frobenius_data_mul_left ((p : ℝ≥0) ^ f)
  have l₂ := frobenius_data_clamp ((p ^ f * f : ℕ) : ℝ≥0)
  have e : (p : ℝ≥0) ^ f • component2 p f n = Filtration2.comp _ frobeniusData_floor (Filtration2.comp _ l₂ (Filtration2.comp _ l₁ n)) := by
    rw [smul_rvFiltration, normalizeTrunc, step_one_zero_eq_comp, Filtration2.truncate_eq_comp _ l₂, Filtration2.smul_eq_comp _ l₁]
  have o₁ := hn.comp _ l₁ (frobeniusData_neg_comp_neg l₁)
  have o₂ := o₁.comp _ l₂ (frobeniusData_neg_comp_neg l₂)
  have of_equiv2 := o₂.comp _ frobeniusData_floor (frobeniusData_neg_comp_neg frobeniusData_floor)
  rw [← e] at of_equiv2
  let c : CellDecomposition M := ⟨_, _, p ^ f * f, of_equiv2, isIntegerStep_smul_shiftedStep p f n⟩
  have sub : ∀ S, Filtration2.IsCellSplit n n' S → Filtration2.IsCellSplit c.z c.z' S := fun S hS => by
    show Filtration2.IsCellSplit ((p : ℝ≥0) ^ f • component2 p f n) _ S
    rw [e]
    exact o₂.compatible_element_comp _ _ (frobeniusData_neg_comp_neg frobeniusData_floor)
      (o₁.compatible_element_comp _ _ (frobeniusData_neg_comp_neg l₂) (hn.compatible_element_comp _ _ (frobeniusData_neg_comp_neg l₁) hS))
  have hShiftedStepsCancel : ∀ v ∈ N, Filtration2.CancelsOnSteps c.z c.z' (component2 p f (z v)) := fun v hVMemN a =>
    shiftedStep_step_mem p (𝒟 := {S | Filtration2.IsCellSplit c.z c.z' S}) of_equiv2.compatible_elements_closed.2.1
        of_equiv2.compatible_elements_closed.1
      (fun b => sub _ (hk v hVMemN b)) f a
  have hScaledBoxEq : ∀ v, (p : ℝ≥0) ^ (f + f) • (component2 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • component2 p f n) =
      (p : ℝ≥0) ^ (f + f) • component2 p f (z v) ⊞₂ (m v : ℝ≥0) • c.z := fun v => by
    show _ = _ ⊞₂ (m v : ℝ≥0) • ((p : ℝ≥0) ^ f • component2 p f n)
    rw [smul_box, smul_smul, smul_smul, pow_add_mul_div_pow_eq]
  obtain ⟨D, hD⟩ := exists_rep_of_scaled_integer_steps p N (f + f) (y := fun v => component2 p f (z v)) fun v _ =>
    ⟨_, by rw [pow_add_smul_eq_natCast_smul]; exact (isIntegerStep_smul_shiftedStep p f (z v)).smul _⟩
  obtain ⟨D', hD'⟩ := exists_rep_of_scaled_integer_steps p N (f + f)
    (y := fun v => component2 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • component2 p f n) fun v _ =>
    ⟨_, by rw [hScaledBoxEq, pow_add_smul_eq_natCast_smul]; exact ((isIntegerStep_smul_shiftedStep p f (z v)).smul
        _).box ((isIntegerStep_smul_shiftedStep p f n).smul _)⟩
  have box := support_genericFiber_box_sum c D D' (hD'.g.trans hD.g.symm)
    (fun v => by rw [hD.z v]; exact c.of_equiv2.compatible_smul (hShiftedStepsCancel _ (nodeIndex_mem N v)) _)
    (fun v => m (branchSpace N v)) (fun v => by rw [hD'.z v, hD.z v]; exact hScaledBoxEq _) _
        (pointToModel_ne_zero (invFrobeniusPow p (f + f) s))
  rw [hD'.fib, hD.fib] at box
  refine smul_cancel_of_ne_zero (prime_pow_nnreal_ne_zero p (f + f)) ?_
  rw [box, smul_box]
  congr 1
  have hs : ∑ v, ((m (branchSpace N v) : ℕ) : ℝ≥0) = ∑ w ∈ N, (m w : ℝ≥0) := sum_nodeIndex N fun w =>
      (m w : ℝ≥0)
  show _ • ((p : ℝ≥0) ^ f • component2 p f n) = _
  rw [smul_smul, smul_smul, Nat.cast_sum, hs, ← Finset.sum_div, pow_add_mul_div_pow_eq]

theorem support_fiber_add_smul {n n' : TriBits M} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v))
    (a : OnePoint K → ℝ≥0) :
    supportFiberLimit p N (fun v => z v ⊞₂ a v • n) s = supportFiberLimit p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have lhs := tendsto_supportFiberLimit2 p N (y := fun f v => component2 p f (z v) ⊞₂
      (⌊(a v : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0) • component2 p f n) (fun v _ => LimitEstimates.tendsto_translated_box_error_zero
    (tendsto_rescaled_truncation p (z v)) (LimitEstimates.tendsto_cone_smul (tendsto_floor_mul_pow_div_pow p (a v)) (tendsto_rescaled_truncation p n))) s
  have rhs := LimitEstimates.tendsto_translated_box_error_zero (tendsto_shiftedStep_support_fiber p N z s) (LimitEstimates.tendsto_cone_smul
    (tendsto_finsetSum N fun v _ => tendsto_floor_mul_pow_div_pow p (a v)) (tendsto_rescaled_truncation p n))
  exact tendsto_nhds_unique lhs (rhs.congr fun f =>
    (support_fiber_add_discrete_shifts p N z s hn hk f fun v => ⌊(a v : ℝ) * p ^ f⌋₊).symm)

private theorem generated_step_of_decomposition {𝒱 : Set (UnitSubobject M)} {y : OnePoint K → TriBits M}
    (hy : ∀ v ∈ N, ∀ a, SubmoduleModel.Generated 𝒱 Unit ((y v).step a)) {f : ℕ} {D : Data2 M N.card}
        (hD : RepresentsWithOpposite p N f (fun v => component2 p f (y v)) D) (v : Fin N.card) (a : ℝ) :
    SubmoduleModel.Generated 𝒱 Unit ((D.z v).step a) := by
  rw [hD.z v, Filtration2.smul_step_of_ne_zero (prime_pow_nnreal_ne_zero p f)]
  exact shiftedStep_step_mem p (𝒟 := {S | SubmoduleModel.Generated 𝒱 Unit S}) (SubmoduleModel.Generated.top Unit) (SubmoduleModel.Generated.bot Unit)
    (hy _ (nodeIndex_mem N v)) f _

theorem support_fiber_add_of_independent {𝒰 𝒰' : Set (UnitSubobject M)} (h : Indep 𝒰 𝒰')
    (hz : ∀ v ∈ N, ∀ a, SubmoduleModel.Generated 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, SubmoduleModel.Generated 𝒰' Unit ((z' v).step a)) :
    supportFiberLimit p N (fun v => z v ⊞₂ z' v) s = supportFiberLimit p N z s ⊞₂ supportFiberLimit p N z' s := by
  have key : ∀ f, supportFiberLimit p N (fun v => component2 p f (z v) ⊞₂ component2 p f (z' v)) s =
      supportFiberLimit p N (fun v => component2 p f (z v)) s ⊞₂ supportFiberLimit p N (fun v => component2 p f (z' v)) s := by
    intro f
    obtain ⟨E, hE⟩ := exists_shiftedStep_representation p N f z
    obtain ⟨E', hEPrimeSpec⟩ := exists_shiftedStep_representation p N f z'
    obtain ⟨E'', hRepSum⟩ := exists_rep_of_scaled_integer_steps p N f
        (y := fun v => component2 p f (z v) ⊞₂ component2 p f (z' v)) fun v _ =>
      ⟨_, by rw [smul_box]; exact (isIntegerStep_smul_shiftedStep p f (z v)).box (isIntegerStep_smul_shiftedStep p f (z' v))⟩
    have sum := LocalModels.add h E E' E'' (generated_step_of_decomposition p N hz hE) (generated_step_of_decomposition p N hz' hEPrimeSpec)
      ⟨hEPrimeSpec.g.trans hE.g.symm, hRepSum.g.trans hE.g.symm⟩
          (fun v => by rw [hRepSum.z, hE.z, hEPrimeSpec.z, smul_box])
      _ (pointToModel_ne_zero (invFrobeniusPow p f s))
    rw [hRepSum.fib, hE.fib, hEPrimeSpec.fib, ← smul_box] at sum
    exact smul_cancel_of_ne_zero (prime_pow_nnreal_ne_zero p f) sum
  exact tendsto_nhds_unique (tendsto_supportFiberLimit2 p N
      (fun v _ => LimitEstimates.tendsto_translated_box_error_zero (tendsto_rescaled_truncation p (z v))
      (tendsto_rescaled_truncation p (z' v))) s)
    ((LimitEstimates.tendsto_translated_box_error_zero (tendsto_shiftedStep_support_fiber p N z s) (tendsto_shiftedStep_support_fiber p N z' s)).congr
        fun f => (key f).symm)

end AuxiliaryTheory.PrimeCoordinates
