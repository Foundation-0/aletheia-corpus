/- Reading edition
Approximates filtrations by p-adically rescaled integer-step truncations that converge as
f → ∞, represents them by data with prescribed matrices, and shows closed step classes are
stable under support fibre limits.
-/

module
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2
import P.Auxiliary.O.OppositeFiltrationsAndCellSplits
import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LimitEstimates
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section ThreePointData
variable (p : ℕ) [Fact p.Prime]

theorem prime_pow_nnreal_ne_zero (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendsto_prime_pow_atTop : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

def component2 (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • normalizeTrunc (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem smul_rvFiltration (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • component2 p f z = normalizeTrunc (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (prime_pow_nnreal_ne_zero p f) _

theorem isIntegerStep_smul_shiftedStep (f : ℕ) (z : M.F) : IsIntegerStep ((p : ℝ≥0) ^ f • component2 p f z) (p ^ f * f) :=
  smul_rvFiltration p f z ▸ boundedBy_rounded_truncation _ _

theorem dist_shiftedStep_le (f : ℕ) (z : M.F) : dist (component2 p f z) z ≤ √M.mass2 / p ^ f + dist z (z.truncate2 f) := by
  have hc := prime_pow_nnreal_ne_zero p f
  refine (dist_triangle_right _ _ (z.truncate2 f)).trans (add_le_add ?_ le_rfl)
  rw [component2, normalizeTrunc, Nat.cast_mul, Nat.cast_pow, Filtration2.truncate_smul hc]
  nth_rw 2 [← inv_smul_smul₀ hc (z.truncate2 f)]
  grw [MetricCone.dist_smul_smul, dist_comm, Filtration2.dist_discretize_le]
  simp [FiniteRankModel.lattice_unitDim_eq, div_eq_inv_mul]

theorem tendsto_rescaled_truncation (z : M.F) : Tendsto (fun f => component2 p f z) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (dist_shiftedStep_le p · z) ?_
  simpa using ((tendsto_const_nhds (x := √M.mass2)).div_atTop (tendsto_prime_pow_atTop p)).add
    (Filtration2.tendsto_dist_truncate z)

theorem shiftedStep_step_mem {𝒟 : Set (UnitSubobject M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (component2 p f z).step a ∈ 𝒟 := by
  rw [component2, Filtration2.smul_step_of_ne_zero (inv_ne_zero (prime_pow_nnreal_ne_zero p f)), normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  split_ifs <;> simp_all [Filtration2.smul_step_of_ne_zero (prime_pow_nnreal_ne_zero p f)]
end ThreePointData

section Node
omit [Field K]
def branchSpace (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem nodeIndex_mem (N : Finset (OnePoint K)) (v : Fin N.card) : branchSpace N v ∈ N := (N.equivFin.symm v).2

theorem exists_preimage3 {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, branchSpace N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [branchSpace]⟩

theorem sum_nodeIndex {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (branchSpace N v) = ∑ w ∈ N, F w :=
  (Equiv.sum_comp N.equivFin.symm fun w : N => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem chart_first_row_cross_products_ne2 {a b : OnePoint K} (h : a ≠ b) :
    chartMatrix a 0 0 * chartMatrix b 0 1 ≠ chartMatrix a 0 1 * chartMatrix b 0 0 := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp_all [chartMatrix, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure RepresentsWithOpposite (f : ℕ) (y : OnePoint K → TriBits M) (D : Data2 M N.card) : Prop where
  g : D.g = fun v => chartMatrix (invFrobeniusPow p f (branchSpace N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (branchSpace N v)
  fib : ∀ s, D.supportFiltration.eval2 (point2 (invFrobeniusPow p f s)) = (p : ℝ≥0) ^ f • supportFiberLimit p N y s

theorem exists_rep_of_scaled_integer_steps (f : ℕ) {y : OnePoint K → TriBits M} (hy : ∀ v ∈ N, ∃ R, IsIntegerStep ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, RepresentsWithOpposite p N f y D := by
  classical
  choose! R hR using hy
  let D : Data2 M N.card :=
    { g := fun v => chartMatrix (invFrobeniusPow p f (branchSpace N v))
      det := fun v => by simp [det_chartMatrix]
      pairwise_first_rows_independent := fun v w hvw => chart_first_row_cross_products_ne2 fun h => hvw <| N.equivFin.symm.injective <|
        Subtype.val_injective (Function.LeftInverse.injective ((FrobeniusData.iterateFrobenius2 K p).up_down2 f) h)
      z := fun v => (p : ℝ≥0) ^ f • y (branchSpace N v)
      R := fun v => R (branchSpace N v)
      int := fun v => hR _ (nodeIndex_mem N v) }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← supportFiberLimit_frobenius]
  refine (supportFiberLimit_eq_filtration (p := p) (N := N.image (invFrobeniusPow p f))
    (z := fun v => (p : ℝ≥0) ^ f • y ((FrobeniusData.iterateFrobenius2 K p).up f v)) (s := invFrobeniusPow p f s) D
    (fun v => invFrobeniusPow p f (branchSpace N v)) (fun w => ?_) (fun v => ?_) (fun v => ?_)).symm
  · aesop (add safe forward exists_preimage3, safe nodeIndex_mem)
  · exact (chart_first_coord_eq_zero_iff _ _).2 rfl
  · rw [FrobeniusData.up_down2]

theorem exists_shiftedStep_representation (f : ℕ) (z : OnePoint K → TriBits M) : ∃ D, RepresentsWithOpposite p N f (fun v => component2 p f (z v)) D :=
  exists_rep_of_scaled_integer_steps p N f fun v _ => ⟨_, isIntegerStep_smul_shiftedStep p f (z v)⟩

theorem tendsto_supportFiberLimit2 {y : ℕ → OnePoint K → TriBits M} {z : OnePoint K → TriBits M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => supportFiberLimit p N (y f) s) atTop (𝓝 (supportFiberLimit p N z s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => dist_supportFiberLimit_le p N (y f) z s) ?_
  simpa using tendsto_finsetSum N fun v hVInN => (tendsto_iff_dist_tendsto_zero.1 (h v hVInN))

theorem tendsto_shiftedStep_support_fiber (z : OnePoint K → TriBits M) (s : OnePoint K) :
    Tendsto (fun f => supportFiberLimit p N (fun v => component2 p f (z v)) s) atTop (𝓝 (supportFiberLimit p N z s)) :=
  tendsto_supportFiberLimit2 p N (fun v _ => tendsto_rescaled_truncation p (z v)) s

theorem supportFiberLimit_step_mem {𝒟 : Set (UnitSubobject M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : ValuedLattice.valClosure 𝒟 ⊆ 𝒟)
    (fib : ∀ D : Data2 M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.supportFiltration.eval2 q).step a ∈ 𝒟)
    {z : OnePoint K → TriBits M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (supportFiberLimit p N z s).step a ∈ 𝒟 := by
  refine (Filtration2.isClosed_steps_mem closed).mem_of_tendsto (tendsto_shiftedStep_support_fiber p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := exists_shiftedStep_representation p N f z
  have hc := prime_pow_nnreal_ne_zero p f
  rw [← inv_smul_smul₀ hc (supportFiberLimit p N _ s), ← hD.fib, Filtration2.smul_step_of_ne_zero (inv_ne_zero hc)]
  refine fib D (fun v c => ?_) _ (pointToModel_ne_zero _) _
  rw [hD.z, Filtration2.smul_step_of_ne_zero hc]
  exact shiftedStep_step_mem p top bot (hz _ (nodeIndex_mem N v)) f _
end AuxiliaryTheory.PrimeCoordinates.LimitEstimates
