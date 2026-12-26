/- Reading edition
For invertible g, bounds jetIntersectionDim by fiber intersection sums, equal on
bottom-then-top constraints. Limits bound localPairing by the fiber indicator pairing.
-/

module

public import P.Auxiliary.S.SaturatedFamilyJetEnergy

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
open SubmoduleModel SubmoduleModel.Sub

private theorem first_coord_action (q : ℕ) (x : Fin (q + 1) → M.W) : matrixAction M.W (coord2 K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [matrixAction_apply, coord2]

private theorem first_coord_eq_mul_trunc (q : ℕ) : coord2 K (q + 1) 0 = coord2 K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [Matrix.mul_apply, coord2, trunc, eq_comm]

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem jet_intersection_dim_succ_le (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.jetIntersectionDim g (q + 1) X ≤
    FiniteRankModel.relativeDimension (M := M) (𝔟.eval2 (firstRowKernelVector g) ⊓ X 0) + 𝔟.jetIntersectionDim g q fun i => X (i + 1) := by
  have lead : (𝔟.jets g (q + 1)).map (coord2 K (q + 1) 0) = 𝔟.eval2 (firstRowKernelVector g) := by
    rw [first_coord_eq_mul_trunc, ← Sub.map_map2, 𝔟.map_trunc_jets hg (by omega), 𝔟.map_first_coord_jet_eq_eval hg]
  have hB := 𝔟.jet_intersection_dim_succ_of_bot hg (q := q) (X := fun i => if i = 0 then ⊥ else X i) rfl
  simp only [Nat.add_one_ne_zero, ite_false] at hB
  rw [← hB, jetIntersectionDim, FiniteRankModel.dim_eq_map_add_ker (coord2 K (q + 1) 0), jetIntersectionDim, inf_assoc]
  refine add_le_add (FiniteRankModel.dim_strictMono.monotone ((map_inf_le2 _ _ _).trans (inf_le_inf lead.le ?_)))
    (FiniteRankModel.dim_strictMono.monotone (inf_le_inf_left _ fun x hx => (mem_productSub_iff _ x).2 fun i => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    rw [first_coord_action]
    exact (mem_productSub_iff _ x).1 hx 0
  · refine Fin.cases ?_ (fun i => (mem_productSub_iff _ x).1 hx.1 i.succ) i
    exact first_coord_action q x ▸ hx.2

theorem jet_intersection_dim_le_fiber_sum (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.jetIntersectionDim g q X ≤ ∑ i : Fin q, FiniteRankModel.relativeDimension (M := M) (𝔟.eval2 (firstRowKernelVector g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [jet_intersection_dim_zero]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.jet_intersection_dim_succ_le hg q X).trans (add_le_add_right (ih _) _)

theorem dim_generic_fiber_eq_growth_rate : FiniteRankModel.relativeDimension (𝔟.eval2 (firstRowKernelVector g)) = 𝔟.growthRate := by
  simpa [jetIntersectionDim, productSub_top, 𝔟.val_jet hg] using (𝔟.jet_intersection_dim_one hg fun _ => ⊤).symm

theorem jet_intersection_dim_eq_of_bot_top (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.jetIntersectionDim g q X = ∑ i : Fin q, FiniteRankModel.relativeDimension (M := M) (𝔟.eval2 (firstRowKernelVector g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [jet_intersection_dim_zero]
  | succ q ih =>
    rcases hX 0 with h | h
    · rw [𝔟.jet_intersection_dim_succ_of_bot hg h, Fin.sum_univ_succ, ih fun i => (hX (i + 1)).imp_right fun h' j hj =>
        h' (j + 1) (by omega)]
      simp [h, FiniteRankModel.dim_bot]
    · simp [jetIntersectionDim, h, productSub_top, 𝔟.val_jet hg, 𝔟.dim_generic_fiber_eq_growth_rate hg]

theorem jet_pairing_le_fiber_gram_mul (z : M.F) (q : ℕ) : 𝔟.jetPairing g z q ≤ pairing2 (Filtration2.indicator2
    (𝔟.eval2 (firstRowKernelVector g))) z * q := by
  have const : ∀ (y : M.F) a, (SaturatedFamily.const (𝔟.eval2 (firstRowKernelVector g))).jetProfile g q y a =
      ∑ i : Fin q, FiniteRankModel.relativeDimension (M := M) (𝔟.eval2 (firstRowKernelVector g) ⊓ y.step (a - (i : ℕ))) := fun y a => by
    rw [jetProfile, jetIntersectionDim, jet_const _ hg, productSub_inf, size_productSub]
  rw [← jetEnergy_const hg, jetPairing_eq_integral, jetPairing_eq_integral]
  refine integral_mono (integrable_jetProfile_sub _ g q z 0) (integrable_jetProfile_sub _ g q z 0) fun a => ?_
  simp only [const]
  refine sub_le_sub (𝔟.jet_intersection_dim_le_fiber_sum hg q fun i => z.step (a - i))
    (𝔟.jet_intersection_dim_eq_of_bot_top hg q (X := fun i => (0 : M.F).step (a - i)) fun i => ?_).ge
  rcases le_or_gt (a - i) 0 with h | h
  · exact .inr fun j hj => Filtration2.step_const_of_le (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
  · exact .inl (Filtration2.step_const_of_lt h)

theorem local_pairing_le_fiber_gram (z : M.F) : 𝔟.localPairing g z ≤ pairing2 (Filtration2.indicator2 (𝔟.eval2 (firstRowKernelVector g))) z := by
  refine le_of_tendsto (𝔟.tendsto_jetPairing_div hg z) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.jet_pairing_le_fiber_gram_mul hg z q)

end SaturatedFamily
end LocalModels
end AuxiliaryTheory
