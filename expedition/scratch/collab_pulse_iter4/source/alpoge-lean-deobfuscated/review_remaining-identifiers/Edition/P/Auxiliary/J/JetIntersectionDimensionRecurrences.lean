/- Reading edition
Defines jetIntersectionDim. For invertible g, truncation and the X-shift yield the q = 1 formula,
remove a prefix of ⊥ constraints, and show that n new ⊤ terms add n times the growth rate.
-/

module

public import P.Auxiliary.S.SaturatedFiltrationsAndJetPairings
public import P.Auxiliary.F.FiniteInfimaAndDimensionPreservation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
open SubmoduleModel SubmoduleModel.Sub

theorem trunc_action_eq_restrict (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    matrixAction M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [matrixAction_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · rw [trunc, ite_eq_right fun e => hj (Fin.ext e.symm), zero_smul]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right fun e' : (i : ℕ) = j => h (e' ▸ j.2), zero_smul]

theorem mul_X_action_eq_cons_zero (q : ℕ) (x : Fin q → M.W) :
    matrixAction M.W (multMatrix (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  rw [matrixAction_apply]
  simp only [multMatrix, ← pow_add, coeff_X_pow]
  refine Fin.cases ?_ (fun r => ?_) r
  · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by simp; omega), zero_smul]
  · rw [Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)]
    · simp [add_comm]
    · rw [ite_eq_right fun e => hj (Fin.ext (by simp at e; omega)), zero_smul]

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

def jetIntersectionDim (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  FiniteRankModel.relativeDimension (M := M) (𝔟.jets g q ⊓ productSub fun i : Fin q => X i)

theorem jet_intersection_dim_zero (X : ℕ → M.Sub Unit) : 𝔟.jetIntersectionDim g 0 X = 0 := by
  rw [jetIntersectionDim, eq_of_isEmpty (_ ⊓ _) ⊥, FiniteRankModel.dim_bot]

theorem jet_intersection_dim_succ_of_top (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.jetIntersectionDim g (q + 1) X = 𝔟.jetIntersectionDim g q X + 𝔟.growthRate := by
  have pre : (productSub fun i : Fin (q + 1) => X i) = (productSub fun i : Fin q => X i).comap2 (trunc K q (q + 1)) := by
    refine ext2 fun x => ?_
    simp only [Sub.mem_comap2, mem_productSub_iff, trunc_action_eq_restrict, Fin.forall_fin_succ', Fin.val_last,
        h, Sub.mem_top2, and_true]
    refine forall_congr' fun i => ?_
    rw [dite_eq_left (i.2.trans q.lt_succ_self)]
    rfl
  have hTruncDimension := FiniteRankModel.dim_eq_map_add_ker (trunc K q (q + 1)) (𝔟.jets g (q + 1))
  rw [𝔟.map_trunc_jets hg q.le_succ, 𝔟.val_jet hg, 𝔟.val_jet hg] at hTruncDimension
  rw [jetIntersectionDim, jetIntersectionDim, FiniteRankModel.dim_eq_map_add_ker (trunc K q (q + 1)), pre,
      map_inf_comap, 𝔟.map_trunc_jets hg q.le_succ, inf_assoc,
    inf_eq_right.2 (Sub.comap_mono2 _ bot_le)]
  push_cast at hTruncDimension
  linarith

theorem jet_intersection_dim_succ_of_bot (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.jetIntersectionDim g (q + 1) X = 𝔟.jetIntersectionDim g q fun i => X (i + 1) := by
  rw [jetIntersectionDim, jetIntersectionDim, ← FiniteRankModel.dim_map_of_comap_bot (comap_multMatrix_bot
      (pow_ne_zero 1 X_ne_zero) q 1 (by simp)),
    ← 𝔟.comap_X_pow_jets hg q 1, inf_comm (Sub.comap2 _ _), map_inf_comap, inf_comm]
  congr 2
  refine ext2 fun x => ?_
  simp only [Sub.mem_map2, mem_productSub_iff, mul_X_action_eq_cons_zero, Fin.forall_fin_succ, Fin.val_zero,
      h, Sub.mem_bot2, Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

theorem jet_intersection_dim_add_of_top_tail (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.jetIntersectionDim g (q + n) X = 𝔟.jetIntersectionDim g q X + n * 𝔟.growthRate := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, 𝔟.jet_intersection_dim_succ_of_top hg (h _ (by omega)), ih]; push_cast; ring

theorem jet_intersection_dim_add_of_bot_prefix (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.jetIntersectionDim g (q + n) X = 𝔟.jetIntersectionDim g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.jet_intersection_dim_succ_of_bot hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    rfl

theorem jet_intersection_dim_one (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.jetIntersectionDim g 1 X = FiniteRankModel.relativeDimension (M := M) (𝔟.eval2 (firstRowKernelVector g) ⊓ X 0) := by
  have co : ∀ x : Fin 1 → M.W, matrixAction M.W (coord2 K 1 0) x = fun _ => x 0 := fun x => by
    funext u
    simp [matrixAction_apply, coord2]
  have ker : SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (coord2 K 1 0) ⊥ = ⊥ := bot_unique fun x hx => by
    rw [Sub.mem_comap2, co] at hx
    exact Sub.mem_bot2.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact congrFun (Sub.mem_bot2.1 hx) ())
  rw [jetIntersectionDim, ← FiniteRankModel.dim_map_of_comap_bot ker, ← 𝔟.map_first_coord_jet_eq_eval hg, ← map_inf_comap]
  congr 3
  exact ext2 fun x => by simp [mem_productSub_iff, co]

end SaturatedFamily
end LocalModels
end AuxiliaryTheory
