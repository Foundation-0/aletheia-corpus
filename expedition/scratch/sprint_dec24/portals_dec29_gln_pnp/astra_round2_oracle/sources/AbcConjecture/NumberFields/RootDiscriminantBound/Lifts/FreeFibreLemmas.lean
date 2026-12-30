import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.AllDegrees.SingleScale.SharpFibreWeights
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.FiberClasses.Reduction

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone Hadamard
open AbcNumberFields.DegreeFree.Layer.LiftSharp NumberField UniformInequality

namespace LiftSpread
section Pair
variable {A : Host} {P : A.FieldPair} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : Witt P.1} {u y z : Fin (K + 2) → (A.res P).M.F}
  {x z' : (A.res P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (share v • y v) ≤ 2)
  (hx : dist x (hS P.1 (fun v => ptK (N v : ZMod P.1)) u (residuePoint t)) ≤ 1)
include hd hu hx

theorem dist_le_of_fibre {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (hS P.1 (fun v => ptK (N v : ZMod P.1)) (fun v => share v • z v) (residuePoint t))
      ((∑ v : Fin (K + 2), share v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), share v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have lip := (hS_lip (A.res P).mass P.1 (N := fun v => ptK (N v : ZMod P.1)) (FiberClasses.primeFieldPoint_injective.comp inj) u
    (fun v => share v • z v) (residuePoint t)).1
  have sum : ∑ v, dist (u v) (share v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (share v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have tri := dist_triangle (u v) (share v • y v) (share v • z v)
      rw [HCone.dist_smul] at tri
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (share v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_share]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (lip.trans sum)) exact).trans_eq (by ring))

theorem le_nrm_mul_of_curve (half : HalfLabels) {r ρ μ : ℝ} (r0 : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, nrm (y v) = ρ)
    (hz : ∀ v, nrm (z v) = r) (hr : nrm z' = r) (mean : z'.mean = 0)
    (curve : ∑ v, r * (r - dist (u v) (z v)) - μ ≤ ip (hS P.1 (fun v => ptK (N v : ZMod P.1)) u (residuePoint t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ nrm x.ctr * r := by
  have hm : AbcFoundations.mass ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
  have labels := sum_labels_ge half r0 he hz hy hd hu
  have near := product_sub_product_le z' (hS P.1 (fun v => ptK (N v : ZMod P.1)) u (residuePoint t)) x
  have cs := (abs_le.1 (abs_coneInner_le x.ctr z'.ctr)).2
  have c₂ := mul_le_mul_of_nonneg_left ((Fil.norm_centered_le hm _).trans_eq hr) (nrm_nonneg x.ctr)
  rw [Fil.inner_centered_centered hm, mean, mul_zero, sub_zero, coneInner_comm] at cs
  rw [hr, dist_comm, coneInner_comm] at near
  linarith [mul_le_mul_of_nonneg_left hx r0.le]
end Pair

variable {A : Host}
theorem reduction_center_comm (P : A.FieldPair) (y : A.M.F) : A.reduceFiltration₂ P y.ctr = (A.reduceFiltration₂ P y).ctr := by
  rw [Fil.ctr, Fil.ctr, Host.reduceFiltration_mean, Host.reduceFiltration_addConst]

theorem inner_centered_le_inner_add (P : A.FieldPair) {y y' : A.M.F} {z z' : (A.res P).M.F} {e : ℝ} (h : dist (A.reduceFiltration₂ P y) z ≤ e)
    (h' : dist (A.reduceFiltration₂ P y') z' ≤ e) (mean : z.mean = 0) : ip y.ctr y'.ctr ≤ ip z' z + (nrm y.ctr + nrm z') * e := by
  have hm : AbcFoundations.mass ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
  have red := Host.inner_le_inner_reduceFiltration P y.ctr y'.ctr
  have a := product_sub_product_le (A.reduceFiltration₂ P y.ctr) (A.reduceFiltration₂ P y'.ctr) z'.ctr
  have b := product_sub_product_le z'.ctr (A.reduceFiltration₂ P y.ctr) z.ctr
  rw [Host.norm_reduceFiltration, coneInner_comm _ z'.ctr] at a
  rw [Fil.inner_centered_centered hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((Fil.dist_centered_le₂ hm _ _).trans h') (nrm_nonneg y.ctr)
  have b' := mul_le_mul (Fil.norm_centered_le hm z') ((Fil.dist_centered_le₂ hm _ _).trans h) dist_nonneg (nrm_nonneg z')
  rw [← reduction_center_comm] at a' b'
  linarith

theorem exists_pieces {y : A.M.F} {ρ : ℕ} (fin : A.Fin' y) (lab : HarderNarasimhan.IsIntegerLabel y ρ) (hρ : 4 ≤ ρ) {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.Obj ρ (share v * A.D y) y' ∧ dist y' (share v • y) ≤ 2 := by
  unfold share
  split_ifs
  · exact ⟨y, ⟨fin, lab, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, near⟩ := A.exists_round_smul fin lab.within 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, near⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem exists_pow_between {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem nodes_injective {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k => ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem ne_mul {s : A.O} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) : s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.O) * (Q : A.O) : A.O) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end LiftSpread

end AbcNumberFields.DegreeFree.Layer.Bounded
