module

public import AbcConjecture.Foundations.HarderNarasimhan.ContactBounds.StepIntegrals
public import AbcConjecture.Foundations.HarderNarasimhan.ContactSequence.Sequence

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem ContactBounds.left_const {L : Type*} [RkLat L] {x : Fil L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  have fin : ((val '' Set.range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  obtain ⟨l, hl, near⟩ := (nhdsLT_basis a).eventually_iff.1
    ((x.tendsto_val_step_left a).eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  refine ⟨a - l, sub_pos.2 hl, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with rfl | lt
  · rfl
  have e : val (x.step s) = val (x.step a) := by
    by_contra ne
    exact near ⟨by simpa using hs.1, lt⟩ ⟨Set.mem_image_of_mem _ (Set.mem_range_self s), ne⟩
  exact (ValLat.eq_of_le_of_val_le (x.anti lt.le) e.le).symm

private theorem le_of_forall_small {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  have lim : Tendsto (fun δ : ℝ => b + C * δ) (𝓝[>] 0) (𝓝 (b + C * 0)) :=
    ((tendsto_id.const_mul C).const_add b).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono h)

namespace Curve

def ofFinite (y : M.F) (hy : (Set.range y.step).Finite) : Curve M where
  step a := Subbundle₂.const (y.step a)
  fin := (hy.image Subbundle₂.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (Subbundle₂.const_finDeg _).1
  anti _ _ h _ := directSumSub_mono fun _ => y.anti h
  left a := (ContactBounds.left_const hy a).imp fun _ h => ⟨h.1, fun s hs => congrArg _ (h.2 s hs)⟩
  low := (Fil.stair_of_finite hy).low.imp fun _ => congrArg _
  high := (Fil.stair_of_finite hy).high.imp fun _ => congrArg _

theorem ofFinite_fib (y : M.F) (hy) (p : K × K) : (ofFinite y hy).fib p = y :=
  Fil.ext (funext fun _ => Subbundle₂.const_fib _ p)

theorem ofFinite_jet (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (ofFinite y hy).jet g hg q = directSumFiltration fun _ => y :=
  Fil.ext (funext fun _ => Subbundle₂.const_jet _ hg q)

variable (c : Curve M)

theorem nrm_fib_eq {p : K × K} (hp : p ≠ 0) : nrm (c.fib p) = √(c.rkProd c) := by
  rw [← one_mul (c.rkProd c), (reading_fiber hp).rkProd_self (x := c.fib p) fun _ => rfl, Real.sqrt_sq (nrm_nonneg _)]

theorem inner_fiber_sub_le_mul_dist (z z' : M.F) (s : OnePoint K) :
    ip z (c.fib (pt s)) - ip z' (c.fib (pt s)) ≤ √(c.rkProd c) * dist z z' := by
  rw [coneInner_comm z, coneInner_comm z', ← c.nrm_fib_eq (pt_ne_zero s)]
  exact product_sub_product_le _ z z'

variable [Infinite K]

theorem tendsto_ofFinite (y : M.F) (hy) : Tendsto (fun s : OnePoint K => ip y (c.fib (pt s))) cofinite
    (𝓝 ((ofFinite y hy).rkProd c)) := by
  simpa only [ofFinite_fib] using (ofFinite y hy).tendsto_rkProd c

theorem exists_tendsto_inner_fiber (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => ip z (c.fib (pt s))) cofinite (𝓝 r) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
  obtain ⟨y, hy, -, near⟩ := z.exists_finite_steps (ε := ε / 4 / (√(c.rkProd c) + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at near
  refine ⟨Metric.ball ((ofFinite y hy).rkProd c) (ε / 2), ?_, fun u hu v hv =>
    (dist_triangle_right u v _).trans_lt ((add_lt_add hu hv).trans_eq (add_halves ε))⟩
  rw [mem_map]
  filter_upwards [Metric.tendsto_nhds.1 (c.tendsto_ofFinite y hy) (ε / 4) (by positivity)] with s hs
  have h₁ := c.inner_fiber_sub_le_mul_dist z y s
  have h₂ := c.inner_fiber_sub_le_mul_dist y z s
  rw [dist_comm] at h₂
  rw [Real.dist_eq, abs_lt] at hs
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [dist_nonneg (x := z) (y := y)]

theorem generic_le_jet {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => ip z (c.fib (pt s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ ip (c.jet g hg q) (directSumFiltration fun _ => z) := by
  refine le_of_forall_small (C := q * √(c.rkProd c) + nrm (c.jet g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, hy, -, near⟩ := z.exists_finite_steps hδ
  have h₁ : r - (ofFinite y hy).rkProd c ≤ √(c.rkProd c) * δ :=
    le_of_tendsto' (hr.sub (c.tendsto_ofFinite y hy)) fun s =>
      (c.inner_fiber_sub_le_mul_dist z y s).trans (mul_le_mul_of_nonneg_left near.le (Real.sqrt_nonneg _))
  have h₂ := (reading_subbundle_jet hg q).rkProd_le (c := ofFinite y hy) (c' := c) (x := (ofFinite y hy).jet g hg q)
    (y := c.jet g hg q) (fun _ => rfl) fun _ => rfl
  rw [ofFinite_jet, coneInner_comm] at h₂
  have sum : dist (directSumFiltration fun _ : Fin q => y) (directSumFiltration fun _ => z) ≤ √q * δ := by
    rw [← Real.sqrt_sq dist_nonneg, dist_directSumFiltration_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg, dist_comm]
    exact mul_le_mul_of_nonneg_left near.le (Real.sqrt_nonneg _)
  have h₃ := (product_sub_product_le (c.jet g hg q) _ _).trans (mul_le_mul_of_nonneg_left sum (nrm_nonneg _))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  linarith

end Curve
end HarderNarasimhan
end AbcFoundations
