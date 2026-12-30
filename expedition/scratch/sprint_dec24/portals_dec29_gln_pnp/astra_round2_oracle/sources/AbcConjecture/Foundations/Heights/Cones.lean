module

public import AbcConjecture.Foundations.HadamardValuedLattices

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

class BoxCone (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  ip : X → X → ℝ
  ip_comm : ∀ x y, ip x y = ip y x
  dist_sq : ∀ x y, dist x y ^ 2 = ip x x + ip y y - 2 * ip x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  ip_smul : ∀ (t : ℝ≥0) x y, ip (t • x) y = t * ip x y
  inner_add_le_box : ∀ z x y, ip z x + ip z y ≤ ip z (box x y)
  box_comm : ∀ x y, box x y = box y x
  box_zero : ∀ x, box x 0 = x
  smul_box : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  box_self : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  norm_box : ∀ x y, ip (box x y) (box x y) = ip x x + ip y y + 2 * ip x y
  box_lip : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export BoxCone (ip)
infixl:65 " ⊞ " => BoxCone.box

noncomputable abbrev nrm {X : Type*} [BoxCone X] (x : X) : ℝ := dist x 0

section HC
variable {Y : Type*} [MetricSpace Y] [HCone Y] [Hadamard Y]
theorem hadamardCone_inner_comm (x y : Y) : HCone.ip x y = HCone.ip y x := HCone.coneInner_comm x y
theorem hc_dist_sq (x y : Y) : dist x y ^ 2 = HCone.ip x x + HCone.ip y y - 2 * HCone.ip x y := by
  rw [HCone.coneInner_self, HCone.coneInner_self, HCone.dist_sq_eq]
theorem hadamardCone_inner_smul_left (t : ℝ≥0) (x y : Y) : HCone.ip (t • x) y = t * HCone.ip x y := HCone.coneInner_smul_left t x y
theorem hc_box_comm (x y : Y) : HCone.box x y = HCone.box y x := HCone.box_comm x y
theorem hc_box_zero (x : Y) : HCone.box x 0 = x := HCone.box_zero x
theorem hc_smul_box (t : ℝ≥0) (x y : Y) : t • HCone.box x y = HCone.box (t • x) (t • y) :=
  HCone.smul_box t x y
theorem hc_box_self (s t : ℝ≥0) (x : Y) : HCone.box (s • x) (t • x) = (s + t) • x :=
  HCone.smul_box_smul s t x
theorem hc_norm_box (x y : Y) : HCone.ip (HCone.box x y) (HCone.box x y) =
    HCone.ip x x + HCone.ip y y + 2 * HCone.ip x y := by
  rw [HCone.coneInner_self, HCone.coneInner_self, HCone.coneInner_self, HCone.nrm_box_sq]
theorem hc_box_lip (x y y' : Y) : dist (HCone.box x y) (HCone.box x y') ≤ dist y y' := by
  simpa only [dist_self, zero_add] using HCone.dist_box x y x y'
end HC

@[reducible] noncomputable def BoxCone.ofSub {Y : Type*} [MetricSpace Y] [HCone Y] [Hadamard Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, HCone.box x y ∈ S) :
    BoxCone S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨HCone.box x.1 y.1, hb _ x.2 _ y.2⟩
  ip x y := HCone.ip x.1 y.1
  ip_comm x y := hadamardCone_inner_comm x.1 y.1
  dist_sq x y := hc_dist_sq x.1 y.1
  zero_smul' x := Subtype.ext (HCone.zero_smul' x.1)
  ip_smul t x y := hadamardCone_inner_smul_left t x.1 y.1
  inner_add_le_box z x y := HCone.coneInner_box_superadditive z.1 x.1 y.1
  box_comm x y := Subtype.ext (hc_box_comm x.1 y.1)
  box_zero x := Subtype.ext (hc_box_zero x.1)
  smul_box t x y := Subtype.ext (hc_smul_box t x.1 y.1)
  box_self s t x := Subtype.ext (hc_box_self s t x.1)
  norm_box x y := hc_norm_box x.1 y.1
  box_lip x y y' := hc_box_lip x.1 y.1 y'.1

namespace BoxCone
variable {X : Type*} [BoxCone X]
@[simp] theorem cone_inner_zero_left (x : X) : ip 0 x = 0 := by
  rw [← zero_smul' x, ip_smul, NNReal.coe_zero, zero_mul]
@[simp] theorem cone_inner_zero_right (x : X) : ip x 0 = 0 := by rw [ip_comm, cone_inner_zero_left]
theorem nrm_sq (x : X) : nrm x ^ 2 = ip x x := by
  rw [dist_sq, cone_inner_zero_right, cone_inner_zero_right, mul_zero, add_zero, sub_zero]
@[simp] theorem smul_zero' (t : ℝ≥0) : t • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
theorem cone_inner_smul_right (t : ℝ≥0) (x y : X) : ip x (t • y) = t * ip x y := by rw [ip_comm, ip_smul, ip_comm]
theorem cone_inner_eq_polarization (x y : X) : ip x y = (nrm x ^ 2 + nrm y ^ 2 - dist x y ^ 2) / 2 := by
  rw [nrm_sq, nrm_sq, dist_sq]
  ring
theorem abs_cone_inner_le (x y : X) : |ip x y| ≤ nrm x * nrm y := by
  have h₁ : dist x y ≤ nrm x + nrm y := dist_triangle_right x y 0
  have h₂ : |nrm x - nrm y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄
  rw [cone_inner_eq_polarization, abs_le]
  constructor <;> linarith
theorem dist_smul (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq, dist_sq]
  simp only [ip_smul, cone_inner_smul_right]
  ring
theorem nrm_smul (t : ℝ≥0) (x : X) : nrm (t • x) = t * nrm x := by
  rw [nrm, nrm, ← dist_smul, smul_zero']
theorem dist_smul_smul (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * nrm x := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, dist_sq, nrm_sq]
  simp only [ip_smul, cone_inner_smul_right]
  ring
theorem lipschitz_cone_inner_sub_le_norm_mul_dist (x y y' : X) : ip x y - ip x y' ≤ nrm x * dist y y' := by
  have far : ∀ t : ℝ≥0, t * (2 * (ip x y - ip x y' - nrm x * dist y y')) ≤
      ip y y + 2 * nrm y * dist y y' + dist y y' ^ 2 := fun t => by
    have h₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle (t • x) y y') 2
    have h₂ : dist (t • x) y ≤ t * nrm x + nrm y := nrm_smul t x ▸ dist_triangle_right (t • x) y 0
    have h₃ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := y) (y := y'))
    have h₄ : 0 ≤ ip y' y' := nrm_sq y' ▸ sq_nonneg _
    rw [add_sq, dist_sq (t • x) y, dist_sq (t • x) y', ip_smul t x y, ip_smul t x y'] at h₁
    linarith
  by_contra h
  have hpos : 0 < 2 * (ip x y - ip x y' - nrm x * dist y y') := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt
    ((ip y y + 2 * nrm y * dist y y' + dist y y' ^ 2) / (2 * (ip x y - ip x y' - nrm x * dist y y')))
  rw [div_lt_iff₀ hpos] at ht
  exact absurd (far t) (not_le.2 ht)
theorem box_lip₂ (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle _ (x' ⊞ y) _).trans (add_le_add ?_ (box_lip x' y y'))
  rw [box_comm x y, box_comm x' y]
  exact box_lip y x x'
theorem dist_box_le (x y : X) : dist x (x ⊞ y) ≤ nrm y := by
  simpa only [box_zero, dist_comm (0 : X) y] using box_lip x 0 y
theorem cn (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have h := inner_add_le_box z x y
  simp only [dist_sq, ip_smul, cone_inner_smul_right, norm_box]
  push_cast
  linarith
theorem continuous_cone_inner : Continuous fun p : X × X => ip p.1 p.2 := by
  simp only [cone_inner_eq_polarization]
  fun_prop
theorem continuous_box : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => box_lip₂ q.1 p.1 q.2 p.2) ?_
  exact (by fun_prop : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2).tendsto' p 0 (by simp)
theorem continuous_smul' : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  simp only [dist_smul, dist_smul_smul]
  exact (by fun_prop : Continuous fun q : ℝ≥0 × X =>
    q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * nrm p.2).tendsto' p 0 (by simp)
end BoxCone

structure FlatChart (X : Type*) [BoxCone X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  comb_add : ∀ a b, comb (a + b) = comb a ⊞ comb b
  comb_smul : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  innerComb : ∀ a b, ip (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace FlatChart
variable {X : Type*} [BoxCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : FlatChart X ι Γ)
theorem comb_zero : c.comb 0 = 0 := by
  rw [← BoxCone.zero_smul' (c.comb 0), ← c.comb_smul, smul_zero]
theorem dist_comb_sq (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  rw [BoxCone.dist_sq, two_mul]
  nth_rw 2 [BoxCone.ip_comm (c.comb a) (c.comb b)]
  simp only [c.innerComb, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem continuous_comb : Continuous c.comb := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.dist_comb_sq, Real.sqrt_sq dist_nonneg]
  rw [h]
  exact (by fun_prop : Continuous fun a : ι → ℝ≥0 =>
    √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j))).tendsto' b 0 (by simp)
theorem inner_comb_sum {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    ip (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * ip (c.comb (e k)) (c.comb a) := by
  simp only [c.innerComb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem exists_span {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : FlatChart X κ fun k l => ip (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k), fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, fun _ => rfl, fun k => ?_⟩
  · simp only [← c.comb_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [← c.comb_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  · rw [c.inner_comb_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [BoxCone.ip_comm, c.inner_comb_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [BoxCone.ip_comm]
    ring
  · simp [Pi.single_apply]
end FlatChart

end AbcFoundations.Heights
