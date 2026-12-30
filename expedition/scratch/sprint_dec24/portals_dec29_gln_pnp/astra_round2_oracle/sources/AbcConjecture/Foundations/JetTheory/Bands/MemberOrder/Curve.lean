module

public import AbcConjecture.Foundations.JetTheory.Bands.Star.Curve

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MemberOrder
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → FiberFiltration M} {d m : ℝ} {φ w η : StrongCurve₂ p M}

theorem inner_le_con_sub_con {s : OnePoint K} {z z' : FiberFiltration M} {ξ : StrongCurve₂ p M}
    (h : dist z z' ^ 2 + nrm ξ ^ 2 ≤ 2 * (CurveFiltration.con s z' ξ - CurveFiltration.con s z ξ)) (η : StrongCurve₂ p M) :
    ip ξ η ≤ CurveFiltration.con s z' η - CurveFiltration.con s z η := by
  simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)] using CurveFiltration.con_ray_err ξ η s z z'

theorem deg_nonpos (h₀ : nrm (hC p N z₀) = 0) (hη : η.HasFiniteCurveDegree) : CurveFiltration.Deg N z₀ η ≤ 0 := by
  simpa [nrm_eq_zero.1 h₀] using (isHarderNarasimhan_strongCurve p N z₀).le η hη

theorem deg_sub_deg (N : Finset (OnePoint K)) (x y : OnePoint K → FiberFiltration M) (η : StrongCurve₂ p M) :
    CurveFiltration.Deg N x η - CurveFiltration.Deg N y η = ∑ v ∈ N, (CurveFiltration.con v (x v) η - CurveFiltration.con v (y v) η) := by
  rw [Finset.sum_sub_distrib, CurveFiltration.Deg, CurveFiltration.Deg]
  ring

theorem le_con_through (hw : Through N y m w) {v} (hv : v ∈ N) (z : FiberFiltration M) :
    m ^ 2 - dist (y v) z * m ≤ CurveFiltration.con v z w := by
  have := CurveFiltration.con_lip w v (y v) z
  rw [hw.con v hv, hw.norm] at this
  linarith
theorem mul_inner_le_con_smul (hw : Through N y m w) {v} (hv : v ∈ N) (hn : nrm (y v) = m) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (η : StrongCurve₂ p M) : θ * ip w η ≤ CurveFiltration.con v (θ • y v) η := by
  have hθ' : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (y v) (θ • y v) = (1 - θ) * m := by
    have := dist_ray 1 θ (y v)
    rwa [one_smul, NNReal.coe_one, abs_of_nonneg (by linarith), ← nrm, hn] at this
  have h₁ := mul_le_mul_of_nonneg_left (hd ▸ le_con_through hw hv (θ • y v)) θ.coe_nonneg
  have h₂ := inner_le_con_sub_con (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, ← nrm, nrm_smul, nrm_smul, hn, hw.norm, CurveFiltration.con_zero_left, CurveFiltration.con_smul]
    nlinarith) η
  rwa [coneInner_smul_left, CurveFiltration.con_zero_left, sub_zero] at h₂

structure Dir (N : Finset (OnePoint K)) (z₀ x : OnePoint K → FiberFiltration M) (d : ℝ) (φ : StrongCurve₂ p M) : Prop where
  semi : nrm (hC p N z₀) = 0
  far : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.HasFiniteCurveDegree
  norm : nrm φ = d
  deg : CurveFiltration.Deg N z₀ φ = 0
  slope : ∀ v ∈ N, CurveFiltration.con v (x v) φ - CurveFiltration.con v (z₀ v) φ = d ^ 2

theorem exists_dir (hN : 0 < N.card) (h₀ : nrm (hC p N z₀) = 0) (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d)
    (hS : nrm (hC p N x) = N.card * d) : ∃ φ : StrongCurve₂ p M, Dir N z₀ x d φ := by
  have hk : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have H := isHarderNarasimhan_strongCurve p N x
  set φ := (N.card : ℝ≥0)⁻¹ • hC p N x with hφ
  have fin : φ.HasFiniteCurveDegree := H.fin.smul _
  have norm : nrm φ = d := by
    rw [hφ, nrm_smul, hS]
    push_cast
    field_simp
  have top : CurveFiltration.Deg N x φ = N.card * d ^ 2 := by
    rw [hφ, CurveFiltration.Deg_smul, H.eq, hS]
    push_cast
    field_simp
  have le : ∀ v ∈ N, CurveFiltration.con v (x v) φ - CurveFiltration.con v (z₀ v) φ ≤ d ^ 2 := fun v hv => by
    simpa only [dist_comm (x v), hd v hv, norm, ← pow_two] using CurveFiltration.con_lip φ v (x v) (z₀ v)
  have sum := Finset.sum_le_sum le
  have low := deg_nonpos h₀ fin
  have diff := deg_sub_deg N x z₀ φ
  have const : ∑ _v ∈ N, d ^ 2 = N.card * d ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨φ, h₀, hd, fin, norm, by linarith, (Finset.sum_eq_sum_iff_of_le le).1 (by linarith)⟩

namespace Dir
variable (h : Dir N z₀ x d φ)
include h

theorem ray {v} (hv : v ∈ N) (η : StrongCurve₂ p M) : ip φ η ≤ CurveFiltration.con v (x v) η - CurveFiltration.con v (z₀ v) η :=
  inner_le_con_sub_con (by rw [h.far v hv, h.norm, h.slope v hv, two_mul]) η

theorem hC_geo {θ : ℝ≥0} (hθ : θ ≤ 1) : hC p N (fun v => geo (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have H := isHarderNarasimhan_strongCurve p N fun v => geo (z₀ v) (x v) θ
  have norm := H.dist_le (isHarderNarasimhan_strongCurve p N z₀)
  rw [nrm_eq_zero.1 h.semi, ← nrm, Finset.sum_congr rfl (g := fun _ => θ * d) fun v hv => by
    rw [dist_comm, dist_geo_left _ _ mem, h.far v hv], Finset.sum_const, nsmul_eq_mul] at norm
  have deg := deg_sub_deg N (fun v => geo (z₀ v) (x v) θ) z₀ φ
  have rise := Finset.sum_le_sum (s := N) (f := fun _ => θ * d ^ 2)
    (g := fun v => CurveFiltration.con v (geo (z₀ v) (x v) θ) φ - CurveFiltration.con v (z₀ v) φ) fun v hv => by
      have := CurveFiltration.con_concave φ v (z₀ v) (x v) θ mem
      rw [← h.slope v hv]
      linarith
  rw [← deg, h.deg, sub_zero, Finset.sum_const, nsmul_eq_mul] at rise
  refine (H.eq_of_le (h.fin.smul _) ?_).symm
  rw [CurveFiltration.Deg_smul, nrm_smul, h.norm]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left rise (show 0 ≤ (N.card : ℝ) * θ by positivity)
  have h₂ := pow_le_pow_left₀ (nrm_nonneg _) norm 2
  nlinarith

theorem le_two_mul_inner_add (hN : 0 < N.card) (hw : Through N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0}
    (h0 : 0 < θ) (hθ : θ ≤ 1) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * ip w φ + θ * d ^ 2 := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have up := (isHarderNarasimhan_strongCurve p N fun v => geo (z₀ v) (x v) θ).le w hw.fin
  rw [h.hC_geo hθ, coneInner_smul_right, CurveFiltration.Deg, hw.dg] at up
  have low := Finset.sum_le_sum (s := N)
    (f := fun _ => 2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2 + θ * (α ^ 2 * m ^ 2 + d ^ 2 - r - θ * d ^ 2))
    (g := fun v => 2 * α * CurveFiltration.con v (geo (z₀ v) (x v) θ) w) fun v hv => by
      have h₁ := mul_le_mul_of_nonneg_left (le_con_through hw hv (geo (z₀ v) (x v) θ)) hα.le
      have h₂ := dist_geodesic_sq_le (z₀ v) (x v) (y v) mem
      rw [hy v hv, hr v hv, h.far v hv] at h₂
      nlinarith [sq_nonneg (dist (y v) (geo (z₀ v) (x v) θ) - α * m)]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at low
  have pos : (0 : ℝ) < N.card * θ := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  push_cast at up
  have up' := mul_le_mul_of_nonneg_left up (show 0 ≤ 2 * α by positivity)
  have e : N.card * (2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2) = 2 * α * (2 * m ^ 2) := by
    linear_combination (-2 * α * m ^ 2) * hk
  nlinarith

theorem le_two_mul_inner_of_dist_sq_eq (hN : 0 < N.card) (hw : Through N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * ip w φ := by
  have lim : Tendsto (fun θ : ℝ≥0 => 2 * α * ip w φ + θ * d ^ 2) (𝓝[>] 0) (𝓝 (2 * α * ip w φ)) := by
    refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ≥0))] with θ hθ
  exact h.le_two_mul_inner_add hN hw hα hk hy hr hθ.1 hθ.2
end Dir

theorem two_nodes_fib {a b : OnePoint K} (hab : a ≠ b) (u u' : FiberFiltration M) (hη : η.HasFiniteCurveDegree) (c : OnePoint K) :
    CurveFiltration.con a u η + CurveFiltration.con b u' η - η.dg ≤ ip (η.fib c) (u ⊞₂ u') := by
  simpa only [CurveFiltration.cst_fib] using (two_nodes p hab u u' hη).trans (CurveFiltration.inner_le_inner_fiber η _ c)

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : Dir N (fun v => β • y v) x d φ) (hw : Through N y m w)
  (hy : ∀ v ∈ N, nrm (y v) = m) (hx : ∀ v ∈ N, nrm (x v) ^ 2 = f) (ht : ∀ v ∈ N, ip (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem dist_foot {v} (hv : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := dist_ray 1 β (y v)
  rwa [one_smul, NNReal.coe_one, ← nrm, hy v hv] at this
include h hy hx ht
private theorem Dir.sq_eq {v} (hv : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  rw [← h.far v hv, dist_sq_eq, nrm_smul, coneInner_smul_left, hy v hv, hx v hv, ht v hv]
  ring
include hw
private theorem Dir.le_abs_one_sub_mul_inner {v} (hv : v ∈ N) (hα : 0 < |1 - (β : ℝ)|) (hk : N.card * |1 - (β : ℝ)| = N.card - 2) :
    (1 - β) * (t - β * m ^ 2) ≤ |1 - (β : ℝ)| * ip w φ := by
  have h₁ := h.le_two_mul_inner_of_dist_sq_eq (Finset.card_pos.2 ⟨v, hv⟩) hw hα hk (fun v hv => dist_foot hy hv) (r := m ^ 2 + f - 2 * t)
    fun v hv => by rw [dist_sq_eq, hy v hv, hx v hv, ht v hv]
  rw [sq_abs, h.sq_eq hy hx ht hv] at h₁
  linarith

theorem Dir.lower (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ ip (y c) (x a ⊞₂ y b) := by
  have pos : 0 < (β : ℝ) - 1 := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm, abs_of_pos pos]
  have prod := h.le_abs_one_sub_mul_inner hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
  rw [abs] at prod
  have prod' : β * m ^ 2 - t ≤ ip w φ := le_of_mul_le_mul_left (by linarith) pos
  have foot := le_con_through hw ha (β • y a)
  rw [dist_foot hy ha, abs] at foot
  have ray := h.ray ha w
  have two := two_nodes_fib hab (x a) (y b) hw.fin c
  rw [hw.con b hb, hw.dg, hw.fib hc (hy c hc)] at two
  rw [coneInner_comm] at ray
  linarith

theorem Dir.upper (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ ip (x c) (y a ⊞₂ x b) := by
  have pos : 0 < 1 - (β : ℝ) := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = 1 - β := abs_of_pos pos
  have foot : ∀ v ∈ N, β * m ^ 2 ≤ CurveFiltration.con v (β • y v) w := fun v hv => by
    simpa only [coneInner_self, hw.norm] using mul_inner_le_con_smul hw hv (hy v hv) hβ.le w
  have prod : ip w φ = t - β * m ^ 2 := by
    have low := h.le_abs_one_sub_mul_inner hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
    rw [abs] at low
    have up := h.ray ha w
    have fib := CurveFiltration.con_le_fib w a (x a)
    rw [hw.fib ha (hy a ha), coneInner_comm, ht a ha] at fib
    rw [coneInner_comm] at up
    exact le_antisymm (by linarith [foot a ha]) (le_of_mul_le_mul_left low pos)
  have sq := h.sq_eq hy hx ht ha
  set Φ := φ ⊞₂ β • w
  have fin : Φ.HasFiniteCurveDegree := h.fin.box (hw.fin.smul β)
  have norm : nrm Φ ^ 2 = f := by
    rw [nrm_box_sq, nrm_smul, coneInner_smul_right, coneInner_comm, prod, h.norm, hw.norm, sq]
    ring
  have wΦ : t ≤ ip w Φ := by
    have := coneInner_box_superadditive w φ (β • w)
    rw [coneInner_smul_right, coneInner_self, hw.norm] at this
    linarith
  have φΦ : f - β * t ≤ ip φ Φ := by
    have := coneInner_box_superadditive φ φ (β • w)
    rw [coneInner_smul_right, coneInner_self, h.norm, coneInner_comm φ w, prod, sq] at this
    linarith
  have le : ∀ v ∈ N, 2 * ip (x v) (Φ.fib v) = 2 * f - dist (x v) (Φ.fib v) ^ 2 := fun v hv => by
    rw [dist_sq_eq, CurveFiltration.nrm_fib, norm, hx v hv]
    ring
  have low : ∀ v ∈ N, f ≤ CurveFiltration.con v (x v) Φ := fun v hv => by
    linarith [h.ray hv Φ, mul_inner_le_con_smul hw hv (hy v hv) hβ.le Φ, mul_le_mul_of_nonneg_left wΦ β.coe_nonneg]
  have fib : Φ.fib c = x c := by
    refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
    linarith [le c hc, low c hc, CurveFiltration.con_le_fib Φ c (x c)]
  have dg : Φ.dg ≤ 2 * t := by
    have h₁ := CurveFiltration.Deg_box N (fun v => β • y v) h.fin (hw.fin.smul β)
    have h₂ := Finset.sum_le_sum foot
    have h₃ := Finset.sum_le_sum (s := N) (f := fun v => CurveFiltration.con v (β • y v) Φ) (g := fun _ => β * t) fun v hv => by
      linarith [h.ray hv Φ, le v hv, CurveFiltration.con_le_fib Φ v (x v), sq_nonneg (dist (x v) (Φ.fib v))]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hk] at h₂ h₃
    rw [h.deg, CurveFiltration.Deg_smul, CurveFiltration.Deg, CurveFiltration.Deg, hw.dg] at h₁
    linarith [mul_nonneg β.coe_nonneg (sub_nonneg.2 h₂)]
  have top := mul_inner_le_con_smul hw ha (hy a ha) le_rfl Φ
  have two := two_nodes_fib hab (y a) (x b) fin c
  rw [one_smul, NNReal.coe_one, one_mul] at top
  rw [fib] at two
  linarith [low b hb]
end Order

end AbcFoundations.JetTheory.MemberOrder
