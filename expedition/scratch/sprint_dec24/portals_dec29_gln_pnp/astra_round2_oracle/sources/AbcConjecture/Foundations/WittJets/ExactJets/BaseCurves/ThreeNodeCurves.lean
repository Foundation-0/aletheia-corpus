module
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.BaseCurves
open HCone JetTheory HarderNarasimhan

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X]

omit [Hadamard X] in
theorem eq_of_norm_sq_le_inner₂ {u w : X} (h : nrm u ^ 2 ≤ nrm w ^ 2) (h' : nrm w ^ 2 ≤ ip u w) : u = w :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_sq_eq u w]) (sq_nonneg _)))

theorem eq_of_mid {x y : X} {r : ℝ} (hx : nrm x ^ 2 ≤ r) (hy : nrm y ^ 2 ≤ r) (h : r ≤ nrm (Hadamard.mid x y) ^ 2) :
    x = y := by
  have cn := Hadamard.dist_midpoint_sq_le₂ x y 0
  simp only [dist_comm (0 : X)] at cn
  change nrm _ ^ 2 ≤ (nrm x ^ 2 + nrm y ^ 2) / 2 - _ at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem nrm_mid_sq_le {x y : X} {r : ℝ} (hx : nrm x ^ 2 ≤ r) (hy : nrm y ^ 2 ≤ r) :
    nrm (Hadamard.mid x y) ^ 2 ≤ r := by
  have cn := Hadamard.dist_midpoint_sq_le₂ x y 0
  simp only [dist_comm (0 : X)] at cn
  change nrm _ ^ 2 ≤ (nrm x ^ 2 + nrm y ^ 2) / 2 - _ at cn
  linarith [sq_nonneg (dist x y)]

theorem le_inner_mid {z x y : X} {r : ℝ} (hx : r ≤ ip z x) (hy : r ≤ ip z y) : r ≤ ip z (Hadamard.mid x y) := by
  rw [mid_eq_box, coneInner_smul_right]
  push_cast
  linarith [coneInner_box_superadditive z x y]

theorem le_inner_of_dist_le {t u y : X} {δ : ℝ} (h : nrm t ^ 2 ≤ ip t u) (near : dist t y ≤ δ) :
    nrm y ^ 2 - 3 * nrm u * δ - δ ^ 2 ≤ ip u y := by
  have t0 := nrm_nonneg t
  have u0 := nrm_nonneg u
  have δ0 : 0 ≤ δ := dist_nonneg.trans near
  have short : nrm t ≤ nrm u := by
    have := h.trans ((le_abs_self _).trans (abs_coneInner_le t u))
    rcases t0.eq_or_lt with e | pos
    · exact e ▸ u0
    · exact le_of_mul_le_mul_left (by rwa [← pow_two]) pos
  have tri : nrm y ≤ nrm t + δ := (dist_triangle_left y 0 t).trans (by rw [add_comm]; exact add_le_add le_rfl near)
  have sq := pow_le_pow_left₀ (nrm_nonneg y) tri 2
  have lip := (product_sub_product_le u t y).trans (mul_le_mul_of_nonneg_left near u0)
  rw [coneInner_comm u t] at lip
  nlinarith [mul_le_mul_of_nonneg_right short δ0]

omit [Hadamard X] in
theorem norm_sq_le_inner_of_approx {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * nrm w' ^ 2 ≤ ip u w') :
    nrm w ^ 2 ≤ ip u w := by
  have small : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => (div_le_one (by positivity)).2 (by simp)
  choose w' near le using fun n : ℕ => h (1 / (n + 1)) (by positivity) (small n)
  have zero : Tendsto (fun n : ℕ => C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have lim : Tendsto w' atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) near zero)
  have left := (zero.const_sub 1).mul ((lim.dist (tendsto_const_nhds (x := (0 : X)))).pow 2)
  rw [sub_zero, one_mul] at left
  exact le_of_tendsto_of_tendsto' left
    ((continuous_coneInner.tendsto (u, w)).comp (tendsto_const_nhds.prodMk_nhds lim)) le
end Cone

section Curve
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

theorem nrm_hInf_le_mid {z : OnePoint K → M.F} (opp : Fil.Opp (z a) (z c)) (s : OnePoint K) :
    nrm (hInf p {a, b, c} z s) ≤ nrm (z b) := by
  have zero : hInf p {a, b, c} (Function.update z b 0) s = 0 := by
    rw [hInf_subset p _ _ (N := {a, c}) (by simp [Finset.insert_subset_iff]), hInf_pair p _ _ hac,
      Function.update_of_ne hab, Function.update_of_ne hbc.symm, opp]
    intro v hv hv'
    obtain rfl : v = b := by simpa [not_or.1 (show ¬(v = a ∨ v = c) by simpa using hv')] using hv
    exact Function.update_self ..
  have lip := hInf_lip p {a, b, c} z (Function.update z b 0) s
  rw [zero, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, Function.update_of_ne hab,
    Function.update_of_ne hbc.symm, Function.update_self, dist_self, dist_self, zero_add, add_zero] at lip
  exact lip

theorem nrm_hC_le {z z' : OnePoint K → M.F} {V V' : M.F} (hV : Fil.Opp V V') (opp : Fil.Opp (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), Fil.Keeps V V' (z v)) (ha : z' a = z a) (hb : z' b = z b)
    (hc : z' c = z c ⊞₂ V) : nrm (hC p {a, b, c} z') ≤ nrm (V ⊞₂ z b) := by
  have sum : ∀ f : OnePoint K → ℝ, ∑ v ∈ {a, b, c}, f v = f a + (f b + f c) := fun f => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  have keep : hInf p {a, b, c} z' a = hInf p {a, b, c} z a ⊞₂ V := by
    have := hInf_keep p {a, b, c} z a hV hk fun v => if v = c then 1 else 0
    rw [Finset.sum_ite_eq', ite_eq_left (by simp), one_smul] at this
    rw [← this]
    refine hInf_congr p _ _ _ _ fun v hv => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [*]
  have up := hV.ip_add_ip_nonpos (hInf p {a, b, c} z a)
  have pos := hInf_pos p {a, b, c} z a V'
  have ka := (hV.keeps_iff _).1 (hk a (by simp))
  have kb := (hV.keeps_iff _).1 (hk b (by simp))
  have kc := (hV.keeps_iff _).1 (hk c (by simp))
  have ends := opp.ip_add_ip_nonpos V
  have short := pow_le_pow_left₀ (nrm_nonneg _) (nrm_hInf_le_mid p hab hac hbc opp a) 2
  rw [sum] at pos
  rw [coneInner_comm V, coneInner_comm V] at ends
  refine (sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 ?_
  rw [nrm_hC p _ _ a, keep, nrm_box_sq, nrm_box_sq, coneInner_comm V]
  linarith

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem norm_sq_curve_le_inner_curve {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F} (e : ∀ v ∈ N, z' v = z v ⊞₂ r v)
    (pos : ∀ v ∈ N, ∀ s, 0 ≤ ip (r v) (hInf p N z s)) : nrm (hC p N z) ^ 2 ≤ ip (hC p N z) (hC p N z') := by
  have H := isHarderNarasimhan_strongCurve p N z
  refine H.eq.ge.trans (le_trans ?_ ((isHarderNarasimhan_strongCurve p N z').le _ H.fin))
  refine sub_le_sub_right (Finset.sum_le_sum fun v hv => ?_) _
  have rest : 0 ≤ ip (CurveFiltration.cst _ (r v)) (hC p N z) :=
    ge_of_tendsto' (CurveFiltration.tendsto_inner_fiber_cofinite _ _) fun s => by rw [CurveFiltration.cst_fib, hC_fib]; exact pos v hv s
  rw [e v hv]
  linarith [CurveFiltration.con_box (hC p N z) v (z v) (r v)]
end Curve

section Nodes
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} (a b c : M.F)

theorem zero_ne_one : ((0 : Kb p) : OnePoint (Kb p)) ≠ ((1 : Kb p) : OnePoint (Kb p)) :=
  fun e => _root_.zero_ne_one (OnePoint.coe_injective e)
theorem labelsAtZeroOneInfty_zero : labelsAtZeroOneInfty a b c ((0 : Kb p) : OnePoint (Kb p)) = a := ite_eq_left rfl
theorem labelsAtZeroOneInfty_one : labelsAtZeroOneInfty a b c ((1 : Kb p) : OnePoint (Kb p)) = b := by
  rw [labelsAtZeroOneInfty, ite_eq_right zero_ne_one.symm, ite_eq_left rfl]
theorem labelsAtZeroOneInfty_infty : labelsAtZeroOneInfty a b c OnePoint.infty = c := by
  rw [labelsAtZeroOneInfty, ite_eq_right (OnePoint.infty_ne_coe _), ite_eq_right (OnePoint.infty_ne_coe _)]
variable {a b c}
theorem labelsAtZeroOneInfty_prop {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (Kb p)) : P (labelsAtZeroOneInfty a b c v) := by
  unfold labelsAtZeroOneInfty
  split_ifs <;> assumption
theorem labelsAtZeroOneInfty_box (a' b' c' : M.F) (v : OnePoint (Kb p)) :
    labelsAtZeroOneInfty (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = labelsAtZeroOneInfty a b c v ⊞₂ labelsAtZeroOneInfty a' b' c' v := by
  unfold labelsAtZeroOneInfty
  split_ifs <;> rfl

variable {V V' : M.F} (hV : Fil.Opp V V') (ka : Fil.Keeps V V' a) (kb : Fil.Keeps V V' b) (kc : Fil.Keeps V V' c)
include hV ka kb kc
theorem nrm_labelsAtZeroOneInfty_one (opp : Fil.Opp a c) : nrm (hC p (nodes3 p) (labelsAtZeroOneInfty a b (c ⊞₂ V))) ≤ nrm (V ⊞₂ b) := by
  classical
  have := nrm_hC_le p zero_ne_one (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := labelsAtZeroOneInfty a b c)
    (z' := labelsAtZeroOneInfty a b (c ⊞₂ V)) hV (by rwa [labelsAtZeroOneInfty_zero, labelsAtZeroOneInfty_infty]) (fun v _ => labelsAtZeroOneInfty_prop ka kb kc v)
    (by rw [labelsAtZeroOneInfty_zero, labelsAtZeroOneInfty_zero]) (by rw [labelsAtZeroOneInfty_one, labelsAtZeroOneInfty_one]) (by rw [labelsAtZeroOneInfty_infty, labelsAtZeroOneInfty_infty])
  rw [labelsAtZeroOneInfty_one] at this
  convert this
  ext v
  simp [nodes3]
theorem nrm_labelsAtZeroOneInfty_zero (opp : Fil.Opp b c) : nrm (hC p (nodes3 p) (labelsAtZeroOneInfty a b (c ⊞₂ V))) ≤ nrm (V ⊞₂ a) := by
  classical
  have := nrm_hC_le p zero_ne_one.symm (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := labelsAtZeroOneInfty a b c)
    (z' := labelsAtZeroOneInfty a b (c ⊞₂ V)) hV (by rwa [labelsAtZeroOneInfty_one, labelsAtZeroOneInfty_infty]) (fun v _ => labelsAtZeroOneInfty_prop ka kb kc v)
    (by rw [labelsAtZeroOneInfty_one, labelsAtZeroOneInfty_one]) (by rw [labelsAtZeroOneInfty_zero, labelsAtZeroOneInfty_zero]) (by rw [labelsAtZeroOneInfty_infty, labelsAtZeroOneInfty_infty])
  rw [labelsAtZeroOneInfty_zero] at this
  convert this
  ext v
  simp [nodes3, or_left_comm]
end Nodes

theorem fix_hInf {p : ℕ} [Fact p.Prime] {W : ResData p} {Γ : Type} {Z : NameSampleSpace → Γ} {N : Finset (OnePoint (Kb p))}
    {z : OnePoint (Kb p) → W.M.F} (hz : ∀ v ∈ N, Fix Z (z v)) (s) : Fix Z (hInf p N z s) := fun g hg =>
  (hInf_hom p _ _ _ (W.act.hom g) (W.act_length g Unit)).symm.trans (hInf_congr p _ _ _ _ fun v hv => hz v hv g hg)

end AbcFoundations.WittJets.BaseCurves
