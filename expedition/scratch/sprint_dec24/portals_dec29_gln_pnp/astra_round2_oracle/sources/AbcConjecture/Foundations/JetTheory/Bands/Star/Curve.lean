module

public import AbcConjecture.Foundations.JetTheory.Bands.GroupActions
public import AbcConjecture.Foundations.HarderNarasimhan.StrongCurve

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → FiberFiltration M} {n n' : ℝ} {w w' : StrongCurve₂ p M}

structure IsStar (N : Finset (OnePoint K)) (z : OnePoint K → FiberFiltration M) (n : ℝ) : Prop where
  opp : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → Fil.Opp (z a) (z b)
  norm : ∀ a ∈ N, nrm (z a) = n
omit [Infinite K] in
theorem IsStar.mono (h : IsStar N z n) (hT : T ⊆ N) : IsStar T z n :=
  ⟨fun a ha b hb => h.opp a (hT ha) b (hT hb), fun a ha => h.norm a (hT ha)⟩

theorem IsStar.nrm_hC_le (h : IsStar N z n) (h2 : 2 ≤ N.card) : nrm (hC p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, ha, hb]
  set u : OnePoint K → FiberFiltration M := fun v => if v ∈ ({a, b} : Finset (OnePoint K)) then z v else 0 with hu
  have zero : hInf p N u a = 0 := by
    rw [hInf_subset p u a sub fun v _ hv => ite_eq_right hv, hInf_pair p u a hab]
    simpa [hu, Fil.Opp] using h.opp a ha b hb hab
  have lip := hInf_lip p N z u a
  rw [zero, ← Finset.sum_sdiff sub] at lip
  have h₁ : ∑ v ∈ N \ {a, b}, dist (z v) (u v) = (N.card - 2) * n := by
    rw [Finset.sum_congr rfl (g := fun _ => n) fun v hv => ?_, Finset.sum_const, Finset.card_sdiff_of_subset sub,
      Finset.card_pair hab, nsmul_eq_mul, Nat.cast_sub h2, Nat.cast_ofNat]
    rw [Finset.mem_sdiff] at hv
    rw [hu]
    exact (congrArg (dist (z v)) (ite_eq_right hv.2)).trans (h.norm v hv.1)
  have h₂ : ∑ v ∈ ({a, b} : Finset (OnePoint K)), dist (z v) (u v) = 0 :=
    Finset.sum_eq_zero fun v hv => dist_eq_zero.2 (ite_eq_left hv).symm
  rw [nrm_hC p N z a]
  change dist _ _ ≤ _
  linarith

theorem con_add_con_le_degree {a b : OnePoint K} (hab : a ≠ b) {x y : FiberFiltration M} (h : Fil.Opp x y) {ξ : StrongCurve₂ p M}
    (hξ : ξ.HasFiniteCurveDegree) : CurveFiltration.con a x ξ + CurveFiltration.con b y ξ ≤ ξ.dg := by
  have h₁ := two_nodes p hab x y hξ
  have h₀ : CurveFiltration.cst (Lev.frob K p) (0 : FiberFiltration M) = 0 := by
    simpa using CurveFiltration.cst_smul (Λ := Lev.frob K p) (0 : FiberFiltration M) 0
  rw [show x ⊞₂ y = 0 from h, h₀, coneInner_zero_right] at h₁
  linarith

theorem con_le_nrm (s : OnePoint K) (x : FiberFiltration M) (ξ : StrongCurve₂ p M) : CurveFiltration.con s x ξ ≤ nrm x * nrm ξ :=
  (CurveFiltration.con_le_fib ξ s x).trans ((le_abs_self _).trans (CurveFiltration.nrm_fib ξ s ▸ abs_coneInner_le _ _))

theorem curveDegree_smul (a : ℝ≥0) (ξ : StrongCurve₂ p M) : CurveFiltration.dg (a • ξ) = a * ξ.dg := by
  rw [CurveFiltration.dg, CurveFiltration.integratedDegree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, CurveFiltration.dg]

structure Through (N : Finset (OnePoint K)) (z : OnePoint K → FiberFiltration M) (n : ℝ) (w : StrongCurve₂ p M) : Prop where
  fin : w.HasFiniteCurveDegree
  norm : nrm w = n
  con : ∀ v ∈ N, CurveFiltration.con v (z v) w = n ^ 2
  dg : w.dg = 2 * n ^ 2
theorem Through.mono (h : Through N z n w) (hT : T ⊆ N) : Through T z n w :=
  ⟨h.fin, h.norm, fun v hv => h.con v (hT hv), h.dg⟩
theorem Through.deg (h : Through N z n w) : CurveFiltration.Deg N z w = (N.card - 2) * n ^ 2 := by
  rw [CurveFiltration.Deg, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring
theorem Through.fib (h : Through N z n w) {v} (hv : v ∈ N) (hn : nrm (z v) = n) : w.fib v = z v := by
  have h₁ := CurveFiltration.con_le_fib w v (z v)
  have h₂ := dist_sq_eq (z v) (w.fib v)
  rw [h.con v hv] at h₁
  rw [CurveFiltration.nrm_fib, hn, h.norm] at h₂
  exact (dist_le_zero.1 (by nlinarith [dist_nonneg (x := z v) (y := w.fib v)])).symm

private theorem IsStar.con_eq (h : IsStar N z n) (h3 : 3 ≤ N.card) (hS : nrm (hC p N z) = (N.card - 2) * n)
    {v} (hv : v ∈ N) : CurveFiltration.con v (z v) (hC p N z) = n * nrm (hC p N z) := by
  classical
  have H := isHarderNarasimhan_strongCurve p N z
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (N.erase v).card by
    rw [Finset.card_erase_of_mem hv]; omega)
  have haN := Finset.mem_of_mem_erase ha
  have hbN := Finset.mem_of_mem_erase hb
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, haN, hbN]
  have le : ∀ u ∈ N \ {a, b}, CurveFiltration.con u (z u) (hC p N z) ≤ n * nrm (hC p N z) := fun u hu =>
    h.norm u (Finset.mem_sdiff.1 hu).1 ▸ con_le_nrm u (z u) _
  have pair := con_add_con_le_degree hab (h.opp a haN b hbN hab) H.fin
  have eq := H.eq
  rw [CurveFiltration.Deg, ← Finset.sum_sdiff sub, Finset.sum_pair hab] at eq
  have card : ((N \ {a, b}).card : ℝ) = N.card - 2 := by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_pair hab, Nat.cast_sub (by omega), Nat.cast_ofNat]
  refine (Finset.sum_eq_sum_iff_of_le le).1 (le_antisymm (Finset.sum_le_sum le) ?_) v ?_
  · rw [Finset.sum_const, nsmul_eq_mul, card, ← mul_assoc, ← hS]
    nlinarith
  · simp [hv, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hb).symm]

theorem IsStar.exists_through (h : IsStar N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ nrm (hC p N z)) :
    ∃ w : StrongCurve₂ p M, Through N z n w := by
  have H := isHarderNarasimhan_strongCurve p N z
  have eS := le_antisymm (h.nrm_hC_le (p := p) (by omega)) hS
  have pos : (0 : ℝ) < N.card - 2 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    linarith
  have con := fun v hv => h.con_eq h3 eS (v := v) hv
  have dg : (hC p N z).dg = 2 * n * nrm (hC p N z) := by
    have eq := H.eq
    rw [CurveFiltration.Deg, Finset.sum_congr rfl con, Finset.sum_const, nsmul_eq_mul, eS] at eq
    rw [eS]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = ((N.card : ℝ) - 2)⁻¹ := ⟨⟨_, inv_nonneg.2 pos.le⟩, rfl⟩
  refine ⟨c • hC p N z, H.fin.smul c, ?_, fun v hv => ?_, ?_⟩
  · rw [nrm_smul, eS, hc]; field_simp
  · rw [CurveFiltration.con_smul, con v hv, eS, hc]; field_simp
  · rw [curveDegree_smul, dg, eS, hc]; field_simp

theorem sq_le_nrm_hC {ξ : StrongCurve₂ p M} (hξ : ξ.HasFiniteCurveDegree) (c : ℝ≥0) {r : ℝ} (h₁ : nrm ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ CurveFiltration.Deg N z ξ) : c ^ 2 * r ≤ nrm (hC p N z) ^ 2 := by
  have h := (isHarderNarasimhan_strongCurve p N z).strong (hξ.smul c)
  rw [CurveFiltration.Deg_smul, nrm_smul] at h
  nlinarith [mul_le_mul_of_nonneg_left h₂ c.2, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ)),
    sq_nonneg (dist (c • ξ) (hC p N z))]

theorem Through.hC_eq (hw : Through N z n w) (h : IsStar N z n) (h2 : 2 ≤ N.card) :
    hC p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat]
  refine ((isHarderNarasimhan_strongCurve p N z).eq_of_le (hw.fin.smul _) ?_).symm
  rw [CurveFiltration.Deg_smul, nrm_smul, hc, hw.deg, hw.norm]
  nlinarith [h.nrm_hC_le (p := p) h2, nrm_nonneg (hC p N z)]

theorem Through.ray (hw : Through N z n w) {v} (hv : v ∈ N) (hn : nrm (z v) = n) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : StrongCurve₂ p M) : (1 - θ) * ip w η ≤ CurveFiltration.con v (z v) η - CurveFiltration.con v (θ • z v) η := by
  have hθ' : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (θ • z v) (z v) = (1 - θ) * n := by
    have := dist_ray θ 1 (z v)
    rwa [one_smul, NNReal.coe_one, abs_sub_comm, abs_of_nonneg (by linarith), ← nrm, hn] at this
  have h₁ := con_le_nrm v (θ • z v) w
  rw [nrm_smul, hn, hw.norm] at h₁
  have h₂ := CurveFiltration.con_ray w η v (θ • z v) (z v) (by rw [hd, hw.norm, hw.con v hv]; linarith)
  rw [hd, hw.norm] at h₂
  exact le_of_mul_le_mul_left (by linarith) h0

theorem Through.deg_smul_le (hw : Through N z n w) (h : IsStar N z n) (h2 : 2 ≤ N.card) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) {η : StrongCurve₂ p M} (hη : η.HasFiniteCurveDegree) :
    CurveFiltration.Deg N (fun v => θ • z v) η ≤ (N.card * θ - 2) * ip w η := by
  have h₁ := (isHarderNarasimhan_strongCurve p N z).le η hη
  rw [hw.hC_eq h h2, coneInner_smul_right, NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat, coneInner_comm] at h₁
  have h₂ := Finset.sum_le_sum fun v hv => hw.ray hv (h.norm v hv) h0 hθ η
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at h₂
  rw [CurveFiltration.Deg] at h₁ ⊢
  linarith

theorem IsStar.nrm_hC_foot (h : IsStar N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ nrm (hC p N z))
    {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) : nrm (hC p N fun v => θ • z v) = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  rcases (h.norm a ha ▸ nrm_nonneg (z a) : 0 ≤ n).eq_or_lt with h0 | h0
  · refine le_antisymm ?_ (nrm_nonneg _)
    rw [nrm_hC p N _ a]
    refine (nrm_hInf_le p N _ a).trans (Finset.sum_eq_zero fun v hv => ?_).le
    rw [nrm_smul, h.norm v hv, ← h0, mul_zero]
  obtain ⟨w, hw⟩ := h.exists_through h3 hS
  have hθ1 : θ ≤ 1 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    have : (θ : ℝ) ≤ 1 := by nlinarith [θ.2]
    exact_mod_cast this
  have H := isHarderNarasimhan_strongCurve p N fun v => θ • z v
  have h₁ := hw.deg_smul_le h (by omega) h0 hθ1 H.fin
  rw [H.eq, hθ, sub_self, zero_mul] at h₁
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))

theorem Through.inner_const_curve_nonneg_of_isStar (hw : Through N z n w) (h : IsStar N z n) (h3 : 3 ≤ N.card) {y : FiberFiltration M}
    (hy : 0 ≤ ∑ v ∈ N, ip (z v) y) : 0 ≤ ip (CurveFiltration.cst _ y) w := by
  have h₁ := (isHarderNarasimhan_strongCurve p N z).le (CurveFiltration.cst _ y) (by rw [CurveFiltration.HasFiniteCurveDegree, CurveFiltration.curveDegree_const]; exact ENNReal.zero_ne_top)
  rw [CurveFiltration.Deg_cst, hw.hC_eq h (by omega), coneInner_smul_right] at h₁
  have pos : (0 : ℝ) < ((N.card - 2 : ℕ) : ℝ≥0) := by
    rw [NNReal.coe_natCast]; exact Nat.cast_pos.2 (by omega)
  exact nonneg_of_mul_nonneg_right (hy.trans h₁) pos

private theorem Through.deg_box (hw : Through N z n w) (h : IsStar N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, ip (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ CurveFiltration.Deg N (fun v => z v ⊞₂ z' v) w := by
  rw [← hw.deg, CurveFiltration.Deg, CurveFiltration.Deg]
  refine sub_le_sub_right (Finset.sum_le_sum fun v hv => ?_) _
  have h₁ := hw.inner_const_curve_nonneg_of_isStar h h3 (y := z' v) (Finset.sum_eq_zero fun a ha => h0 a ha v hv).ge
  linarith [CurveFiltration.con_box w v (z v) (z' v)]

theorem Through.sq_le_box (hw : Through N z n w) (hw' : Through N z' n' w') (h : IsStar N z n) (h' : IsStar N z' n')
    (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, ip (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ nrm (hC p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by
    rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [← hc]
  refine sq_le_nrm_hC (hw.fin.box hw'.fin) _ ?_ ?_
  · have h₁ := CurveFiltration.inner_le_inner_fiber w w' a
    rw [hw.fib ha (h.norm a ha), hw'.fib ha (h'.norm a ha), h0 a ha a ha] at h₁
    rw [nrm_box_sq, hw.norm, hw'.norm]
    linarith
  · have h₁ := hw.deg_box h h3 h0
    have h₂ := hw'.deg_box h' h3 fun a ha b hb => (coneInner_comm _ _).trans (h0 b hb a ha)
    simp only [box_comm (z' _)] at h₂
    rw [hc]
    linarith [CurveFiltration.Deg_box N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin]

end AbcFoundations.JetTheory
