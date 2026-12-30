module

public import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace HCone
variable {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] {n n' x y z : X}
theorem opp_nrm (h : n ⊞₂ n' = 0) : nrm n' = nrm n ∧ ip n n' = -nrm n ^ 2 ∧ dist n n' = 2 * nrm n := by
  have h₁ : nrm n' = nrm n := by rw [← dist_box_self n n', h, nrm]
  have h₂ : ip n n' = -nrm n ^ 2 := by
    have := nrm_box_sq n n'
    rw [h, h₁, nrm_zero] at this
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [← pow_left_inj₀ dist_nonneg (mul_nonneg zero_le_two (nrm_nonneg n)) two_ne_zero, dist_sq_eq, h₁, h₂]
  ring
theorem box_eq_zero_of_ip_le (h : nrm n' = nrm n) (h' : ip n n' ≤ -nrm n ^ 2) : n ⊞₂ n' = 0 := by
  have h₁ : nrm (n ⊞₂ n') ^ 2 ≤ 0 := by rw [nrm_box_sq, h]; linarith
  exact nrm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg _)))
theorem opp_smul (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by rw [← smul_box, h, smul_zero]
theorem ip_add_ip_nonpos_of_box_eq_zero (h : n ⊞₂ n' = 0) (z : X) : ip z n + ip z n' ≤ 0 := by simpa [h] using coneInner_box_superadditive z n n'
theorem Par.symm (h : Par n n' z) : Par n' n z := (add_comm _ _).trans h
theorem par_zero (n n' : X) : Par n n' 0 := by simp [Par]
theorem par_self (h : n ⊞₂ n' = 0) : Par n n' n := by simp [Par, coneInner_self, (opp_nrm h).2.1]
theorem Par.smul (hz : Par n n' z) (a : ℝ≥0) : Par n n' (a • z) := by
  rw [Par, coneInner_smul_left, coneInner_smul_left, ← mul_add, hz, mul_zero]
theorem Par.smul_left (hz : Par n n' z) (a : ℝ≥0) : Par (a • n) (a • n') z := by
  rw [Par, coneInner_smul_right, coneInner_smul_right, ← mul_add, hz, mul_zero]
theorem Par.box (h : n ⊞₂ n' = 0) (hx : Par n n' x) (hy : Par n n' y) : Par n n' (x ⊞₂ y) := by
  have h₁ := coneInner_box_superadditive n x y
  have h₂ := coneInner_box_superadditive n' x y
  rw [coneInner_comm n, coneInner_comm n, coneInner_comm n] at h₁
  rw [coneInner_comm n', coneInner_comm n', coneInner_comm n'] at h₂
  exact le_antisymm (ip_add_ip_nonpos_of_box_eq_zero h _) (by linarith [hx.ge, hy.ge])
theorem isClosed_par (n n' : X) : IsClosed {z | Par n n' z} :=
  isClosed_eq ((continuous_coneInner.comp (.prodMk_left n)).add (continuous_coneInner.comp (.prodMk_left n'))) continuous_const
theorem cconv_par (h : n ⊞₂ n' = 0) : Hadamard.IsClosedConvexNonempty {z | Par n n' z} :=
  ⟨isClosed_par n n', geodesicConvex_of_box (fun a _ hx => Par.smul hx a) fun _ hx _ hy => Par.box h hx hy, 0, par_zero n n'⟩
theorem Par.inner_box_left_of_parallel (h : n ⊞₂ n' = 0) (hx : Par n n' x) (hy : Par n n' y) :
    ip n (x ⊞₂ y) = ip n x + ip n y := by
  have h₁ := coneInner_box_superadditive n' x y
  have h₂ := ip_add_ip_nonpos_of_box_eq_zero h (x ⊞₂ y)
  rw [coneInner_comm n', coneInner_comm n', coneInner_comm n'] at h₁
  refine le_antisymm ?_ (coneInner_box_superadditive n x y)
  rw [coneInner_comm n, coneInner_comm n, coneInner_comm n]
  linarith [hx.ge, hy.ge]
theorem Par.cancel (h : n ⊞₂ n' = 0) (hx : Par n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  obtain ⟨hn, hi, -⟩ := opp_nrm h
  have h₁ : nrm (x ⊞₂ n ⊞₂ n') ^ 2 = nrm x ^ 2 := by
    rw [nrm_box_sq, nrm_box_sq, coneInner_comm _ n', Par.inner_box_left_of_parallel ((box_comm n' n).trans h) hx.symm (par_self h).symm,
      coneInner_comm n', coneInner_comm n', hn, hi]
    linarith [hx.ge, hx.le]
  have h₂ := coneInner_box_superadditive x (x ⊞₂ n) n'
  have h₃ := coneInner_box_superadditive x x n
  have h₄ : dist x (x ⊞₂ n ⊞₂ n') ^ 2 ≤ 0 := by
    rw [coneInner_self] at h₃
    rw [dist_sq_eq, h₁]
    linarith [hx.ge]
  exact (eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₄ (sq_nonneg _)))).symm
theorem Par.inner_box_of_parallel (h : n ⊞₂ n' = 0) (hx : Par n n' x) (hz : Par n n' z) :
    ip z (x ⊞₂ n) = ip z x + ip z n := by
  have h₁ := HCone.coneInner_box_superadditive z (x ⊞₂ n) n'
  rw [hx.cancel h] at h₁
  exact le_antisymm (by linarith [hz.ge]) (HCone.coneInner_box_superadditive z x n)
theorem Par.dist_box (h : n ⊞₂ n' = 0) (hx : Par n n' x) (hy : Par n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  have h₁ := HCone.dist_box x n y n
  have h₂ := HCone.dist_box (x ⊞₂ n) n' (y ⊞₂ n) n'
  rw [hx.cancel h, hy.cancel h] at h₂
  rw [dist_self, add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
theorem Par.assoc (h : n ⊞₂ n' = 0) (hx : Par n n' x) (hy : Par n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have hn : nrm (x ⊞₂ y ⊞₂ n) ^ 2 = nrm (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    rw [nrm_box_sq, nrm_box_sq, nrm_box_sq, nrm_box_sq, coneInner_comm _ n, hx.inner_box_left_of_parallel h hy, hy.inner_box_of_parallel h hx,
      coneInner_comm n, coneInner_comm n]
    ring
  refine eq_box (le_of_sq_le_sq hn.le (nrm_nonneg _)) ?_
  have h₁ := HCone.coneInner_box_superadditive (x ⊞₂ y ⊞₂ n) y n
  have h₂ : ∀ z, ip z x + ip z y + ip z n ≤ ip (x ⊞₂ y ⊞₂ n) z := fun z => by
    rw [coneInner_comm _ z]
    linarith [HCone.coneInner_box_superadditive z (x ⊞₂ y) n, HCone.coneInner_box_superadditive z x y]
  have hx' := h₂ x
  have hy' := h₂ y
  have hn' := h₂ n
  rw [coneInner_self] at hx' hy' hn'
  rw [coneInner_comm y x] at hy'
  rw [coneInner_comm n x, coneInner_comm n y] at hn'
  rw [nrm_box_sq, nrm_box_sq, hy.inner_box_of_parallel h hx]
  linarith
theorem Par.box_smul (h : n ⊞₂ n' = 0) (hx : Par n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have ha := (par_self h).smul a
  have h₁ : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [(hx.smul_left b).assoc (opp_smul h b) (ha.smul_left b), smul_box_smul]
  exact ⟨h₁, by rw [← h₁, ((hx.box h ha).smul_left b).cancel (opp_smul h b)]⟩
theorem opp_box {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : Par n n' m) (h₂ : Par n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, Par n n' z → Par m m' z → Par (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := (box_comm n' n).trans h
  obtain ⟨hn, hi, -⟩ := opp_nrm h
  obtain ⟨hn', hi', -⟩ := opp_nrm hm
  have h₃ : ip m n + ip m' n = 0 := by
    rw [coneInner_comm m, coneInner_comm m', ← h₁.inner_box_left_of_parallel h h₂, hm, coneInner_zero_right]
  have e₁ : ip m n + ip m n' = 0 := h₁
  have e₂ : ip m' n + ip m' n' = 0 := h₂
  have hsq : nrm (m' ⊞₂ n') ^ 2 = nrm (m ⊞₂ n) ^ 2 := by
    rw [nrm_box_sq, nrm_box_sq, hn, hn']
    linarith
  refine ⟨box_eq_zero_of_ip_le ((pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 hsq) (le_of_eq ?_),
    fun z hz hz' => ?_⟩
  · rw [h₂.symm.inner_box_of_parallel h' (h₁.box h (par_self h)).symm, coneInner_comm _ m', coneInner_comm _ n', h₁.inner_box_of_parallel h h₂,
      h₁.symm.inner_box_left_of_parallel h' (par_self h).symm, nrm_box_sq, coneInner_comm m' m, coneInner_comm n' m, coneInner_comm n' n, hi, hi']
    linarith
  · rw [Par, h₁.inner_box_of_parallel h hz, h₂.symm.inner_box_of_parallel h' hz.symm]
    linarith [hz.ge, hz.le, hz'.ge, hz'.le]
end HCone

end AbcFoundations
