module

public import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabelInvariance
import AbcConjecture.Foundations.HarderNarasimhan.FrobeniusContact.HasseDerivatives
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone
namespace HarderNarasimhan
namespace FrobeniusContact
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ}

theorem mean_directSumFiltration {J : Type} [Fintype J] (x : J → M.F) : (directSumFiltration x).mean = ∑ j, (x j).mean := by
  have one : directSumFiltration (fun _ : J => (Fil.const 1 : M.F)) = Fil.const 1 := Fil.ext (funext fun a => by
    change directSumSub (fun _ => (Fil.const 1 : M.F).step a) = _
    simp only [Fil.const_step]
    split_ifs
    exacts [directSumSub_top, directSumSub_bot])
  simpa only [one, Fil.inner_const_left, one_mul] using inner_directSumFiltration (fun _ => Fil.const 1) x

theorem mass_fin (q : ℕ) : mass (M.Sub (Fin q)) = q * M.mass :=
  (FiniteLengthSystem.length_top_eq (M := M) (ι := Fin q)).trans (by rw [Fintype.card_fin])

theorem mean_jetLabel (z : M.F) (q : ℕ) : (jetLabel z q).mean = (jetLabel (0 : M.F) q).mean + q * z.mean := by
  simp only [jetLabel, mean_directSumFiltration, Fil.mean_addConst, Fil.mean_zero, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]

theorem jetLabel_step (z : M.F) (q : ℕ) (a : ℝ) : (jetLabel z q).step a = directSumSub fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem jetLabel_addConst (z : M.F) (c : ℝ) (q : ℕ) : jetLabel (z.addConst c) q = (jetLabel z q).addConst c :=
  Fil.ext (funext fun a => by simp only [jetLabel_step, Fil.addConst_step, sub_right_comm])

theorem smul_addConst {L : Type*} [RkLat L] {t : ℝ≥0} (ht : t ≠ 0) (x : Fil L) (c : ℝ) :
    t • x.addConst c = (t • x).addConst (t * c) := Fil.ext (funext fun a => by
  rw [Fil.addConst_step, Fil.smul_step ht, Fil.smul_step ht, Fil.addConst_step, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)])

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem mean_jet (c : Curve M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.jet g hg q).mean = q * (c.fib p).mean := by
  rw [Fil.mean_eq_integral_step, Fil.mean_eq_integral_step, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h₁ : val ((c.jet g hg q).step a) = q * (c.step a).rk := (c.step a).length_jet hg q
  have h₂ : val ((c.fib p).step a) = (c.step a).rk := (c.step a).length_fiber_eq_rank hp
  simp only [h₁, h₂, mass_fin, mul_sub, mul_ite, mul_zero]
  rfl

include hg in
theorem tail_mem_jet (𝔟 : Subbundle₂ M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.jet g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.jet g m).1 := by
  rw [← 𝔟.jet_comap_pow hg m n, PP.Sub.mem_comap]
  convert hy using 1
  funext r
  simp only [act_apply, mulBy, ← pow_add, coeff_X_pow]
  rcases lt_or_ge (r : ℕ) n with hr | hr
  · rw [h r hr]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨r - n, by omega⟩ (fun j _ hj => ?_) (by simp)]
    · simp [Nat.add_sub_cancel' hr]
    · rw [ite_eq_right fun h' => hj (Fin.ext (by simp only; omega)), zero_smul]

variable [Infinite K] (D : Data M k) (hk : 2 ≤ k) (hoff : D.Off (zeroPt g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem box_jet (q : ℕ) : jetLabel (0 : M.F) q ⊞₂ ξ⁻¹ • D.hn.jet g hg q = jetLabel (ξ⁻¹ • D.hn.fib (zeroPt g)) q := by
  refine Fil.box_eq_of_levels (fun a b y hy => ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hy
    rw [Fil.smul_step (inv_ne_zero h0)] at h₂
    have low : ∀ i : Fin q, ((i : ℕ) : ℝ) < a → y i = 0 := fun i hi => by
      have := (mem_directSumSub (fun i : Fin q => (0 : M.F).step (a - (i : ℕ))) y).1 h₁ i
      rw [Fil.zero_step, ite_eq_right (by linarith)] at this
      exact congrFun this ()
    refine (mem_directSumSub (fun i : Fin q => (ξ⁻¹ • D.hn.fib (zeroPt g)).step (a + b - (i : ℕ))) y).2 fun i => ?_
    rcases lt_or_ge (i : ℕ) ⌈a⌉₊ with hi | hi
    · rw [low i (Nat.lt_ceil.1 hi)]
      exact zero_mem _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans i.2.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have tail := jet_le D hk hg hoff _ m (tail_mem_jet hg _ h₂ fun i hi => low i (Nat.lt_ceil.1 hi))
    have := (mem_directSumSub _ _).1 tail ⟨j, by omega⟩
    simp only [← hj, Fin.eta] at this
    rw [Fil.smul_step (inv_ne_zero h0)]
    refine (D.hn.fib (zeroPt g)).anti ?_ this
    rw [NNReal.coe_inv, div_inv_eq_mul, div_inv_eq_mul, hj, Nat.cast_add]
    nlinarith [Nat.le_ceil a, ξ.coe_nonneg, mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg j)]
  · rw [mean_jetLabel, Fil.mean_smul, Fil.mean_smul, mean_jet hg _ hoff.1, mul_left_comm]

theorem inner_jetLabel_le (q : ℕ) (y : Fil (M.Sub (Fin q))) : ip (D.hn.jet g hg q) y / ξ ≤
    ip (jetLabel (ξ⁻¹ • D.hn.fib (zeroPt g)) q) y - ip (jetLabel (0 : M.F) q) y := by
  have := coneInner_box_superadditive y (jetLabel (0 : M.F) q) (ξ⁻¹ • D.hn.jet g hg q)
  rw [box_jet hg D hk hoff hξ h0, coneInner_smul_right, NNReal.coe_inv, ← div_eq_inv_mul] at this
  simp only [coneInner_comm _ y]
  linarith

include hg in
theorem genericProduct_div_le_curve_contact (c : Curve M) : D.hn.genericProduct c / ξ ≤ c.con g (ξ⁻¹ • D.hn.fib (zeroPt g)) := by
  refine ge_of_tendsto (c.tendsto_con hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  rw [le_div_iff₀ (Nat.cast_pos.2 hq), div_mul_eq_mul_div, mul_comm]
  exact (div_le_div_of_nonneg_right (D.hn.mul_genericProduct_le_inner_jet hg c q) ξ.coe_nonneg).trans (inner_jetLabel_le hg D hk hoff hξ h0 q _)

include hg in
theorem contact_centered_lower_bound (hM : M.mass = 1) (z : M.F) :
    nrm (D.hn.fib (zeroPt g)).ctr ^ 2 / ξ - dist z.ctr (ξ⁻¹ • (D.hn.fib (zeroPt g)).ctr) * nrm (D.hn.fib (zeroPt g)).ctr
      + z.mean * (D.hn.fib (zeroPt g)).mean ≤ D.hn.con g z := by
  refine ge_of_tendsto (D.hn.tendsto_con hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  have key := inner_jetLabel_le hg D hk hoff hξ h0 q ((D.hn.jet g hg q).addConst (-(D.hn.fib (zeroPt g)).mean))
  have mH := mean_jet hg D.hn hoff.1 q
  have nH := D.hn.nrm_jet hg q
  rw [D.hn.genericProduct_self hoff.1] at nH
  set h := D.hn.fib (zeroPt g)
  set H := D.hn.jet g hg q
  have m0 : (H.addConst (-h.mean)).mean = 0 := by rw [Fil.mean_addConst, mH, mass_fin, hM]; ring
  have ipH : ip H (H.addConst (-h.mean)) = q * nrm h.ctr ^ 2 := by
    rw [Fil.inner_addConst_right, coneInner_self, nH, mH, Fil.norm_centered_sq (L := M.Sub Unit) hM]; ring
  have n0 : nrm (H.addConst (-h.mean)) ^ 2 = q * nrm h.ctr ^ 2 := by
    rw [← coneInner_self, Fil.inner_addConst_left, m0, ipH, mul_zero, add_zero]
  have lip := product_sub_product_le (H.addConst (-h.mean)) (jetLabel (ξ⁻¹ • h.ctr) q) (jetLabel z.ctr q)
  have bound : nrm (H.addConst (-h.mean)) * dist (jetLabel (ξ⁻¹ • h.ctr) q) (jetLabel z.ctr q) =
      q * (dist z.ctr (ξ⁻¹ • h.ctr) * nrm h.ctr) := by
    refine (sq_eq_sq₀ (mul_nonneg (nrm_nonneg _) dist_nonneg)
      (mul_nonneg q.cast_nonneg (mul_nonneg dist_nonneg (nrm_nonneg _)))).1 ?_
    rw [mul_pow, n0, dist_jetLabel, dist_comm]; ring
  have e₁ : ip (H.addConst (-h.mean)) (jetLabel (ξ⁻¹ • h.ctr) q) = ip (jetLabel (ξ⁻¹ • h) q) (H.addConst (-h.mean)) := by
    rw [Fil.ctr, smul_addConst (inv_ne_zero h0), jetLabel_addConst, Fil.inner_addConst_right, m0, mul_zero, add_zero,
      coneInner_comm]
  have e₂ : ip (H.addConst (-h.mean)) (jetLabel z.ctr q) = ip (jetLabel z q) H - h.mean * (jetLabel z q).mean := by
    rw [Fil.ctr, jetLabel_addConst, Fil.inner_addConst_right, m0, mul_zero, add_zero, Fil.inner_addConst_left, coneInner_comm]; ring
  rw [bound, e₁, e₂, mean_jetLabel] at lip
  rw [ipH, Fil.inner_addConst_right (jetLabel 0 q), mul_div_assoc] at key
  rw [le_div_iff₀ (Nat.cast_pos.2 hq)]
  linarith

end FrobeniusContact
end HarderNarasimhan
end AbcFoundations
