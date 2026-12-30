module

public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Sizes
import AbcConjecture.Foundations.Places.Words

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Chain
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}

namespace Large
variable {s : Sc} (h : Large s)
include h
theorem lN : (s.lN : ℝ) = s.lam := Real.coe_toNNReal _ h.lam_pos.le
theorem rho (r : ℕ) : (s.rho r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_pos h.t_pos r).le
theorem eta_le : 0 < s.eta ∧ s.eta ≤ 1 := ⟨h.error_pos₂ 2, h.error_antitone (Nat.zero_le 2)⟩
theorem windowUpper_le_two_mul : (hiN s.eta s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.eta_le
  have := h.lam_pos
  rw [hiN, hi, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem wd_le : wd s.eta ≤ s.eta := by
  obtain ⟨h₀, h₁⟩ := h.eta_le
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end Large

def Small (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem ev_small (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ k ≤ 2 * n + 51, Small s (s.sz n C₀ k) :=
  ev_log_size n (by omega) _
theorem ex_le (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
theorem one_le_ex (n j : ℕ) : 1 ≤ ex n j := by unfold ex; omega
theorem sz_mono {s : Sc} (h : 1 ≤ s.base n C₀) {k k' : ℕ} (hk : k ≤ k') : s.sz n C₀ k ≤ s.sz n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2
theorem eventually_fit_coord (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ k l, 1 ≤ k →
    Fit s n C₀ (iv (coord (s.sz n C₀ k) l)) := by
  filter_upwards [eventually_fit_of_unif n (C₀ := C₀) (by omega), ev_base n (C₀ := C₀) (by omega)] with s hfit hb k l hk
  refine hfit _ _ (le_trans ?_ (sz_mono hb hk)) (unif_name (s.two_le_sz n C₀ k) l)
  simp [Sc.sz]
theorem ev_hat_name (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ k l, 1 ≤ k → ∀ p : PrimeWindow₂ C₀ s.J,
    ∃ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Hat s E (iv (coord (s.sz n C₀ k) l)) := by
  filter_upwards [eventually_fit_coord n h₀, Fit.hat] with s hfit hat k l hk using hat (hfit k l hk)
theorem ev_nrm_G (n : ℕ) : ∀ᶠ s : Sc in adm, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p}
    (T : Tower W n s.lam s.eta), ∀ j ≤ n, ∀ E, Unif E → nrm (T.G j E) ≤ 1 := by
  filter_upwards [ev_large, eventually_mul_pow_mul_error_le n 0 0] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (nrm_nonneg _), (T.G_nrm j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * wd s.eta ≤ j * s.er 2 := mul_le_mul_of_nonneg_left hs.wd_le (Nat.cast_nonneg _)
    _ ≤ n * s.er 1 := mul_le_mul hj' (hs.error_antitone one_le_two) (hs.error_pos₂ _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.er] using hn

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X]
omit [Hadamard X] in
theorem nrm_le_add_dist (x y : X) : nrm x ≤ nrm y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)
theorem nrm_box_le (x y : X) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by simpa [nrm] using dist_box x y 0 0
variable [MulAction Ren X] [IsIsometricSMul Ren X] [SMulCommClass Ren ℝ≥0 X]
theorem fix_fixedProj {Γ : Type} (Z : NameSampleSpace → Γ) (u : X) : Fix Z (prZ Z u) := (proj_cone (cone_fix Z).1 (cone_fix Z).2 u).1
theorem fix_zero {Γ : Type} (Z : NameSampleSpace → Γ) : Fix Z (0 : X) := fun g _ => g_zero g
end Cone

variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem op_boxF (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ {q : ℕ} [NeZero q] (W : NameSampleSpace → ZMod q) (u : A.M.F) (R D : ℝ),
    Unif W → Small s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ nrm v ≤ nrm u + s.lam * s.t / 20 + 2 ∧
      Most (s.ti 1) fun p : PrimeWindow₂ C₀ s.J => dist (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ s.lN • FZ (A.res p.1) W) ≤ 2 := by
  obtain ⟨C₁, hF⟩ := op_F hA 1
  obtain ⟨C₂, hbox⟩ := op_box hA h₀ (c + 2)
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [ev_large, hF, hbox, ev_J 1 (C₁ + 1)] with s hs hF hbox hJ q _ W u R D hW hq hu hR hD
  have hH : 400 * H W ≤ s.t ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hFrattiniAvoidField, hFnear⟩ := hF W hW.1 (by linarith [H_nonneg W])
  have hlF := hFrattiniAvoidField.smul hA s.lN
  rw [hs.lN, ← pow_succ'] at hlF
  have hl := hs.lam_pos
  have ht := hs.t_pos
  obtain ⟨v, hv, near, red⟩ := hbox u _ _ _ _ _ hu hlF (hR.trans (hs.pow_le (by omega)))
    (by linarith [hs.lam_t_sq, hs.pow_le (show 2 ≤ c + 2 by omega), show 0 < s.lam * s.t ^ 2 by positivity])
    (hD.trans (hs.J_le_cube)) (by linarith [hs.J_le_cube])
  refine ⟨v, hv.mono le_rfl ?_, ?_, red.mono (hs.invPow_antitone (by omega)) fun p hp => ?_⟩
  · linarith [hs.pow_add_le (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hFW : nrm (FZ A.toLeveledPartitionPartyModel W) ≤ s.t / 20 :=
      abs_le_of_sq_le_sq' (by rw [norm_sq_varFiltration hW.1]; linarith) (by positivity) |>.2
    have hlnrm : nrm (s.lN • F) ≤ s.lam * (s.t / 20 + s.ti 1) := by
      rw [nrm_smul, hs.lN]
      gcongr
      linarith [nrm_le_add_dist F (FZ A.toLeveledPartitionPartyModel W)]
    linarith [nrm_le_add_dist v (u ⊞₂ s.lN • F), nrm_box_le u (s.lN • F), hs.invPow_le_one (c + 2), hs.lam_mul_invPow_one]
  · have hred : dist (A.reduceFiltration p.1 (s.lN • F)) (s.lN • FZ (A.res p.1) W) ≤ 1 := by
      rw [Arith.reduceFil_smul, HCone.dist_smul, hs.lN, ← reduction_varFiltration p.1 hW.1, ← hs.lam_mul_invPow_one]
      gcongr
      exact (lipschitz_dist_reduction_le p.1 _ _).trans hFnear
    have := dist_box (A.reduceFiltration p.1 u) (A.reduceFiltration p.1 (s.lN • F)) (A.reduceFiltration p.1 u) (s.lN • FZ (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ A.reduceFiltration p.1 (s.lN • F))
      (A.reduceFiltration p.1 u ⊞₂ s.lN • FZ (A.res p.1) W), hs.invPow_le_one (c + 2)]

theorem op_meet (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ (𝒮 : Fam A n C₀ s) {Γ : Type} (Z : NameSampleSpace → Γ)
    {q : ℕ} [NeZero q] (W : NameSampleSpace → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → Unif W → Small s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ Most (2 * s.ti 1) fun p =>
      dist (A.reduceFiltration p.1 w) ((𝒮 p).inc (prZ Z (s.rho r • yo p ⊞₂ s.lN • FZ (𝒮 p).W W))) ≤
        s.t ^ r * dist (A.reduceFiltration p.1 y) ((𝒮 p).inc (yo p)) + 3 := by
  obtain ⟨C₁, hbox⟩ := op_boxF hA h₀ (k + 1)
  obtain ⟨C₂, hproj⟩ := op_proj (n := n) hA h₀ (k + 1)
  refine ⟨c + C₁ + C₂ + 2, ?_⟩
  filter_upwards [ev_large, hbox, hproj, ev_lam 4 r, ev_J 1 (c + C₁ + 2)]
    with s hs hbox hproj hr hJ 𝒮 Γ Z q _ W y yo hZ hW hq hy
  have hρy := hy.smul hA (s.rho r)
  rw [hs.rho] at hρy
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lam_pos m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.lam_t_sq, hs.pow_le (show 2 ≤ k + 1 by omega), hs.pow_lt (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have hht : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.pow_le (show c + 1 ≤ c + C₁ + 1 by omega), hs.pow_lt (show C₁ < c + C₁ + 1 by omega),
      hs.one_le_pow (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.pow_le (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.lam_pos (pow_pos hs.t_pos 2)
  obtain ⟨v, hv, -, redv⟩ := hbox W _ _ _ hW hq hρy (by linarith) (by linarith [hs.one_le_pow C₁])
  obtain ⟨w, hw, -, redw⟩ := hproj 𝒮 Z v _ _ (fun p => s.rho r • yo p ⊞₂ s.lN • FZ (𝒮 p).W W) hZ hv (by linarith)
    (by linarith [hs.J_le_two_sq])
  refine ⟨w, hw.mono hrange ?_, (redv.and redw).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hht _).trans (hs.pow_add_le (by omega) (by omega))
  · linarith [hs.invPow_antitone (show 1 ≤ k + 1 by omega)]
  · have := dist_box (A.reduceFiltration p.1 (s.rho r • y)) (s.lN • FZ (A.res p.1) W) (s.rho r • (𝒮 p).inc (yo p))
      (s.lN • FZ (A.res p.1) W)
    rw [dist_self, Arith.reduceFil_smul, HCone.dist_smul, hs.rho, ← Arith.reduceFil_smul] at this
    have hinc : (𝒮 p).inc (s.rho r • yo p ⊞₂ s.lN • FZ (𝒮 p).W W) =
        s.rho r • (𝒮 p).inc (yo p) ⊞₂ s.lN • FZ (A.res p.1) W := by
      rw [Site.inc_box, Site.inc_smul, Site.inc_smul, Site.inclusion_varFiltration _ hW.1]
    have h₂ := hp.2
    rw [hinc] at h₂
    linarith [hp.1, hs.invPow_le_one (k + 1), dist_triangle (A.reduceFiltration p.1 v)
      (A.reduceFiltration p.1 (s.rho r • y) ⊞₂ s.lN • FZ (A.res p.1) W) (s.rho r • (𝒮 p).inc (yo p) ⊞₂ s.lN • FZ (A.res p.1) W)]

end AbcFoundations.JetTheory.Chain
