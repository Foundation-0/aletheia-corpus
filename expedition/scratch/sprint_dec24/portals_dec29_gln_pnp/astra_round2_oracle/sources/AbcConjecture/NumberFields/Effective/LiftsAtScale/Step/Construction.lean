module
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.IntegralData
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.NodeCounting
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.ParameterSizes
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Step.Sizes
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.Construction

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Step
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone LeaveOne
variable {A : Arith} {d : Degree A} {C : ℝ} {C₀ : ℕ}
structure _root_.AbcNumberFields.LiftsT.Label (d : Degree A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * (AbcNumberFields.LiftsT.tt s) ≤ r * s.th 16
  high : (r : ℝ) * s.th 16 ≤ R + 3 * s.lam * (AbcNumberFields.LiftsT.tt s) + s.ti 16
  fin : A.Fin' z₀
  mesh : OnMesh z₀ (s.th 16) (r * s.th 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.mean| ≤ 2 * s.ti 16
  near : dist z₀ (y ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • G) ≤ 3 * s.ti 16
  red : Most (s.ti 16) fun p : PrimeWindow₂ C₀ s.J =>
    dist (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 y ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • A.reduceFiltration p.1 G) ≤ 3 * s.ti 16
theorem _root_.AbcNumberFields.LiftsT.exists_label_Step (hA : HeightLaws d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hbe0 : c + 2 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∃ C₁ : ℕ, C₁ = c + 52 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G ((AbcNumberFields.LiftsT.tt s) + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, AbcNumberFields.LiftsT.Label d C₀ s y G R (D + s.lam ^ C₁) r z₀) := by
  obtain ⟨C', eqn1, box⟩ := AbcNumberFields.LiftsT.op_box hA h₀ 16 (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨c + C' + 2, by omega, ?_⟩
  filter_upwards [box,
    AbcNumberFields.LiftsT.ev_t 5 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam 2 1 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_lam_ge 4 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_J 2 (c + 1) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_J_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale]
    with s box ht hl hl₄ hJ hJ₁ anti y G R D hy hG hR hD
  clear hbe0 eqn1
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := AbcNumberFields.LiftsT.hiN_le_two_mul_lam_of_one_le (zero_le_one.trans l₁) (by linarith)
  have pw : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have J₃ : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (hiN (AbcNumberFields.LiftsT.eta s) s.lam : ℝ) * ((AbcNumberFields.LiftsT.tt s) + 1) ≤ 2 * s.lam * ((AbcNumberFields.LiftsT.tt s) + 1) := by gcongr
  have cube : 2 * s.lam * ((AbcNumberFields.LiftsT.tt s) + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * ((AbcNumberFields.LiftsT.tt s) + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (hiN (AbcNumberFields.LiftsT.eta s) s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, near, red⟩ := box y _ R _ D _ hy (hG.smul hA (hiN (AbcNumberFields.LiftsT.eta s) s.lam)) (hR.trans (pw (by norm_num)))
    (range.trans (cube.trans (pw (by norm_num)))) (hD.trans J₃) (height.trans (hJ.trans J₃))
  have pos : 0 < s.ti 16 := anti.2.2.1 16
  have one : s.ti 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.range_nonneg hy
  have top : 0 ≤ R + 3 * s.lam * (AbcNumberFields.LiftsT.tt s) := by positivity
  set r := ⌈(R + 3 * s.lam * (AbcNumberFields.LiftsT.tt s)) / s.ti 16⌉₊
  have low : R + 3 * s.lam * (AbcNumberFields.LiftsT.tt s) ≤ r * s.ti 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.ti 16 ≤ R + 3 * s.lam * (AbcNumberFields.LiftsT.tt s) + s.ti 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, mesh, ht', dz, mean⟩ := hw.round hA pos (R' := r * s.ti 16) (by nlinarith)
  rw [← coe_th (zero_le_one.trans l₁)] at low mesh
  refine ⟨r, z₀, low, (coe_th (zero_le_one.trans l₁) 16).symm ▸ high, fin, mesh, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [pw (show c + 1 ≤ c + C' + 1 by omega), pw (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • G)]
  · rw [Arith.reduceFil_smul] at hp
    linarith [dist_triangle (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 y ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • A.reduceFiltration p.1 G),
      lipschitz_dist_reduction_le p.1 z₀ w]
theorem _root_.AbcNumberFields.LiftsT.ev_fibres (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] [AbcNumberFields.LiftsT.Bd (C : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.nS C₀ + 1) → Ren) (σ : Fin (2 * r) → Fin (s.nS C₀ + 1)), A.Fin' z₀ →
    OnMesh z₀ (s.th 16) (r * s.th 16) → (r : ℝ) * s.th 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (succNode ℚ ∘ σ) →
    A.Fin' (loFib A.mass (succNode ℚ) (s.th 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (loFib A.mass (succNode ℚ) (s.th 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    Most (s.ti 21) fun p : PrimeWindow₂ C₀ s.J => Function.Injective (succNode (Kbar p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : Kbar p.1) ≠ succNode _ (σ v)) →
      dist (A.reduceFiltration p.1 (loFib A.mass (succNode ℚ) (s.th 16) r (fun i => g i • z₀) σ x))
        (loFib (A.res p.1).mass (succNode _) (s.th 16) r (fun i => g i • A.reduceFiltration p.1 z₀) σ x) ≤ s.ti 21 := by
  filter_upwards [AbcNumberFields.LiftsT.op_fib hA h₀ 21 (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_sizes_Step h₀,
    AbcNumberFields.LiftsT.ev_lam_ge 2 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam_ge (4 * C) (AbcNumberFields.LiftsT.T_4 C),
    AbcNumberFields.LiftsT.ev_J 1 16 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_J_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale]
    with s fib sizes hl hC hJ hJ₁ anti r z₀ g σ fin mesh hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.th 16 := by rw [← NNReal.coe_pos, coe_th l₀.le]; exact anti.2.2.1 16
  have one : (s.th 16 : ℝ) ≤ 1 := by rw [coe_th l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨fin', ht⟩ := height_loFib g hA pos fin mesh h
  refine ⟨fin', ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.th 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := height_labels g (σ := σ) hA pos fin mesh
  obtain ⟨E, hE, hH, hg⟩ := exists_zData h h₁
  have RR : E.RR = 2 * r := by simp [hE, HarderNarasimhan.Data.RR, indData]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.th 16 : ℝ) * s.lam ^ 16 = 1 := by rw [coe_th l₀.le]; exact ti_add_mul_lam_pow l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (dist_red_loFib g p.1 h h' hE hg hp x hx).trans ?_
  · rw [RR, pow_succ']
    push_cast
    gcongr
  · rw [RR, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one
end AbcFoundations.JetTheory.Step
