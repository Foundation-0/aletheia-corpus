module

public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.IntegralData
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.NodeCounting
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve.ParameterSizes

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Step
open HCone LeaveOne

variable {A : Arith} {d : Degree A} {C : ℝ} {C₀ : ℕ}

structure Label (d : Degree A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.th 16
  high : (r : ℝ) * s.th 16 ≤ R + 3 * s.lam * s.t + s.ti 16
  fin : A.Fin' z₀
  mesh : OnMesh z₀ (s.th 16) (r * s.th 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.mean| ≤ 2 * s.ti 16
  near : dist z₀ (y ⊞₂ hiN s.eta s.lam • G) ≤ 3 * s.ti 16
  red : Most (s.ti 16) fun p : PrimeWindow₂ C₀ s.J =>
    dist (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 y ⊞₂ hiN s.eta s.lam • A.reduceFiltration p.1 G) ≤ 3 * s.ti 16

theorem IsRat.range_nonneg {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R :=
  (nrm_nonneg y).trans (h.range.nrm_le A.mass).1

theorem exists_label (hA : HeightLaws d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C₁ : ℕ, ∀ᶠ s : Sc in adm, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, Label d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', box⟩ := op_box hA h₀ 16
  refine ⟨c + C' + 2, ?_⟩
  filter_upwards [box, ev_t 5, ev_lam 2 1, ev_lam_ge 4, ev_J 2 (c + 1), ev_J_ge 1, eventually_error_pos_antitone]
    with s box ht hl hl₄ hJ hJ₁ anti y G R D hy hG hR hD
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := upperEnd_le_two_mul (zero_le_one.trans l₁) (by linarith)
  have pw : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have J₃ : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (hiN s.eta s.lam : ℝ) * (s.t + 1) ≤ 2 * s.lam * (s.t + 1) := by gcongr
  have cube : 2 * s.lam * (s.t + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * (s.t + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (hiN s.eta s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, near, red⟩ := box y _ R _ D _ hy (hG.smul hA (hiN s.eta s.lam)) (hR.trans (pw (by norm_num)))
    (range.trans (cube.trans (pw (by norm_num)))) (hD.trans J₃) (height.trans (hJ.trans J₃))
  have pos : 0 < s.ti 16 := anti.2.2.1 16
  have one : s.ti 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.range_nonneg hy
  have top : 0 ≤ R + 3 * s.lam * s.t := by positivity
  set r := ⌈(R + 3 * s.lam * s.t) / s.ti 16⌉₊
  have low : R + 3 * s.lam * s.t ≤ r * s.ti 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.ti 16 ≤ R + 3 * s.lam * s.t + s.ti 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, mesh, ht', dz, mean⟩ := hw.round hA pos (R' := r * s.ti 16) (by nlinarith)
  rw [← coe_th (zero_le_one.trans l₁)] at low mesh
  refine ⟨r, z₀, low, (coe_th (zero_le_one.trans l₁) 16).symm ▸ high, fin, mesh, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [pw (show c + 1 ≤ c + C' + 1 by omega), pw (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ hiN s.eta s.lam • G)]
  · rw [Arith.reduceFil_smul] at hp
    linarith [dist_triangle (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 y ⊞₂ hiN s.eta s.lam • A.reduceFiltration p.1 G),
      lipschitz_dist_reduction_le p.1 z₀ w]

theorem ev_fibres (hA : HeightLaws d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.nS C₀ + 1) → Ren) (σ : Fin (2 * r) → Fin (s.nS C₀ + 1)), A.Fin' z₀ →
    OnMesh z₀ (s.th 16) (r * s.th 16) → (r : ℝ) * s.th 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (succNode ℚ ∘ σ) →
    A.Fin' (loFib A.mass (succNode ℚ) (s.th 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (loFib A.mass (succNode ℚ) (s.th 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    Most (s.ti 21) fun p : PrimeWindow₂ C₀ s.J => Function.Injective (succNode (Kbar p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : Kbar p.1) ≠ succNode _ (σ v)) →
      dist (A.reduceFiltration p.1 (loFib A.mass (succNode ℚ) (s.th 16) r (fun i => g i • z₀) σ x))
        (loFib (A.res p.1).mass (succNode _) (s.th 16) r (fun i => g i • A.reduceFiltration p.1 z₀) σ x) ≤ s.ti 21 := by
  filter_upwards [op_fib hA h₀ 21, ev_sizes h₀, ev_lam_ge 2, ev_lam_ge (4 * C), ev_J 1 16, ev_J_ge 1, eventually_error_pos_antitone]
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

theorem expect_dist_sq {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι] {W : LeveledPartitionPartyModel K} (ν : ι → K)
    (ϑ : ℝ≥0) (r : ℕ) (g : ι → Ren) (z₀ : W.M.F) (σ : Fin (2 * r) → ι) :
    let ξ := loFib W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      nrm z₀ ^ 2 - nrm (ξ 0) ^ 2 + 2 * (nrm (ξ 0) ^ 2 - 𝔼 i, ip (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have term : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 = nrm z₀ ^ 2 + nrm (ξ 0) ^ 2 - 2 * ip (g i • z₀) (ξ (ν i)) :=
    fun i => by rw [dist_sq_eq, ← coneInner_self (g i • z₀), inner_smul_invariant, coneInner_self, loFib_nrm W.mass σ (ν i) 0]
  simp only [term, Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
  ring

theorem move_at (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1) {g : ℕ → Ren}
    (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F) (ξ' : Kbar P → (A.res P).M.F)
    (c : Fin k → Kbar P) {δ : ℝ} (h : ∀ x : ℕ, (∀ v, (x : Kbar P) ≠ c v) → dist (A.reduceFiltration P (ξ x)) (ξ' x) ≤ δ) :
    dist (g P • A.reduceFiltration P z₀) (A.reduceFiltration P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (succNode ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', off, e, sum⟩ := exists_pair_off (K := Kbar P) P P.2.pos hk hm c
    fun i => dist (g (i + 1) • z₀) (ξ (succNode ℚ i))
  have same : (((i' : ℕ) + 1 : ℕ) : Kbar P) = (((i : ℕ) + 1 : ℕ) : Kbar P) := by
    rw [e, add_right_comm, Nat.cast_add _ (P : ℕ), CharP.cast_eq_zero (Kbar P) P, add_zero]
  have h₁ : dist (A.reduceFiltration P (ξ (succNode ℚ i))) (ξ' _) ≤ δ := h _ off
  have h₂ : dist (A.reduceFiltration P (ξ (succNode ℚ i'))) (ξ' _) ≤ δ := h _ (same ▸ off)
  have d₁ := lipschitz_dist_reduction_le P (ξ (succNode ℚ i)) (g (i + 1) • z₀)
  have d₂ := lipschitz_dist_reduction_le P (g (i' + 1) • z₀) (ξ (succNode ℚ i'))
  have shift : dist (g (i' + 1) • A.reduceFiltration P z₀) (g (i + 1) • A.reduceFiltration P z₀) = dist (g P • A.reduceFiltration P z₀) (A.reduceFiltration P z₀) := by
    rw [e, add_right_comm, hg, mul_smul, _root_.dist_smul]
  rw [same] at h₂
  rw [reduction_smul, dist_comm (ξ _)] at d₁
  rw [reduction_smul] at d₂
  have t₁ := dist_triangle4 (g (i' + 1) • A.reduceFiltration P z₀) (A.reduceFiltration P (ξ (succNode ℚ i'))) (ξ' ((i : ℕ) + 1 : ℕ))
    (g (i + 1) • A.reduceFiltration P z₀)
  have t₂ := dist_triangle_left (ξ' ((i : ℕ) + 1 : ℕ)) (g (i + 1) • A.reduceFiltration P z₀) (A.reduceFiltration P (ξ (succNode ℚ i)))
  linarith

end AbcFoundations.JetTheory.Step
