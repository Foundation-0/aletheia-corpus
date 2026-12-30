module
public import AbcConjecture.Foundations.WittJets.ExactJets.Lifts
public import AbcConjecture.Foundations.Heights.LiftSum.Scale
public import AbcConjecture.Foundations.Heights.LiftSum.Tiling
import AbcConjecture.Foundations.Heights.JetTiling.TilingLaws

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.ExactSetup
open Heights Heights.LiftSum JetTheory

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (hη' : η < 1 / 4)
include hη hη'

theorem wd_le : wd η ≤ η := by linarith [Real.add_one_le_exp (wd η), JetTiling.exp_wd_le hη hη']

theorem lo_mul_wd_le (hx : 0 < x) : lo η x * wd η ≤ hi η x - lo η x := by
  have pos : 0 < 1 - η / 4 := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + η / 2) pos)
  refine (mul_le_mul_of_nonneg_left log (JetTiling.lo_pos hη' hx).le).trans_eq ?_
  rw [lo, hi, mul_sub, mul_assoc, mul_div_cancel₀ _ pos.ne', mul_one]

theorem hi_le (hx : 0 < x) : hi η x ≤ (1 + η) * lo η x := by
  rw [lo, hi, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le

theorem kapX₁_bounds (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * wd η ≤ kapX₁ η Λ ∧ kapX₁ η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * wd η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => lo_mul_wd_le hη hη' (hΛ l hl),
    Finset.sum_le_sum fun l hl => (JetTiling.hi_sub_lo_le hη hη' (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem windowFirstMoment_bounds (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * wd η ≤ windowFirstMoment η Λ ∧ windowFirstMoment η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * wd η := by
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l hl => ?_, Finset.sum_le_sum fun l hl => ?_⟩
  all_goals
    have pos := JetTiling.lo_pos hη' (hΛ l hl)
    have le := JetTiling.lo_le_hi hη (hΛ l hl)
    rw [show (hi η l ^ 2 - lo η l ^ 2) / 2 = (hi η l + lo η l) / 2 * (hi η l - lo η l) by ring]
  · rw [sq, mul_assoc]
    exact mul_le_mul (by linarith) (lo_mul_wd_le hη hη' (hΛ l hl)) (mul_nonneg pos.le (JetTiling.wd_nonneg hη hη'))
      (by linarith)
  · refine (mul_le_mul (show _ ≤ (1 + η) * lo η l by linarith [hi_le hη hη' (hΛ l hl)])
      (JetTiling.hi_sub_lo_le hη hη' (hΛ l hl)) (by linarith) (by positivity)).trans_eq (by ring)
end Windows

theorem tendsto_of_between {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + eta J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((tendsto_eta.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J hJ => ?_) (h.mono fun J hJ => ?_)
  · exact div_le_div_of_nonneg_right hJ.1 (hl J)
  · exact (div_le_div_of_nonneg_right hJ.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (hη' : η < 1 / 4)
include h0 h1 hη hη'

theorem windows_nonempty (hL : 0 < L) (small : 3 * η < 1 - θ) : (windows θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro empty
  have sum := windows_sum_one h0 h1 hη hη' hL
  rw [empty, Finset.sum_empty, zero_sub, abs_neg] at sum
  exact absurd ((le_abs_self _).trans sum) (not_le.2 (mul_lt_mul_of_pos_right small hL))

theorem windows_subset (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) : ∀ l ∈ windows θ η L, win η l ⊆ WindowInterval p := by
  intro l hl
  obtain ⟨low, high⟩ := windows_mem h0 h1 hη hη' (by linarith) l hl
  refine Set.Ioo_subset_Ioo ?_ (by linarith)
  rw [lo]
  nlinarith

theorem windows_card_wd : (windows θ η L).card * wd η ≤ 2 :=
  (mul_le_mul (windows_card h0 h1 hη hη') (wd_le hη hη') (JetTiling.wd_nonneg hη hη') (by positivity)).trans_eq
    (div_mul_cancel₀ _ hη.ne')
end Side

structure Beside {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (ζ' ζ : Comb W n) : Prop where
  isZeta : IsZeta ζ' (windowFirstMoment η Λ) (kapX₁ η Λ) lam
  exact : Exact ζ' (windowFirstMoment η Λ)
  near : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    Unif (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem Beside.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {lam : ℝ≥0}
    {ζ' ζ ξ' ξ : Comb W n} (h : Beside η Λ lam ζ' ζ) (e' : @ξ' = @ζ') (e : @ξ = @ζ) : Beside η Λ lam ξ' ξ := by
  subst e' e
  exact h

theorem exists_beside {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    {𝒥 : Jets W n η Λ} (h : HasExact 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, win η l ⊆ WindowInterval p)
    (card : Λ.card * wd η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, hi η l ≤ lam) : ∃ ζ', Beside η Λ lam ζ' (tile 𝒥) := by
  obtain ⟨ζ', isZeta, exact, near⟩ := h ne sub lam hl
  refine ⟨ζ', isZeta, exact, fun E a hE => le_of_sq_le_sq ((near E a hE).trans ?_) (by positivity)⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

theorem exists_tiled_exact {A : Arith} {d : Degree A} (hB : LiftsWith d fun p _ _ _ 𝒥 => HasExact (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, Comb (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, Tiled d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        Beside (eta J) (Λ J) (lamOf b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => kap J (Λ J) / (lamOf b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => kap₁ J (Λ J) / lamOf b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => windows θ (eta J) (Real.log J ^ b)
  have large := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * eta J < 1 - θ :=
    (tendsto_eta.const_mul 3).eventually_lt_const (by linarith)
  have tiled : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, Comb (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, Comb (p := P) (A.res P) n, Tiled d b C J (Λ J) ζ.1 ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        Beside (eta J) (Λ J) (lamOf b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, large, small, eventually_log_pow_le b one_pos, eventually_ge_atTop 2]
      with J jets ht small range hJ
    obtain ⟨hη, hη'⟩ := eta_mem ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := windows_mem h0 h1 hη hη' hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := jets (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (windows_disjoint h0 hη hη' hL)
    have low : 27 ≤ Real.log J ^ b :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' beside using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      exists_beside (hKN P h.1 h.2).2 hη.le (windows_nonempty h0 h1 hη hη' hL small)
        (windows_subset h0 h1 hη hη' low (high.trans h.1)) (windows_card_wd h0 h1 hη hη') (lam := lamOf b J)
        fun l hl => (mem l hl).2.trans le_lamOf
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then tile (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (windows_card h0 h1 hη hη').trans_eq ?_, 𝒥,
        fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [eta, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (beside P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, Comb (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, Comb (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := tiled.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ,
    tendsto_div_lamOf (by omega) 2 (large.mono fun J ht => ?_), ?_⟩
  · exact windows_sum_sq h0 h1 (eta_mem ht).1 (eta_mem ht).2 (by positivity)
  · simpa only [pow_one] using tendsto_div_lamOf (b := b) (by omega) 1 (f := fun J => kap₁ J (Λ J))
      (large.mono fun J ht => by
        simpa only [pow_one] using windows_sum_one h0 h1 (eta_mem ht).1 (eta_mem ht).2 (by positivity))

end AbcFoundations.WittJets.ExactSetup
