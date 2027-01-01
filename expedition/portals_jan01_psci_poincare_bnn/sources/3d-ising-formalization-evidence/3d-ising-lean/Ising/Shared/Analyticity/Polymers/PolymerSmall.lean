import Ising.Shared.Analyticity.Polymers.PolymerLog
import Ising.Shared.Analyticity.Polymers.PolymerAnimal

/-!
# Polymer models with connected polymers and small activities

* `ottPolymer_trunc G w` is the activity `w` restricted to connected vertex sets, so that
  `ottPolymer_Xi G (ottPolymer_trunc G w) R` is the sum over families of pairwise compatible
  *connected* polymers (`ottPolymer_Xi_trunc`); for connected sets, compatibility means that the
  union is not connected (`ottPolymer_sep_iff_not_connected_union`,
  `ottPolymer_mem_fam_connected`).
* `ottPolymer_crit_of_small`: in a region of maximum degree `Δ ≥ 1`, an activity supported on
  connected sets with `‖w γ‖ ≤ ρ ^ |γ|` and `ρ Δ² e^{Δ + 1} ≤ 1/2` satisfies Dobrushin's
  condition with `α = 1`.
* `ottPolymer_exists_log_of_small`: the resulting analytic logarithm, with `‖g‖ ≤ |Λ|`.
-/

namespace Ising3D

variable {V : Type*}

open Classical in
/-- The activity `w` restricted to connected vertex sets (it is set to `0` on the others). -/
noncomputable def ottPolymer_trunc (G : SimpleGraph V) (w : Finset V → ℂ) (γ : Finset V) : ℂ :=
  if (G.induce (γ : Set V)).Connected then w γ else 0

/-- The truncated activity of a connected set. -/
theorem ottPolymer_trunc_of_connected {G : SimpleGraph V} {w : Finset V → ℂ} {γ : Finset V}
    (h : (G.induce (γ : Set V)).Connected) : ottPolymer_trunc G w γ = w γ := by
  simp only [ottPolymer_trunc, h, ↓reduceIte]

/-- The truncated activity of a set that is not connected vanishes. -/
theorem ottPolymer_trunc_of_not_connected {G : SimpleGraph V} {w : Finset V → ℂ} {γ : Finset V}
    (h : ¬(G.induce (γ : Set V)).Connected) : ottPolymer_trunc G w γ = 0 := by
  simp only [ottPolymer_trunc, h, ↓reduceIte]

open Classical in
/-- The partition function of the truncated activity is the sum over the families of pairwise
separated *connected* polymers. -/
theorem ottPolymer_Xi_trunc (G : SimpleGraph V) (w : Finset V → ℂ) (R : Finset V) :
    ottPolymer_Xi G (ottPolymer_trunc G w) R =
      ∑ F ∈ (ottPolymer_fam G R).filter
        (fun F ↦ ∀ γ : Finset V, γ ∈ F → (G.induce (γ : Set V)).Connected), ∏ γ ∈ F, w γ := by
  rw [ottPolymer_Xi, Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  split_ifs with h
  · exact Finset.prod_congr rfl fun γ hγ ↦ ottPolymer_trunc_of_connected (h γ hγ)
  · push Not at h
    obtain ⟨γ, hγ, hc⟩ := h
    exact Finset.prod_eq_zero hγ (ottPolymer_trunc_of_not_connected hc)

/-- Two connected vertex sets are separated iff their union is not connected. -/
theorem ottPolymer_sep_iff_not_connected_union [DecidableEq V] {G : SimpleGraph V}
    {γ γ' : Finset V} (hγ : (G.induce (γ : Set V)).Connected)
    (hγ' : (G.induce (γ' : Set V)).Connected) :
    ottPolymer_sep G γ γ' ↔ ¬(G.induce ((γ ∪ γ' : Finset V) : Set V)).Connected := by
  constructor
  · intro hsep hconn
    obtain ⟨⟨a, ha⟩⟩ := hγ.nonempty
    obtain ⟨⟨b, hb⟩⟩ := hγ'.nonempty
    have hne : γ ≠ γ ∪ γ' := fun h ↦
      (hsep b (h ▸ Finset.mem_union_right γ (Finset.mem_coe.1 hb)) b (Finset.mem_coe.1 hb)).1 rfl
    obtain ⟨u, hu, v, hv, hvγ, huv⟩ := ottPolymer_exists_adj_of_connected hconn
      Finset.subset_union_left ⟨a, Finset.mem_coe.1 ha⟩ hne
    exact (hsep u hu v ((Finset.mem_union.1 hv).resolve_left hvγ)).2 huv
  · intro hnc u hu v hv
    refine ⟨fun h ↦ hnc ?_, fun h ↦ hnc ?_⟩
    · rw [Finset.coe_union]
      exact SimpleGraph.induce_union_connected hγ.preconnected hγ'.preconnected
        ⟨u, Finset.mem_coe.2 hu, Finset.mem_coe.2 (h ▸ hv)⟩
    · rw [Finset.coe_union]
      exact SimpleGraph.connected_induce_union hγ.preconnected hγ'.preconnected
        (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) h

/-- A family of connected vertex sets is an admissible polymer family of `R` iff its members
are subsets of `R` and the union of any two distinct members is not connected. -/
theorem ottPolymer_mem_fam_connected [DecidableEq V] {G : SimpleGraph V} {R : Finset V}
    {F : Finset (Finset V)} (hF : ∀ γ ∈ F, (G.induce (γ : Set V)).Connected) :
    F ∈ ottPolymer_fam G R ↔ (∀ γ ∈ F, γ ⊆ R) ∧ ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' →
      ¬(G.induce ((γ ∪ γ' : Finset V) : Set V)).Connected := by
  rw [ottPolymer_mem_fam]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun γ hγ ↦ (h1 γ hγ).1, fun γ hγ γ' hγ' hne ↦
      (ottPolymer_sep_iff_not_connected_union (hF γ hγ) (hF γ' hγ')).1 (h2 γ hγ γ' hγ' hne)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun γ hγ ↦ ⟨h1 γ hγ, ?_⟩, fun γ hγ γ' hγ' hne ↦
      (ottPolymer_sep_iff_not_connected_union (hF γ hγ) (hF γ' hγ')).2 (h2 γ hγ γ' hγ' hne)⟩
    obtain ⟨⟨a, ha⟩⟩ := (hF γ hγ).nonempty
    exact ⟨a, Finset.mem_coe.1 ha⟩

/-- With maximum degree `Δ`, the closed neighbourhood of `γ` has at most `(Δ + 1) |γ|` sites. -/
theorem ottPolymer_card_nbhd_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Λ : Finset V} {Δ : ℕ} (hΔ : ∀ v ∈ Λ, (Λ.filter (G.Adj v)).card ≤ Δ) {γ : Finset V}
    (hγ : γ ⊆ Λ) : (ottPolymer_nbhd G Λ γ).card ≤ (Δ + 1) * γ.card := by
  have hsub : ottPolymer_nbhd G Λ γ ⊆ γ.biUnion fun u ↦ insert u (Λ.filter (G.Adj u)) := by
    intro y hy
    obtain ⟨hyΛ, u, hu, h | h⟩ := ottPolymer_mem_nbhd.1 hy
    · exact Finset.mem_biUnion.2 ⟨u, hu, h ▸ Finset.mem_insert_self _ _⟩
    · exact Finset.mem_biUnion.2
        ⟨u, hu, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hyΛ, h⟩)⟩
  calc (ottPolymer_nbhd G Λ γ).card
      ≤ (γ.biUnion fun u ↦ insert u (Λ.filter (G.Adj u))).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ γ, (insert u (Λ.filter (G.Adj u))).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ γ, (Δ + 1) := Finset.sum_le_sum fun u hu ↦
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hΔ u (hγ hu)))
    _ = (Δ + 1) * γ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Small activities satisfy Dobrushin's condition.** Suppose every site of `Λ` has at most
`Δ ≥ 1` neighbours in `Λ`, the activity `w` vanishes on the subsets of `Λ` that are not
connected, and `‖w γ‖ ≤ ρ ^ |γ|` on the connected ones, with `ρ Δ² e^{Δ + 1} ≤ 1/2`. Then
Dobrushin's condition holds on `Λ` with `α = 1`. -/
theorem ottPolymer_crit_of_small [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Λ : Finset V} {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ : ∀ v ∈ Λ, (Λ.filter (G.Adj v)).card ≤ Δ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ * (Δ : ℝ) ^ 2 * Real.exp (Δ + 1) ≤ 1 / 2) (w : Finset V → ℂ)
    (hw : ∀ γ ⊆ Λ, (G.induce (γ : Set V)).Connected → ‖w γ‖ ≤ ρ ^ γ.card)
    (hw0 : ∀ γ ⊆ Λ, ¬(G.induce (γ : Set V)).Connected → w γ = 0) :
    ottPolymer_crit G w Λ 1 := by
  classical
  intro x _
  set b : ℝ := ρ * Real.exp (Δ + 1) with hb
  have hb0 : 0 ≤ b := mul_nonneg hρ0 (Real.exp_pos _).le
  set q : ℝ := (Δ : ℝ) ^ 2 * b with hq
  have hq0 : 0 ≤ q := mul_nonneg (by positivity) hb0
  have hq2 : q ≤ 1 / 2 := by
    rw [hq, hb]
    linarith
  have hbq : b ≤ q := by
    have h1 : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hΔ1)
    rw [hq]
    nlinarith
  set P := (Λ.powerset.filter (x ∈ ·)).filter (fun γ ↦ w γ ≠ 0) with hP
  have hPmem : ∀ γ ∈ P, γ ⊆ Λ ∧ x ∈ γ ∧ (G.induce (γ : Set V)).Connected := by
    intro γ hγ
    simp only [hP, Finset.mem_filter, Finset.mem_powerset] at hγ
    exact ⟨hγ.1.1, hγ.1.2, by_contra fun hc ↦ hγ.2 (hw0 γ hγ.1.1 hc)⟩
  -- each polymer is dominated by a power of `b`
  have hterm : ∀ γ ∈ P, ‖w γ‖ * Real.exp (1 * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1)) ≤
      Real.exp (-1) * b ^ γ.card := by
    intro γ hγ
    obtain ⟨hγΛ, -, hconn⟩ := hPmem γ hγ
    have hN : ((ottPolymer_nbhd G Λ γ).card : ℝ) ≤ (Δ + 1) * γ.card := by
      exact_mod_cast ottPolymer_card_nbhd_le G hΔ hγΛ
    have hexp : Real.exp ((Δ + 1) * γ.card - 1) = Real.exp (-1) * Real.exp (Δ + 1) ^ γ.card := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    calc ‖w γ‖ * Real.exp (1 * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1))
        ≤ ρ ^ γ.card * Real.exp ((Δ + 1) * γ.card - 1) := by
          gcongr
          · exact hw γ hγΛ hconn
          · linarith
      _ = Real.exp (-1) * b ^ γ.card := by
          rw [hexp, hb, mul_pow]
          ring
  have he : Real.exp (-1) ≤ 1 / 2 := by
    have h1 : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith [Real.add_one_le_exp 1, Real.exp_pos (-1)]
  calc ∑ γ ∈ Λ.powerset.filter (x ∈ ·),
        ‖w γ‖ * Real.exp (1 * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1))
      = ∑ γ ∈ P, ‖w γ‖ * Real.exp (1 * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1)) := by
        rw [hP]
        refine (Finset.sum_filter_of_ne ?_).symm
        intro γ _ h h0
        exact h (by rw [h0, norm_zero, zero_mul])
    _ ≤ ∑ γ ∈ P, Real.exp (-1) * b ^ γ.card := Finset.sum_le_sum hterm
    _ = Real.exp (-1) * ∑ γ ∈ P, b ^ γ.card := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-1) * (2 * b) := mul_le_mul_of_nonneg_left
        (ottPolymer_sum_animals_le G hΔ x P hPmem hb0 hq2) (Real.exp_pos _).le
    _ ≤ 1 - Real.exp (-1) := by nlinarith [Real.exp_pos (-1)]

/-- **Small activities on connected polymers satisfy Dobrushin's condition**: the truncation to
connected sets of an activity with `‖w γ‖ ≤ ρ ^ |γ|` on connected `γ ⊆ Λ`, where
`ρ Δ² e^{Δ + 1} ≤ 1/2` and `Δ ≥ 1` bounds the degrees in `Λ`, satisfies Dobrushin's condition
with `α = 1`. -/
theorem ottPolymer_crit_trunc_of_small [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Λ : Finset V} {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ : ∀ v ∈ Λ, (Λ.filter (G.Adj v)).card ≤ Δ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ * (Δ : ℝ) ^ 2 * Real.exp (Δ + 1) ≤ 1 / 2) (w : Finset V → ℂ)
    (hw : ∀ γ ⊆ Λ, (G.induce (γ : Set V)).Connected → ‖w γ‖ ≤ ρ ^ γ.card) :
    ottPolymer_crit G (ottPolymer_trunc G w) Λ 1 :=
  ottPolymer_crit_of_small G hΔ1 hΔ hρ0 hρ _
    (fun γ hγ hc ↦ by rw [ottPolymer_trunc_of_connected hc]; exact hw γ hγ hc)
    fun _ _ hc ↦ ottPolymer_trunc_of_not_connected hc

/-- **Analytic logarithm for small activities.** Suppose every site of `Λ` has at most `Δ ≥ 1`
neighbours in `Λ`, and the activities `w z γ` of the connected sets `γ ⊆ Λ` are holomorphic in
`z ∈ U` with `‖w z γ‖ ≤ ρ ^ |γ|`, where `ρ Δ² e^{Δ + 1} ≤ 1/2`. Then the partition function
`Ξ_z(Λ)` of the connected polymers has a holomorphic logarithm `g` on `U` with `‖g z‖ ≤ |Λ|`;
wherever the activities are real, `g z` is real and equals `Real.log Ξ_z(Λ)`. One may take
`g z = ottPolymer_logXi G (ottPolymer_trunc G (w z)) Λ`. -/
theorem ottPolymer_exists_log_of_small [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Λ : Finset V} {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ : ∀ v ∈ Λ, (Λ.filter (G.Adj v)).card ≤ Δ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ * (Δ : ℝ) ^ 2 * Real.exp (Δ + 1) ≤ 1 / 2) (w : ℂ → Finset V → ℂ)
    {U : Set ℂ}
    (hdiff : ∀ γ ⊆ Λ, (G.induce (γ : Set V)).Connected → DifferentiableOn ℂ (fun z ↦ w z γ) U)
    (hw : ∀ z ∈ U, ∀ γ ⊆ Λ, (G.induce (γ : Set V)).Connected → ‖w z γ‖ ≤ ρ ^ γ.card) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U,
      Complex.exp (g z) = ottPolymer_Xi G (ottPolymer_trunc G (w z)) Λ ∧ ‖g z‖ ≤ Λ.card ∧
      ((∀ γ ⊆ Λ, (G.induce (γ : Set V)).Connected → (w z γ).im = 0) → (g z).im = 0 ∧
        (g z).re = Real.log (ottPolymer_Xi G (ottPolymer_trunc G (w z)) Λ).re) := by
  have hd : ∀ γ ⊆ Λ, DifferentiableOn ℂ (fun z ↦ ottPolymer_trunc G (w z) γ) U := by
    intro γ hγ
    by_cases hc : (G.induce (γ : Set V)).Connected
    · simpa only [ottPolymer_trunc_of_connected hc] using hdiff γ hγ hc
    · simp only [ottPolymer_trunc_of_not_connected hc]
      exact differentiableOn_const 0
  obtain ⟨g, hg, hprop⟩ := ottPolymer_exists_log G (fun z ↦ ottPolymer_trunc G (w z)) one_pos hd
    fun z hz ↦ ottPolymer_crit_trunc_of_small G hΔ1 hΔ hρ0 hρ (w z) (hw z hz)
  refine ⟨g, hg, fun z hz ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hprop z hz
  refine ⟨h1, by simpa using h2, fun hreal ↦ h3 fun γ hγ ↦ ?_⟩
  by_cases hc : (G.induce (γ : Set V)).Connected
  · rw [ottPolymer_trunc_of_connected hc]
    exact hreal γ hγ hc
  · rw [ottPolymer_trunc_of_not_connected hc, Complex.zero_im]

end Ising3D
