import Ising.Shared.LowTemperature.Analysis.Contour
import Ising.Shared.LowTemperature.Analysis.Definitions

/-!
# The low-temperature obstruction, analytic endpoint: the zero-free polydisc
(`LT-KP-BOUND`, `LT-EXTERNAL-CLUSTER` discharged by Dobrushin's criterion)

On the closed polydisc `|q|, |u| ≤ ρ = e^{-24}` the partition polynomial `Ξ_L(q, u)` has no zero,
for every `L`. Choose square roots `s₀² = q`, `s₁² = u` and give the bonds of direction `0` the
weight `s₀`, the others `s₁`; by the evenness of the directional boundaries,
`Ξ_L(q, u) = Σ_{T ⊆ Λ_L} ∏_{b ∈ ∂T} φ b` is the contour gas of `LowTAnContour`. Its activities
are bounded by `(e^{-12})^{|γ|}`, the proximity graph has degree at most `Δ = 81`, and with
`α = 1/82` the weighted lattice-animal bound gives Dobrushin's criterion
`Σ_{γ ∋ x} |w γ| e^{α(|N[γ]| - 1)} ≤ 1 - e^{-α}`; Dobrushin's theorem (proved in the library,
`ottPolymer_Xi_ne_zero`) gives zero-freeness. No external cluster-expansion theorem is used.
-/

open Finset

namespace Ising3D

/-- **Dobrushin's criterion for small activities, general `α`.** If every site of `Λ` has at
most `Δ` neighbours in `Λ`, the activity vanishes on the subsets of `Λ` that are not connected
and is bounded by `ρ ^ |γ|` on the connected ones, and `b = ρ e^{α(Δ + 1)}` satisfies
`Δ² b ≤ 1/2` and `2 b ≤ e^α - 1`, then Dobrushin's condition holds on `Λ` with parameter
`α ≥ 0`. -/
theorem lowTA_crit_of_small {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Λ : Finset V} {Δ : ℕ} (hΔ : ∀ v ∈ Λ, (Λ.filter (G.Adj v)).card ≤ Δ) {α ρ : ℝ}
    (hα : 0 ≤ α) (hρ0 : 0 ≤ ρ) (h1 : (Δ : ℝ) ^ 2 * (ρ * Real.exp (α * (Δ + 1))) ≤ 1 / 2)
    (h2 : 2 * (ρ * Real.exp (α * (Δ + 1))) ≤ Real.exp α - 1) (w : Finset V → ℂ)
    (hw : ∀ γ ⊆ Λ, (G.induce (γ : Set V)).Connected → ‖w γ‖ ≤ ρ ^ γ.card)
    (hw0 : ∀ γ ⊆ Λ, ¬(G.induce (γ : Set V)).Connected → w γ = 0) :
    ottPolymer_crit G w Λ α := by
  classical
  intro x _
  set b : ℝ := ρ * Real.exp (α * (Δ + 1)) with hb
  have hb0 : 0 ≤ b := mul_nonneg hρ0 (Real.exp_pos _).le
  set P := (Λ.powerset.filter (x ∈ ·)).filter (fun γ ↦ w γ ≠ 0) with hP
  have hPmem : ∀ γ ∈ P, γ ⊆ Λ ∧ x ∈ γ ∧ (G.induce (γ : Set V)).Connected := by
    intro γ hγ
    simp only [hP, Finset.mem_filter, Finset.mem_powerset] at hγ
    exact ⟨hγ.1.1, hγ.1.2, by_contra fun hc ↦ hγ.2 (hw0 γ hγ.1.1 hc)⟩
  have hterm : ∀ γ ∈ P, ‖w γ‖ * Real.exp (α * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1)) ≤
      Real.exp (-α) * b ^ γ.card := by
    intro γ hγ
    obtain ⟨hγΛ, -, hconn⟩ := hPmem γ hγ
    have hN : ((ottPolymer_nbhd G Λ γ).card : ℝ) ≤ (Δ + 1) * γ.card := by
      exact_mod_cast ottPolymer_card_nbhd_le G hΔ hγΛ
    have hexp : Real.exp (α * ((Δ + 1) * γ.card - 1)) =
        Real.exp (-α) * Real.exp (α * (Δ + 1)) ^ γ.card := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    calc ‖w γ‖ * Real.exp (α * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1))
        ≤ ρ ^ γ.card * Real.exp (α * ((Δ + 1) * γ.card - 1)) :=
          mul_le_mul (hw γ hγΛ hconn)
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hα))
            (Real.exp_pos _).le (pow_nonneg hρ0 _)
      _ = Real.exp (-α) * b ^ γ.card := by
          rw [hexp, hb, mul_pow]
          ring
  calc ∑ γ ∈ Λ.powerset.filter (x ∈ ·),
        ‖w γ‖ * Real.exp (α * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1))
      = ∑ γ ∈ P, ‖w γ‖ * Real.exp (α * (((ottPolymer_nbhd G Λ γ).card : ℝ) - 1)) := by
        rw [hP]
        refine (Finset.sum_filter_of_ne ?_).symm
        intro γ _ h h0
        exact h (by rw [h0, norm_zero, zero_mul])
    _ ≤ ∑ γ ∈ P, Real.exp (-α) * b ^ γ.card := Finset.sum_le_sum hterm
    _ = Real.exp (-α) * ∑ γ ∈ P, b ^ γ.card := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-α) * (2 * b) := mul_le_mul_of_nonneg_left
        (ottPolymer_sum_animals_le G hΔ x P hPmem hb0 h1) (Real.exp_pos _).le
    _ ≤ 1 - Real.exp (-α) := by
        have he : Real.exp (-α) * Real.exp α = 1 := by
          rw [← Real.exp_add]
          simp
        nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-α)).le, Real.exp_pos (-α)]

/-- The directional boundary of `T` is the symmetric difference of `T` and its translate by
`-e_i`, hence has even cardinality. -/
theorem lowTA_bdry_card_even (i : Fin 3) (T : Finset Site) : Even (lowT_bdry i T).card := by
  set S := T.image (· - unitVec i) with hS
  have hST : S.card = T.card :=
    Finset.card_image_of_injective _ fun a b h ↦ by simpa using h
  have hmem : ∀ v, v ∈ S ↔ v + unitVec i ∈ T := by
    intro v
    simp only [hS, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro h
      exact ⟨v + unitVec i, h, by simp⟩
  have heq : lowT_bdry i T = (T \ S) ∪ (S \ T) := by
    ext v
    simp only [lowT_bdry, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, ← hS, hmem]
    tauto
  have hdisj : Disjoint (T \ S) (S \ T) := disjoint_sdiff_sdiff
  have h1 := Finset.card_sdiff_add_card_inter T S
  have h2 := Finset.card_sdiff_add_card_inter S T
  rw [Finset.inter_comm] at h2
  rw [heq, Finset.card_union_of_disjoint hdisj]
  exact ⟨(T \ S).card, by omega⟩

/-- For `T ⊆ Λ_L`, the broken bonds of direction `i` in the ambient cube are the directional
boundary `lowT_bdry i T`. -/
theorem lowTA_cut_filter_dir {L : ℕ} {T : Finset Site} (hT : T ⊆ lowT_cube L) (i : Fin 3) :
    (peierlsCut (cube (L + 2)) T).filter (fun b ↦ b.2 = i) =
      (lowT_bdry i T).image fun v ↦ (v, i) := by
  ext ⟨v, j⟩
  simp only [Finset.mem_filter, mem_peierlsCut, Finset.mem_image, lowT_bdry, Finset.mem_union,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨-, hx⟩, rfl⟩
    refine ⟨v, ⟨?_, by tauto⟩, rfl, rfl⟩
    by_cases hv : v ∈ T
    · exact Or.inl hv
    · have hv' : v + unitVec j ∈ T := by tauto
      exact Or.inr ⟨v + unitVec j, hv', add_sub_cancel_right v (unitVec j)⟩
  · rintro ⟨w, ⟨-, hx⟩, rfl, rfl⟩
    refine ⟨⟨lowTA_R_subset_bonds L (lowTA_mem_R.2 ?_), by tauto⟩, rfl⟩
    by_cases hw : w ∈ T
    · exact Or.inl (hT hw)
    · exact Or.inr (hT (by tauto))

/-- The product of the direction weights over the broken bonds of `T ⊆ Λ_L`. -/
theorem lowTA_prod_cut_dir {L : ℕ} {T : Finset Site} (hT : T ⊆ lowT_cube L) (s₀ s₁ : ℂ) :
    ∏ b ∈ peierlsCut (cube (L + 2)) T, (if b.2 = 0 then s₀ else s₁) =
      s₀ ^ (lowT_bdry 0 T).card * s₁ ^ ((lowT_bdry 1 T).card + (lowT_bdry 2 T).card) := by
  rw [← Finset.prod_fiberwise (peierlsCut (cube (L + 2)) T) (fun b ↦ b.2)
    (fun b ↦ if b.2 = 0 then s₀ else s₁), Fin.prod_univ_three]
  simp only [lowTA_cut_filter_dir hT]
  rw [Finset.prod_image (fun a _ b _ h ↦ (Prod.mk.inj h).1),
    Finset.prod_image (fun a _ b _ h ↦ (Prod.mk.inj h).1),
    Finset.prod_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
  simp only [Fin.isValue, ↓reduceIte, Finset.prod_const, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, pow_add, mul_assoc]

/-- `Ξ_L(q, u) = Σ_{T ⊆ Λ_L} q^{A(T)} u^{B(T)}` at a complex point. -/
theorem lowTA_aeval_Xi (L : ℕ) (z : ℂ × ℂ) :
    MvPolynomial.aeval ![z.1, z.2] (lowT_Xi L) =
      ∑ T ∈ (lowT_cube L).powerset, z.1 ^ lowT_A T * z.2 ^ lowT_B T := by
  simp [lowT_Xi, map_sum, map_mul, map_pow, MvPolynomial.aeval_X]

/-- `e^{-12}` is small: `e^{11} ≥ 13122`. -/
theorem lowTA_exp_eleven : (13122 : ℝ) ≤ Real.exp 11 := by
  have h := Real.exp_one_gt_d9
  have h11 : Real.exp 11 = Real.exp 1 ^ 11 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [h11]
  calc (13122 : ℝ) ≤ 2.7 ^ 11 := by norm_num
    _ ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) (by linarith) 11

/-- **Zero-free polydisc.** For every `L` and every `(q, u)` with `|q|, |u| ≤ e^{-24}`,
`Ξ_L(q, u) ≠ 0`. -/
theorem lowTA_Xi_ne_zero (L : ℕ) (z : ℂ × ℂ) (h1 : ‖z.1‖ ≤ lowTA_rho) (h2 : ‖z.2‖ ≤ lowTA_rho) :
    MvPolynomial.aeval ![z.1, z.2] (lowT_Xi L) ≠ 0 := by
  classical
  set s₀ : ℂ := z.1 ^ (2⁻¹ : ℂ)
  set s₁ : ℂ := z.2 ^ (2⁻¹ : ℂ)
  have hs₀ : s₀ ^ 2 = z.1 := Complex.cpow_ofNat_inv_pow z.1 2
  have hs₁ : s₁ ^ 2 = z.2 := Complex.cpow_ofNat_inv_pow z.2 2
  have hsq : Real.exp (-24) = Real.exp (-12) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have hle : ∀ s : ℂ, ‖s ^ 2‖ ≤ lowTA_rho → ‖s‖ ≤ Real.exp (-12) := by
    intro s hs
    rw [norm_pow, lowTA_rho, hsq] at hs
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 hs
  have hb₀ : ‖s₀‖ ≤ Real.exp (-12) := hle s₀ (by rw [hs₀]; exact h1)
  have hb₁ : ‖s₁‖ ≤ Real.exp (-12) := hle s₁ (by rw [hs₁]; exact h2)
  set φ : Site × Fin 3 → ℂ := fun b ↦ if b.2 = 0 then s₀ else s₁ with hφ
  have hφb : ∀ b, ‖φ b‖ ≤ Real.exp (-12) := by
    intro b
    simp only [hφ]
    split_ifs
    · exact hb₀
    · exact hb₁
  -- the polynomial is the contour gas
  have hgas : MvPolynomial.aeval ![z.1, z.2] (lowT_Xi L) = lowTA_cXi L φ := by
    rw [lowTA_aeval_Xi, lowTA_cXi_eq]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [lowTA_prod_cut_dir (Finset.mem_powerset.1 hT), ← hs₀, ← hs₁, ← pow_mul, ← pow_mul,
      lowT_A, lowT_B, Nat.mul_div_cancel' (even_iff_two_dvd.1 (lowTA_bdry_card_even 0 T)),
      Nat.mul_div_cancel' (even_iff_two_dvd.1 ((lowTA_bdry_card_even 1 T).add
        (lowTA_bdry_card_even 2 T)))]
  rw [hgas]
  -- Dobrushin's criterion with `Δ = 81`, `α = 1/82`
  have hΔ : ∀ v ∈ lowTA_R L, ((lowTA_R L).filter (peierlsGraph.Adj v)).card ≤ 81 :=
    fun v _ ↦ peierlsGraph_degree_le v _ fun u hu ↦ (Finset.mem_filter.1 hu).2
  have hexp1 : Real.exp (-12) * Real.exp ((1 / 82 : ℝ) * ((81 : ℕ) + 1)) = Real.exp (-11) := by
    rw [← Real.exp_add]
    norm_num
  have he11 : Real.exp (-11) * Real.exp 11 = 1 := by
    rw [← Real.exp_add]
    simp
  have h13 := lowTA_exp_eleven
  have hpos := Real.exp_pos (-11)
  have hcrit : ottPolymer_crit peierlsGraph (ottPolymer_trunc peierlsGraph (lowTA_act L φ))
      (lowTA_R L) (1 / 82) := by
    refine lowTA_crit_of_small peierlsGraph hΔ (ρ := Real.exp (-12)) (by norm_num)
      (Real.exp_pos (-12)).le ?_ ?_ _ ?_ ?_
    · rw [hexp1]
      push_cast
      nlinarith
    · rw [hexp1]
      have := Real.add_one_le_exp (1 / 82 : ℝ)
      nlinarith
    · intro γ _ hc
      rw [ottPolymer_trunc_of_connected hc, lowTA_act]
      split_ifs
      · rw [norm_prod]
        calc ∏ b ∈ γ, ‖φ b‖ ≤ ∏ _b ∈ γ, Real.exp (-12) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun b _ ↦ hφb b
          _ = Real.exp (-12) ^ γ.card := Finset.prod_const _
      · rw [norm_zero]
        positivity
    · intro γ _ hc
      exact ottPolymer_trunc_of_not_connected hc
  exact ottPolymer_Xi_ne_zero peierlsGraph _ (by norm_num) hcrit (Finset.Subset.refl _)

end Ising3D
