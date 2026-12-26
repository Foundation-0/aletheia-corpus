/- Reading edition
Bounds how far an automorphism moves elements under a valuation, shows automorphisms
fixing both factors fix a compositum, and assembles a local form-norm bound over
composita.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open scoped NNReal ENNReal

namespace CompositumLocalNorm

theorem valuation_shift_bound {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {s : FinitePlace5} {v : Valuation F ℝ≥0}
    (hWitness : IsLocallyDiscreteExtension s v) {G : Set F} {α : F ≃ₐ[AlgebraicNumbers3] F} {ρ : ℝ≥0} (hRhoLt4 : ρ < 1)
    (hG : ∀ a ∈ G, v a ≤ 1 ∧ v (α a - a) ≤ ρ)
    (hRatio20 : ∀ x, v x ≤ 1 → ∃ a ∈ Subring.closure G, ∃ b ∈ Subring.closure G, v b = 1 ∧ x * b = a)
    (y : F) : v (α y - y) ≤ ρ * v y := by
  have ring : ∀ a ∈ Subring.closure G, v a ≤ 1 ∧ v (α a - a) ≤ ρ := fun a ha => by
    induction ha using Subring.closure_induction with
    | mem x hx => exact hG x hx
    | zero => simp
    | one => simp
    | add x y _ _ hx hy =>
      refine ⟨v.map_add_le hx.1 hy.1, ?_⟩
      rw [map_add, show α x + α y - (x + y) = (α x - x) + (α y - y) by ring]
      exact v.map_add_le hx.2 hy.2
    | neg x _ hx =>
      refine ⟨by rw [Valuation.map_neg]; exact hx.1, ?_⟩
      rw [map_neg, show -α x - -x = -(α x - x) by ring, Valuation.map_neg]
      exact hx.2
    | mul x y _ _ hx hy =>
      have hαx : v (α x) ≤ 1 := by
        rw [show α x = x + (α x - x) by ring]
        exact v.map_add_le hx.1 (hx.2.trans hRhoLt4.le)
      refine ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, ?_⟩
      rw [map_mul, show α x * α y - x * y = α x * (α y - y) + (α x - x) * y by ring]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]
        calc _ ≤ 1 * ρ := mul_le_mul' hαx hy.2
          _ = ρ := one_mul _
      · rw [map_mul]
        calc _ ≤ ρ * 1 := mul_le_mul' hx.2 hy.1
          _ = ρ := mul_one _
  have int : ∀ x, v x ≤ 1 → v (α x - x) ≤ ρ := fun x hx => by
    obtain ⟨a, ha, b, hb, vb, hxb⟩ := hRatio20 x hx
    have hRingA := ring a ha
    have hRingB := ring b hb
    have hValOne11 : v (α b) = 1 := by
      rw [show α b = b + (α b - b) by ring, v.map_add_eq_of_lt_left (by rw [vb]; exact hRingB.2.trans_lt hRhoLt4), vb]
    have key : (α x - x) * (α b * b) = (α a - a) * b - a * (α b - b) := by
      have : α x * α b = α a := by rw [← map_mul, hxb]
      linear_combination b * this - α b * hxb
    have : v ((α x - x) * (α b * b)) ≤ ρ := by
      rw [key]
      refine v.map_sub_le ?_ ?_
      · rw [map_mul, vb, mul_one]
        exact hRingA.2
      · rw [map_mul]
        calc _ ≤ 1 * ρ := mul_le_mul' hRingA.1 hRingB.2
          _ = ρ := one_mul _
    rwa [map_mul, map_mul, hValOne11, vb, mul_one, mul_one] at this
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨K, π, hK, -, hPiNeZero, -, hn⟩ := hWitness.level {y}
  obtain ⟨n, hn⟩ := hn y (hK (by simp)) hy
  have hValProd : v (algebraMap AlgebraicNumbers3 F (π ^ (-n))) * v y = 1 := by
    rw [hWitness.const, map_zpow₀, hn, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (s.v.ne_zero_iff.2 hPiNeZero))]
  have h := int (algebraMap AlgebraicNumbers3 F (π ^ (-n)) * y) (by rw [map_mul, hValProd])
  rw [map_mul, AlgEquiv.commutes, ← mul_sub, map_mul] at h
  calc v (α y - y) = (v (algebraMap AlgebraicNumbers3 F (π ^ (-n))) * v y) * v (α y - y) := by rw [hValProd, one_mul]
    _ = v y * (v (algebraMap AlgebraicNumbers3 F (π ^ (-n))) * v (α y - y)) := by ring
    _ ≤ v y * ρ := mul_le_mul' le_rfl h
    _ = ρ * v y := mul_comm _ _

theorem fixes_compositum_of_fixes_factors {F₁ F₂ F : Type} [Field F₁] [Field F₂] [Field F] [Algebra AlgebraicNumbers3 F₁] [Algebra AlgebraicNumbers3 F₂]
    [Algebra AlgebraicNumbers3 F] {i₁ : F₁ →ₐ[AlgebraicNumbers3] F} {i₂ : F₂ →ₐ[AlgebraicNumbers3] F} (hP : isCompositumPair i₁ i₂) {α : F ≃ₐ[AlgebraicNumbers3] F}
    (h₁ : ∀ a, α (i₁ a) = i₁ a) (h₂ : ∀ a, α (i₂ a) = i₂ a) (y : F) : α y = y := by
  have e : Set.EqOn (α : F →+* F) (RingHom.id F) (Set.range (i₂ : F₂ →+* F) ∪ Set.range (i₁ : F₁ →+* F)) := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact h₂ a
    · exact h₁ a
  exact RingHom.eqOn_field_closure e (by rw [hP.2.2]; exact Subfield.mem_top y)

theorem mul_mul_le_of_forall_lt {c N₁ N₂ R : ℝ≥0∞} (h : ∀ a < N₁, ∀ b < N₂, c * (a * b) ≤ R) : c * (N₁ * N₂) ≤ R := by
  rw [show c * (N₁ * N₂) = N₂ * (N₁ * c) by ring]
  refine ENNReal.mul_le_of_forall_lt fun b hb X hX => le_trans (mul_le_mul' le_rfl hX.le) ?_
  rw [show b * (N₁ * c) = N₁ * (c * b) by ring]
  refine ENNReal.mul_le_of_forall_lt fun a ha d hd => ?_
  calc a * d ≤ a * (c * b) := mul_le_mul' le_rfl hd.le
    _ = c * (a * b) := by ring
    _ ≤ R := h a ha b hb

theorem le_norm_of_admissible_value {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ} {s : FinitePlace5} {φ : F} {x : Fin g → F}
    {v : Valuation F ℝ≥0} {t : ℝ≥0} (h : isFormNormAt s v (tripleForm AlgebraicNumbers3 φ x) t) : (t : ℝ≥0∞) ≤ localFormNorm s φ x :=
  le_iSup₂_of_le v t (le_iSup (fun _ : isFormNormAt s v (tripleForm AlgebraicNumbers3 φ x) t => (t : ℝ≥0∞)) h)

end CompositumLocalNorm

open CompositumLocalNorm in
public theorem compositum_local_norm_bound : compositumNormStep := by
  intro hconst hSpec hlift hMain16 E₁ F₁ _ _ _ _ _ _ E₂ F₂ _ _ _ _ _ _ F _ _ i₁ i₂ s l g φ₁ x₁ φ₂ x₂ σ₁ σ₂ σ τ y
    ζ hl d₁ d₂ hP h₁ h₂ h₃ h₄ hy hζ hrel
  have hRoot := ((hconst s).2.2.2 l ζ hl hζ).1
  have hζ1 : ζ ≠ 1 := hζ.ne_one hl.one_lt
  have hTauNe : τ y ≠ 0 := (map_ne_zero τ).2 hy
  have hSigmaNe : σ y ≠ 0 := (map_ne_zero σ).2 hy
  have ζ' : algebraMap AlgebraicNumbers3 F ζ ≠ 1 := fun e => hζ1 ((algebraMap AlgebraicNumbers3 F).injective (by rw [e, map_one]))
  have hSigma1Ne : σ₁ ≠ 1 := fun e => by
    have fix := fixes_compositum_of_fixes_factors hP (α := σ) (fun a => by rw [h₁ a, e, AlgEquiv.one_apply]) h₂
    simp only [fix] at hrel
    have : (algebraMap AlgebraicNumbers3 F ζ - 1) * (y * τ y) = 0 := by linear_combination -hrel
    exact ζ' (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hy hTauNe)))
  have hSigma2Ne : σ₂ ≠ 1 := fun e => by
    have fix := fixes_compositum_of_fixes_factors hP (α := τ) h₃ (fun a => by rw [h₄ a, e, AlgEquiv.one_apply])
    simp only [fix] at hrel
    have : (algebraMap AlgebraicNumbers3 F ζ - 1) * (σ y * y) = 0 := by linear_combination -hrel
    exact ζ' (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero hSigmaNe hy)))
  have bound : ∀ (v₁ : Valuation F₁ ℝ≥0) (v₂ : Valuation F₂ ℝ≥0) (t₂ ρ₁ ρ₂ : ℝ≥0), IsLocallyDiscreteExtension s v₁ →
      isFormNormAt s v₂ (tripleForm AlgebraicNumbers3 (algebraMap E₂ F₂ φ₂) (algebraMap E₂ F₂ ∘ x₂)) t₂ →
      ρ₁ < 1 → (∀ y, v₁ (σ₁ y - y) ≤ ρ₁ * v₁ y) → ρ₂ < 1 → (∀ y, v₂ (σ₂ y - y) ≤ ρ₂ * v₂ y) →
      s.v l ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) := by
    intro v₁ v₂ t₂ ρ₁ ρ₂ p₁ hn₂ hRho1LtOne c₁ hRho2LtOne c₂
    obtain ⟨T, -, hT, -⟩ := ((hSpec F₂ s v₂ g).2 _ _ hn₂).1
    obtain ⟨v, hWitness, hv₁, hv₂, hVSpec⟩ := hMain16 F₁ F₂ F i₁ i₂ s v₁ v₂ g T hP p₁ hT
    have hσ := valuation_shift_bound hWitness hRho1LtOne (α := σ) (fun a ha => by
      rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨(hv₁ b).trans_le hb, ?_⟩
        rw [h₁ b, ← map_sub, hv₁]
        exact (c₁ b).trans (mul_le_of_le_one_right' hb)
      · refine ⟨(hv₂ b).trans_le hb, ?_⟩
        rw [h₂ b, sub_self, map_zero]
        exact zero_le) hVSpec
    have hτ := valuation_shift_bound hWitness hRho2LtOne (α := τ) (fun a ha => by
      rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · refine ⟨(hv₁ b).trans_le hb, ?_⟩
        rw [h₃ b, sub_self, map_zero]
        exact zero_le
      · refine ⟨(hv₂ b).trans_le hb, ?_⟩
        rw [h₄ b, ← map_sub, hv₂]
        exact (c₂ b).trans (mul_le_of_le_one_right' hb)) hVSpec
    have hu1 : v (τ y / y - 1) ≤ ρ₂ := by
      rw [show τ y / y - 1 = (τ y - y) / y by rw [sub_div, div_self hy], map_div₀,
        div_le_iff₀ (pos_iff_ne_zero.2 (v.ne_zero_iff.2 hy))]
      exact hτ y
    have hRatioVal : v (τ y / y) = 1 := by
      rw [show τ y / y = 1 + (τ y / y - 1) by ring,
        v.map_add_eq_of_lt_left (by rw [map_one]; exact hu1.trans_lt hRho2LtOne), map_one]
    have hSigmaRatio : σ (τ y / y) = algebraMap AlgebraicNumbers3 F ζ * (τ y / y) := by
      rw [map_div₀, div_eq_iff hSigmaNe]
      field_simp
      linear_combination hrel
    have key : s.v (ζ - 1) ≤ ρ₁ * ρ₂ := by
      have h := hσ (τ y / y - 1)
      rw [map_sub σ, map_one σ, hSigmaRatio, show algebraMap AlgebraicNumbers3 F ζ * (τ y / y) - 1 - (τ y / y - 1) =
        algebraMap AlgebraicNumbers3 F (ζ - 1) * (τ y / y) by rw [map_sub (algebraMap AlgebraicNumbers3 F), map_one]; ring, map_mul, hRatioVal, mul_one,
        hWitness.const] at h
      exact h.trans (mul_le_mul' le_rfl hu1)
    rw [← hRoot, ← mul_pow]
    exact pow_le_pow_left₀ zero_le key _
  refine mul_mul_le_of_forall_lt fun a ha b hb => ?_
  lift a to ℝ≥0 using ha.ne_top
  lift b to ℝ≥0 using hb.ne_top
  obtain ⟨v₁, t₁, ρ₁, hn₁, ht₁, hl₁, c₁⟩ := hlift E₁ F₁ s l g φ₁ x₁ σ₁ a hl d₁ hSigma1Ne ha
  obtain ⟨v₂, t₂, ρ₂, hn₂, ht₂, hl₂, c₂⟩ := hlift E₂ F₂ s l g φ₂ x₂ σ₂ b hl d₂ hSigma2Ne hb
  have hρ : s.v l ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) := by
    rcases c₁ with rfl | ⟨hRho1LtOne, c₁⟩
    · rwa [one_pow, one_mul]
    rcases c₂ with rfl | ⟨hRho2LtOne, c₂⟩
    · rwa [one_pow, mul_one]
    exact bound v₁ v₂ t₂ ρ₁ ρ₂ hn₁.1 hn₂ hRho1LtOne c₁ hRho2LtOne c₂
  refine le_trans ?_ (mul_le_mul' (le_norm_of_admissible_value hn₁) (le_norm_of_admissible_value hn₂))
  rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  calc s.v l * (a * b) ≤ ρ₁ ^ (l - 1) * ρ₂ ^ (l - 1) * (a * b) := mul_le_mul' hρ le_rfl
    _ = (a * ρ₁ ^ (l - 1)) * (b * ρ₂ ^ (l - 1)) := by ring
    _ ≤ t₁ * t₂ := mul_le_mul' ht₁ ht₂

end ArithmeticCore.AbelianHeights2.Dual
