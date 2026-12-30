import AbcConjecture.NumberFields.RootDiscriminantBound.RemovalStages

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module

def DualHouseLower : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  InDual (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-logRootDisc F) ≤ house x

def MultiplierLine : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-logRootDisc F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ InDual (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, InDual (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def MultiplierLineOf : Prop := DualHouseLower → MultiplierLine

def IntegerBallCount : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * coverRadius F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def DualClassCount : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), IsEvenFrame b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, InDual b t) ∧
    ∀ g, InDual b g → ∃ t ∈ T, InDual (id : 𝓞 F → 𝓞 F) (g - t)

def IdealBoxCount : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def NearClassCount : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, InDual b l → ∃ t ∈ T, InDual (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ NearDual b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, InDual (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def RandomMultiplierCut : Prop := IntegerBallCount → DualClassCount → IdealBoxCount →
  NearClassCount → MultiplierLine → RandomMultiplier

theorem randomMultiplier_of_cut (hl : DualHouseLower) (hlo : MultiplierLineOf)
    (hb : IntegerBallCount) (hc : DualClassCount) (hi : IdealBoxCount) (hn : NearClassCount)
    (h : RandomMultiplierCut) : RandomMultiplier :=
  h hb hc hi hn (hlo hl)

end AbcNumberFields.DegreeFree
