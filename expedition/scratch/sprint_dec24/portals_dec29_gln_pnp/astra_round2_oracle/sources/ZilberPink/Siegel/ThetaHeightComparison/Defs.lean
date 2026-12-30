import ZilberPink.Siegel.SiegelMethodStatements

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix

def IsQuarterTransversal₂ {g M : ℕ} (T : Finset (LevelCharacteristic g M)) : Prop :=
  (∀ c ∈ T, ∀ i, M ∣ 4 * (c i : ℕ)) ∧
    Set.BijOn (fun (c : LevelCharacteristic g M) i => 4 * (c i : ℕ) / M % 2) (T : Set (LevelCharacteristic g M)) {e | ∀ i, e i < 2}

open Classical in
def QuarterTransversals (g M : ℕ) : Finset (Finset (LevelCharacteristic g M)) := Finset.univ.filter IsQuarterTransversal₂

theorem mem_quarterTransversals {g M : ℕ} {T : Finset (LevelCharacteristic g M)} : T ∈ QuarterTransversals g M ↔ IsQuarterTransversal₂ T := by simp [QuarterTransversals]

def QuarterTransversalBase : Prop := ∀ g (c : ℝ), 0 < c → Lev fun M => 4 ∣ M ∧ Base g M c (QuarterTransversals g M)

def QuarterTransversalLevel : Prop := ∀ g, Lev fun M => Lvl g M (QuarterTransversals g M)

def ThetaPointConjugation : Prop := ∀ g, Lev fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ siegel g, ∃ τ' ∈ siegel g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : SymplecticIndex g → ℤ, σ (th τ fun i => (y i : ℚ) / L) =
      κ * th τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : Mat g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem thetaBaseExists_of_quarterTransversalBase (h : QuarterTransversalBase) : ThetaBaseExists := fun g c hc =>
  let ⟨M₀, h0, hM⟩ := h g c hc
  ⟨M₀, h0, fun M m d => ⟨(hM M m d).1, _, (hM M m d).2⟩⟩

theorem quarterTransversalLevel_of_base_of_reduction (hB : QuarterTransversalBase) (hR : SiegelReductionExists) (hA : A1) : QuarterTransversalLevel := by
  intro g
  obtain ⟨c, hc, hred⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, hray⟩ := hA g c hc
  obtain ⟨M₀, h0, hM⟩ := hB g c' h1
  exact ⟨M₀, h0, fun M m d => ⟨m, (hM M m d).1, c, c', η, h1, h2, h3, hred, hray, (hM M m d).2⟩⟩

end SiegelZilberPink
