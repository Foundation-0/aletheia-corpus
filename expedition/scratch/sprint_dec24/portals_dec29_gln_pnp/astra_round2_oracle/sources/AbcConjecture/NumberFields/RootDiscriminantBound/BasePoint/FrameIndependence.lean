import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main
import AbcConjecture.NumberFields.Effective.SymmetryLemma.IndependentUniformApproximations

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E
open AbcNumberFields.E.Scale (app)
open AbcNumberFields.G (Blk BlockVariableName)

namespace AnchorFree

theorem isUnit_natCast_of_prime_ne {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hne : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hne)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end AnchorFree

theorem anchorFreeOf : AnchorFreeOf := by
  intro hMostTorsionFarFromZeros hRung hShear hBox A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hConfigurationRestrict, -, -, -, hOffMap, -, -, -, -, -, -, -, -, -, -, -, -, hHatOff, hHatMv,
    -, -, -, -, hOffSymm, -, hHatMono, -⟩ := varTop
  have hOffIndep : Spread.HatOffIndep := Spread.SymmetryLemma.UniformApproximation.hatOffIndep varTop
  have rl := hRung K dep τ hN hS
  have sl := hShear K dep τ hN hS
  have hπ : 0 < K.π := hN.prob.1
  let e₀ : BlockVariableName dep × K.C ↪ VariableIndex K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have hconf : IsConfiguration₂ (R.Z ∘ e₀) (K.fl (sz K dep ∘ Sum.inr)) 0 :=
    hConfigurationRestrict R.Z (K.fl (sz K dep)) 0 R.conf e₀
  have hfam := ((hBox K hN).2 (R.Z ∘ e₀) (sz K dep ∘ Sum.inr) hconf rl.card.2.2).1
    (fun α => (rl.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : BlockVariableName dep × K.C → IVar := fun β ω => app (each (chainPartialSum K dep τ u)) R.Z (base K dep τ β.1, β.2) ω
  have hoffF : Off L (mvF g R.F) (K.π / 4) :=
    hOffSymm _ _ _ (hOffMap _ _ _ hoff fun (β : BlockVariableName dep × K.C) v => v (base K dep τ β.1, β.2))
  change K.S.Most 1 _
  refine (hMostTorsionFarFromZeros K.S).mono ((hMostTorsionFarFromZeros K.S).ne q) le_rfl fun P hP hPq => ?_
  obtain ⟨E₀, hE₀⟩ := hfam P hP
  obtain ⟨E, hE, hind⟩ :=
    hOffIndep _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.depW α.1 α.2) R.disj hE₀
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    AnchorFree.isUnit_natCast_of_prime_ne hPq n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : Blk dep → (UpperChainIndex K dep → ℤ) → ℤ := fun β => (sl.ladder_top u β).choose
  let Y : JetTheory.FiniteVariables.OmI R.I → K.C → UpperChainIndex K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (extend R.I c)
  let w : BlockVariableName dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ rr K τ (G.Blk.l α.1.1)
  let s : JetTheory.FiniteVariables.OmI R.I → BlockVariableName dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : JetTheory.FiniteVariables.OmI R.I →
      (BlockVariableName dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (BlockVariableName dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := JetTheory.Indep.shear hE.1 hind e
  let E₁ : BlockVariableName dep × K.C → NameSampleSpace → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (JetTheory.CoordinateRestriction₂ R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.ladder_top u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (JetTheory.CoordinateRestriction₂ R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => JetTheory.FiniteVariables.apply_extend_coordinateRestriction (R.depY x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ rr K τ (G.Blk.l β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (JetTheory.CoordinateRestriction₂ R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (JetTheory.CoordinateRestriction₂ R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ rr K τ (G.Blk.l β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((chainPartialSum K dep τ u (fun α => R.Z (α, I) ω) (base K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (JetTheory.CoordinateRestriction₂ R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have hE₁ : HatAt ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have hE₂ : HatAt ((P.1 : ℕ) ^ n) (mvF g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    hHatOff _ _ _ E₁ _ (K.π / 4) hE₁ hoffF
  have hloc : ∀ β, Loc (mvF g R.F β) := fun β => (R.conf.1 (base K dep τ β.1, β.2)).variableMap₅ g
  have hE₃ := hHatMv _ (mvF g R.F) E₁ _ hE₂ hloc g⁻¹
  have hback : mvF g⁻¹ (mvF g R.F) = R.F := by
    funext β
    change variableMap₂ (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hE₃
  refine ⟨fun α => variableMap₂ g⁻¹ (E₁ α), hHatMono _ _ _ _ _ hE₃ (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => variableMap₂ g ((fun α => variableMap₂ g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change variableMap₂ (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end AbcNumberFields.DegreeFree.Layer.Bounded
