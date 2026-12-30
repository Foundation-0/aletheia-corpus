import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

theorem isUnit_natCast_of_prime_ne {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hne : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hne)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

theorem anchorFreeOf : AnchorFreeOf := by
  intro kits hRung hShear hFam A d n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hConfigurationRestrict, -, -, -, hOffMap, -, -, -, -, -, -, -, -, -, -, -, -, hHatOff, hHatMv, -, -, -, -,
    hOffSymm, -, hHatMono, -⟩ := kits.var
  obtain ⟨-, -, -, -, -, -, hOffIndep, -⟩ := kits.spread
  have rl := hRung K dep τ hN hS
  have sl := hShear K dep τ hN hS
  have hπ : 0 < K.π := hN.prob.1
  have hconf : IsConfiguration₂ (R.Z ∘ Sum.inr) (sz K dep ∘ Sum.inr) 0 :=
    hConfigurationRestrict R.Z (sz K dep) 0 R.conf Function.Embedding.inr
  obtain ⟨B, hB, hall⟩ := (hFam K hN (R.Z ∘ Sum.inr) (R.Z ∘ Sum.inr) (sz K dep ∘ Sum.inr) 1 hconf
    (fun α => (rl.size (.inr α)).2) rl.card.2.2).1
  have hoffF : Off (fun β ω => app (effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (base K dep τ β) ω) (mvF g R.F)
      (K.π / 4) :=
    hOffSymm _ _ _ (hOffMap _ _ _ hoff fun β v => v (base K dep τ β))
  refine ⟨insert q B, ?_, fun P hP hPB => ?_⟩
  · have h1 : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have hPq : P ≠ q := fun e => hPB (e ▸ Finset.mem_insert_self q B)
  have hPB' : P ∉ B := fun h => hPB (Finset.mem_insert_of_mem h)
  obtain ⟨E₀, hE₀⟩ := hall P hP hPB'
  obtain ⟨E, hE, hind⟩ := hOffIndep _ (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.depW α) R.disj hE₀
  have hq : IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := isUnit_natCast_of_prime_ne hPq n
  let U : (ZMod ((P : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : Blk dep → (EffectiveUpperChainIndex K dep → ℤ) → ℤ := fun β => (sl.ladder_top (((q : ℕ) : ℤ) ^ m) β).choose
  let Y : JetTheory.FiniteVariables.OmI R.I → EffectiveUpperChainIndex K dep → ℤ := fun c x => R.Z (.inl x) (extend R.I c)
  let w : BlockVariableName dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α => if α.2 then 1 else U ^ rr K τ (G.Blk.l α.1)
  let s : JetTheory.FiniteVariables.OmI R.I → BlockVariableName dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((fs α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : JetTheory.FiniteVariables.OmI R.I → (BlockVariableName dep → ZMod ((P : ℕ) ^ n)) ≃ (BlockVariableName dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := JetTheory.Indep.shear hE.1 hind e
  let E₁ : BlockVariableName dep → NameSampleSpace → ZMod ((P : ℕ) ^ n) := fun α ω => e (JetTheory.CoordinateRestriction₂ R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (Sum.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((app (effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (base K dep τ β) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨β, b⟩ := β
    cases b
    · have hl := (sl.ladder_top (((q : ℕ) : ℤ) ^ m) β).choose_spec (fun α => R.Z α ω)
      have hY : Y (JetTheory.CoordinateRestriction₂ R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => JetTheory.FiniteVariables.apply_extend_coordinateRestriction (R.depY x) ω
      have hw : ((w (β, false) : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
          (((((q : ℕ) : ℤ) ^ m) ^ rr K τ (G.Blk.l β) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [w, U, Bool.false_eq_true, if_false, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (JetTheory.CoordinateRestriction₂ R.I ω) (β, false) =
          ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, if_false, hY]
      calc E₁ (β, false) ω = s (JetTheory.CoordinateRestriction₂ R.I ω) (β, false) +
            (w (β, false) : ZMod ((P : ℕ) ^ n)) * E (β, false) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) +
            (((((q : ℕ) : ℤ) ^ m) ^ rr K τ (G.Blk.l β) : ℤ) : ZMod ((P : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          rw [hs, hw, h (β, false)]
        _ = ((app (effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (base K dep τ (β, false)) ω : ℤ) :
              ZMod ((P : ℕ) ^ n)) := by
          show _ = ((effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m) (fun α => R.Z α ω) (base K dep τ (β, false)) : ℤ) :
            ZMod ((P : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ (β, true) ω = s (JetTheory.CoordinateRestriction₂ R.I ω) (β, true) +
            (w (β, true) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          simp only [s, w, if_true, Units.val_one, one_mul, zero_add, h (β, true)]
        _ = _ := rfl
  have hE₁ : HatAt ((P : ℕ) ^ n) (fun β ω => app (effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (base K dep τ β) ω)
      E₁ K.π := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    by_contra hc
    push_neg at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have hE₂ : HatAt ((P : ℕ) ^ n) (mvF g R.F) E₁ (K.π + K.π / 4) := hHatOff _ _ _ E₁ K.π (K.π / 4) hE₁ hoffF
  have hloc : ∀ β, Loc (mvF g R.F β) := fun β => (R.conf.1 (base K dep τ β)).variableMap₅ g
  have hE₃ := hHatMv _ (mvF g R.F) E₁ _ hE₂ hloc g⁻¹
  have hback : mvF g⁻¹ (mvF g R.F) = R.F := by
    funext β
    show variableMap₂ (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hE₃
  refine ⟨fun α => variableMap₂ g⁻¹ (E₁ α), hHatMono _ _ _ _ _ hE₃ (by linarith), ?_⟩
  have hfix : (fun ω α => variableMap₂ g⁻¹⁻¹ (variableMap₂ g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    show variableMap₂ (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rw [hfix]
  exact hI

end AbcNumberFields.E.Scale
