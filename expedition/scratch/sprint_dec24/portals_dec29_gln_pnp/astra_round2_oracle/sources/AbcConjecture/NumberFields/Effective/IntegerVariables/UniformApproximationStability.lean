import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Var
open AbcFoundations AbcFoundations.Heights

theorem prob_or_le_add (A B : NameSampleSpace → Prop) : pr (fun ω => A ω ∨ B ω) ≤ pr A + pr B := by
  show UniformNameMeasure.real {ω | A ω ∨ B ω} ≤ UniformNameMeasure.real {ω | A ω} + UniformNameMeasure.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)

theorem hatOff : HatOff := by
  intro σ _ _ q _ Z Z' E p π h hZ
  refine ⟨h.1, ?_⟩
  refine (ShearDivision.residue_prob_mono (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α, Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((prob_or_le_add _ _).trans (add_le_add h.2 hZ))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem hatMv : HatMv := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.pair (JetTheory.Loc.pi hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.variableMap₃ g, (JetTheory.prob_renameVar g hA).le.trans h.2⟩

theorem hatHom : HatHom := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs hZ
  refine ⟨h.1.comp (JetTheory.balanced_hom Φ hs), ?_⟩
  refine (ShearDivision.residue_prob_mono fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) :=
    funext fun α => by_contra fun hne => hcon ⟨α, hne⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (hZ ω)) β)

theorem hatShr : HatShear := by
  intro σ _ _ q _ Z E p α γ β χ h hne hu
  have hZ : ∀ ω, ShearDivision.shearHom α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) =
      fun δ => (variableShear Z α γ β χ δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [ShearDivision.shearHom, variableShear]
    · simp [ShearDivision.shearHom, variableShear, Function.update_apply, hδ]
  have H := hatHom q Z E p (variableShear Z α γ β χ) _ h (ShearDivision.shearHom_surjective hne hu _) hZ
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => ShearDivision.shearHom α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ
      simp [ShearDivision.shearHom]
    · simp [ShearDivision.shearHom, Function.update_apply, hδ]
  rw [hE]
  exact H

theorem hatUnshr : HatInverseShear := by
  intro σ _ _ q _ Z E' p α γ β χ hne hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have hb'u : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have hZ : ∀ ω, ShearDivision.shearHom α γ b' (-(b' * (χ : ZMod q))) (fun δ => (variableShear Z α γ β χ δ ω : ZMod q)) =
      fun δ => (Z δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [ShearDivision.shearHom, variableShear, Function.update_apply, hne.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [ShearDivision.shearHom, variableShear, Function.update_apply, hδ]
  refine ⟨fun δ ω => ShearDivision.shearHom α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    hatHom q (variableShear Z α γ β χ) E' p Z _ h (ShearDivision.shearHom_surjective hne hb'u _) hZ, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [ShearDivision.shearHom, Function.update_apply, hne.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [ShearDivision.shearHom, Function.update_apply, hδ]

theorem hatComp : HatComp := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact hatHom q Z E p (Z ∘ e) Φ h hs fun ω => rfl

end AbcNumberFields.E.Var
