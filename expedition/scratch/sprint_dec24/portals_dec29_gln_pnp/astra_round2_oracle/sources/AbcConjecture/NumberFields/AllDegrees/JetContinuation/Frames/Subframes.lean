import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LawsStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

namespace SubOf

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_near {L : Type*} [RkLat L] {x y : Fil L} (h : ∀ ε > 0, Near x y ε) : x = y := by
  have le : ∀ {x y : Fil L}, (∀ ε > 0, Near x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact Fil.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem unif_comp_embedding {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q] {E : σ → NameSampleSpace → ZMod q}
    (hE : Unif fun ω α => E α ω) (i : τ ↪ σ) : Unif fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (JetTheory.balanced_hom f hf)

theorem isFrame_of_coeff {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ) (M : Matrix τ σ (Witt p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : IsFrame M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (JetTheory.Kb p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end SubOf

open SubOf in
theorem subOf : SubOf := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a hZ hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let fT : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (Witt p) := fun b => match b with
    | false => (1 : Matrix σ σ (Witt p))
    | true => S.map (Int.cast : ℤ → Witt p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have frS : IsFrame (S.map (Int.cast : ℤ → Witt p)) := isFrame_of_coeff i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have fr1 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], IsFrame (1 : Matrix ρ ρ (Witt p)) := fun {ρ} _ _ =>
    isFrame_of_coeff (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, near⟩ := tr Z w L b hZ hw fun b => by cases b; exacts [fr1, frS]
  have hEi : Unif fun ω k => E (i k) ω := unif_comp_embedding hE i
  have fam : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : Unif fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert hEi using 3 with ω k
    exact congrFun (congrFun fam k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (Witt p)) a' hE hU fr1
  rw [fam, rule.base _ a' hEi, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have mulS : S.map (Int.cast : ℤ → Witt p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine eq_of_near fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := near (ε / 2) (half_pos hε)
  have h0 : Near (homFiltration hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : Near (homFiltration hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → Witt p)) a' := sub.trans pulled
    rw [e, ← mulS]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end AbcNumberFields.DegreeFree.Continued.Frames
