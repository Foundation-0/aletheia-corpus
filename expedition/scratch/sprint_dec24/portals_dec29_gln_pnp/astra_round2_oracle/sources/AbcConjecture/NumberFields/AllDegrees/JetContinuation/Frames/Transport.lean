import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TransportStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)
open AbcFoundations.JetTheory (Unif balanced_hom)

namespace TransportOfMoves

def placeMatrix {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem sum_placeMatrix {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A) (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((placeMatrix i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [placeMatrix]

theorem mul_placeMatrix_apply {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (placeMatrix i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [placeMatrix]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [placeMatrix, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_mul_placeMatrix {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (Witt p)} (hM : IsFrame M) : IsFrame (M * (placeMatrix i).map (Int.cast : ℤ → Witt p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (JetTheory.Kb p) (JetTheory.Kb p) fun β => Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (JetTheory.Kb p) (JetTheory.Kb p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (placeMatrix i).map (Int.cast : ℤ → Witt p)) γ l).coeff 0) = fun γ β => (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, mul_placeMatrix_apply]
  rw [h]
  exact hM

theorem isFrame_mul {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (Witt p)} {w : Matrix σ A (Witt p)}
    (hL : IsFrame L) (hw : IsFrame w) : IsFrame (L * w) := by
  let f : Witt p →+* JetTheory.Kb p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l => ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f, ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end TransportOfMoves

open TransportOfMoves in
theorem transportOfMoves : TransportOfMoves := by
  intro fc p _ _ W n ζ ξ κ _ _ _ rule moves A σ I τ _ _ _ _ _ _ Z w L a hZ hw hL
  classical
  obtain ⟨i, g, hdet, hg⟩ := fc p A σ w hw
  obtain ⟨V, hZV, -, -⟩ := rule.fresh (B := Unit) Z Z hZ hZ
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (Witt p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (Witt p) := (placeMatrix i).map (Int.cast : ℤ → Witt p)
  let Q : Matrix A (A ⊕ Unit) (Witt p) := (placeMatrix (Function.Embedding.refl A)).map (Int.cast : ℤ → Witt p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, hdet]
  have hPg : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, mul_placeMatrix_apply]
      simp [g', e, P, Matrix.mul_apply, placeMatrix, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, placeMatrix, (hg α).1]
  obtain ⟨-, hmv⟩ := moves g' hdet'
  obtain ⟨E, hE, hnear⟩ := hmv (Sum.elim Z V) (fun j => L j * P) a hZV fun j => isFrame_mul_placeMatrix i (hL j)
  have hsub : Unif fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (balanced_hom (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := hnear ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have hE' : (fun α ω => ∑ β, ((placeMatrix i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α => E (Sum.inl (i α)) := by
    funext α ω
    exact sum_placeMatrix i (fun β => E β ω) α
  have hE'' : (fun ω α => ∑ β, ((placeMatrix i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α => E (Sum.inl (i α)) ω := by
    funext ω α
    exact sum_placeMatrix i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((placeMatrix (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact sum_placeMatrix (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have hZ'' : (fun ω l => ∑ β, ((placeMatrix (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact sum_placeMatrix (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (placeMatrix i) (L j) (a j) hE (by rw [hE'']; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (placeMatrix (Function.Embedding.refl A)) (L j * w) (a j) hZV
    (by rw [hZ'']; exact hZ) (isFrame_mul (hL j) hw)
  rw [hE'] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← hPg, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end AbcNumberFields.DegreeFree.Continued.Frames
