module

public import AbcConjecture.Foundations.Spectral.PreorderDuality
import AbcConjecture.Foundations.Spectral.ExtensionModOne.Finite

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F : PFun P} {O : ThresholdClass} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

theorem PFun.Mod.ext_random_fin (hF : F.Mod O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : PFun (P ⊕ Z), G.Mod O ∧ G.comap Sum.inl = F ∧
      ∀ x : Placed (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comap (Sum.elim id (σ ω))).val x := by
  inhabit P
  exact ExtendMod.Setup.ext_finite ⟨O, F, w, σ, hF, hw, hw1⟩
end

theorem PFun.ext_random_mod {P Z Ω : Type} [Fintype Ω] (F : PFun P) (O : ThresholdClass) (hF : F.Mod O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : PFun (P ⊕ Z), G.Mod O ∧ G.comap Sum.inl = F ∧
      ∀ x : Placed (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comap (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact (Extend.ext_empty_mod F σ hw1).imp fun _ h => ⟨h.1 O hF, h.2⟩
  have fin : Extend.FiniteExt w fun G => G.Mod O :=
    ⟨fun f h => PFun.Mod.comap h f, fun F σ h => PFun.Mod.ext_random_fin h hw hw1 σ⟩
  exact (fin.limit F σ hF).imp fun _ h => ⟨h.1 O fun _ hH => hH, h.2⟩

end AbcFoundations
