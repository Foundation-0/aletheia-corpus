import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

namespace ExistsMeetRead

variable {p : ℕ} [Fact p.Prime] {W : ResData p} {Q : ℕ} {Δ : Type}

theorem smul_meetAt {Z : NameSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (hZ : Loc Z) (ha : Fix Z a)
    {V : NameSampleSpace → ℤ} (hV : Loc V) {g : Ren} (hg : variableMap₂ g Z = Z) :
    g • meetAt Z x a l V = meetAt Z x a l (variableMap₂ g V) := by
  have loc : Loc (sh (x ∘ Z) V) := (hZ.pair hV).funOf fun ω ω' h => by
    simp only [pair, sh, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [meetAt, meetAt, renaming_smul_proj, g_box, ha g hg, smul_comm, smul_varFiltration g loc]
  have move : variableMap₂ g (sh (x ∘ Z) V) = sh (x ∘ variableMap₂ g Z) (variableMap₂ g V) := rfl
  rw [move, hg]

end ExistsMeetRead

open ExistsMeetRead in
theorem existsMeetRead : ExistsMeetRead := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := exists_indep (ZMod (p ^ j)) hs.loc
  have fix₀ : Fix E₀ (meetAt Z x a l (iv E₀)) :=
    (fix_fixedProj_apply (iv E₀) _).mono fun ω ω' h => by simp only [iv, h]
  obtain ⟨eqv, -⟩ := readOn_eqv h₀ fix₀
  refine ⟨readOn E₀ (meetAt Z x a l (iv E₀)), eqv, fun E hE iE => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.pair i₀.2.1) (iE.1.pair iE.2.1)
    (FiniteVariables.sameLaw_pair i₀ iE (FiniteVariables.sameLaw_of_unif h₀ hE) fun _ => rfl)
  have gE : variableMap₂ g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have gZ : variableMap₂ g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← gE, readOn_spec fix₀, smul_meetAt l hs.loc hs.fix (i₀.1.funOf fun ω ω' h => by simp only [iv, h]) gZ]
  rfl

end AbcNumberFields.E.LiftsP
