import AbcConjecture.NumberFields.AllDegrees.WittPointCorrespondence

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcFoundations.WittJets.WittPolynomials AbcNumberFields.E.EffectiveCorrespondence
open FiniteLengthSystem

namespace SituationLaw
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem pair_near (movedLetter : MovedLetter) (letTS : LetterTExplicit) (letCS : LetterCExplicit) (S : BlockActionData dep) (hS : S.P.ε ≤ 1)
    {C₀ : ℝ} {t : Var dep → ℕ} (ht : S.Gen t C₀) {Z : S.Ω.Sub Unit}
    {b : Submodule (PrimeFieldClosure₂ S.p) (TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N)} (pair : IsPair S Z b) :
    (S.X.O S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      ValLat.d1 (S.circ t Z) (S.mt t b) ≤ max (letterTConst (nb dep) C₀) (letterCConst (nb dep) C₀) * S.P.ε * S.X.l0 S.P := by
  rcases pair with ⟨y, T, Y, θ, hT, hY, rfl, rfl⟩ | pair
  · exact ⟨⟨le_sup_right, sup_le inf_le_left S.O_le_M⟩,
      (movedLetter dep C₀ S hS t ht y T Y θ hT hY).trans (mul_eps_mul_length_le_of_le S (le_max_left _ _))⟩
  · exact pair_near_of_max_letterConst letTS letCS dep C₀ S hS t ht Z b pair

end SituationLaw

theorem situationLawOf : SituationLawOf := by
  intro genS movedLetter letTS letCS circS totalS ι _ _ dep S hS α Z b x y hx hy
  have hD : dictionaryConst (nb dep) = 6 * max (max (max (letterTConst (nb dep) (c0 (nb dep))) (letterCConst (nb dep) (c0 (nb dep))))
      (cCirc (nb dep) (c0 (nb dep)))) (cTot (nb dep) (c0 (nb dep))) := rfl
  show _ ≤ dictionaryConst (nb dep) * (wordSize₂ x + wordSize₂ y) * S.P.ε * S.X.l0 S.P
  rw [hD]
  set C := max (max (max (letterTConst (nb dep) (c0 (nb dep))) (letterCConst (nb dep) (c0 (nb dep))))
      (cCirc (nb dep) (c0 (nb dep)))) (cTot (nb dep) (c0 (nb dep)))
  obtain ⟨t, ht⟩ := genS dep S hS
  have letters : ∀ a, IsPair S (Z a) (b a) → (S.X.O S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      ValLat.d1 (S.circ t (Z a)) (S.mt t (b a)) ≤ C * S.P.ε * S.X.l0 S.P := fun a pa =>
    have near := SituationLaw.pair_near movedLetter letTS letCS S hS ht pa
    ⟨near.1, near.2.trans (mul_eps_mul_length_le_of_le S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have lengths : ∀ Z', S.X.O S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |lg (S.circ t Z') - (lg Z' - lg (S.X.O S.P))| ≤ C * S.P.ε * S.X.l0 S.P := fun Z' low high =>
    (circS dep _ S hS t ht Z' low high).trans (mul_eps_mul_length_le_of_le S (le_max_of_le_left (le_max_right _ _)))
  have mass := (totalS dep _ S hS t ht).trans (mul_eps_mul_length_le_of_le S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.l0 S.P)
  have words := rel_near (f := S.circ t) (b := fun a => S.mt t (b a)) (fun Z _ => S.circ_inf t Z) lengths
    (hx.mono fun a => letters a) (hy.mono fun a => letters a)
  have dims := abs_relativeDim_mul_length_sub_le₂ S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.l0 S.P := (abs_nonneg _).trans dims
  have size : (1 : ℝ) ≤ wordSize₂ x + wordSize₂ y := by exact_mod_cast (one_le_wordSize₂ x).trans (Nat.le_add_right ..)
  rw [S.rel_mt_eq_relativeFinrank_mul] at words
  calc _ ≤ _ := abs_sub_le _ (relativeFinrank (x.eval b) (y.eval b) * lg (S.cell t)) _
    _ ≤ 5 * (wordSize₂ x + wordSize₂ y) * (C * S.P.ε * S.X.l0 S.P) + (wordSize₂ x + wordSize₂ y) * (C * S.P.ε * S.X.l0 S.P) :=
      add_le_add words (dims.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end AbcNumberFields.DegreeFree
