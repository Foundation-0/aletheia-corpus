import AbcConjecture.NumberFields.Effective.Correspondence.Statement

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.EffectiveCorrespondence
open AbcFoundations AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

theorem letterTReduction_holds : LetterTReduction := by
  intro circS layerS cntS
  intro ι _ _ dep C₀ S hε t h z T θ hT
  have hτ := MirrorLengths.wt_chi hT
  have wide : (Fintype.card (WittPolynomials.Var dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.Var dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.Δ_ge]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WittPolynomials.Var dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ with hθ'
  have below := S.tensorGeneratorCell_mirrorT_le_circ_letterT h z T θ
  have below' := MirrorLengths.tensorGeneratorCell_mono S t (MirrorLengths.mirrorT_mono S z T (show θ' ≤ θ by linarith))
  have tri := ValLat.d1_triangle (S.circ t (S.letterT z T θ)) (S.mt t (S.mirrorT z T θ')) (S.mt t (S.mirrorT z T θ))
  rw [ValLat.d1_comm _ (S.mt t (S.mirrorT z T θ')), ValLat.d1_of_le below, ValLat.d1_of_le below'] at tri
  simp only [val_eq_length, MirrorLengths.length_mt_eq_finrank_mul_cell, MirrorLengths.finrank_mirrorT] at tri
  have len := (abs_le.1 (circS dep C₀ S hε t h _ (S.letterT_mem z T θ).1 (S.letterT_mem z T θ).2)).2
  have letter := S.length_letterT_sub_le z T θ
  have flat := (abs_le.1 (MirrorLengths.gl_near S (fun β => chi (above dep T) β)
    (θ + Fintype.card (WittPolynomials.Var dep) * S.P.Δ))).2
  have cut := (MirrorLengths.regionVolume_mono S _ (c := θ + Fintype.card (WittPolynomials.Var dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (layerS dep S _ θ' hτ)
  have low := MirrorLengths.regionVolume_le_count_mul_length h hτ θ'
  have high := cntS dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : letterTConst (nb dep) C₀ * S.P.ε * S.X.l0 S.P = cCirc (nb dep) C₀ * S.P.ε * S.X.l0 S.P +
      20 * (Fintype.card (WittPolynomials.Var dep) : ℝ) * S.P.ε * S.X.l0 S.P + layerCountConst (nb dep) * S.P.ε * S.X.l0 S.P +
      cCnt (nb dep) C₀ * S.P.ε * S.X.l0 S.P + 2 * (2 * |C₀| * S.P.ε * S.X.l0 S.P) := by
    simp only [letterTConst, nb]; ring
  show _ ≤ letterTConst (nb dep) C₀ * S.P.ε * S.X.l0 S.P
  rw [split]
  linarith

theorem letterCReduction_holds : LetterCReduction := by
  intro circS totalS cntS
  intro ι _ _ dep C₀ S hε t h ω γ hω half
  have hτ : MirrorLengths.IsAdmissibleWeight₂ fun β : WittPolynomials.Var dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, half.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WittPolynomials.Var dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.Var dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.Δ_ge]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WittPolynomials.Var dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨half.choose⟩)
  show _ ≤ letterCConst (nb dep) C₀ * S.P.ε * S.X.l0 S.P
  rw [ValLat.d1_comm, ValLat.d1_of_le (S.tensorGeneratorCell_mirrorC_le_circ_letterC h ω γ), val_eq_length, val_eq_length, MirrorLengths.length_mt_eq_finrank_mul_cell]
  have len := (abs_le.1 (circS dep C₀ S hε t h _ (S.letterC_mem ω γ).1 (S.letterC_mem ω γ).2)).2
  have letter := S.length_letterC_sub_le ω γ
  have flat := (abs_le.1 (MirrorLengths.gl_near S (fun β => ω β.1.1) (γ - 1))).1
  have whole := (abs_le.1 (totalS dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (MirrorLengths.card_le_finrank_mirrorC S ω γ) (RkLat.val_nonneg (S.cell t))
  have high := cntS dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [val_eq_length] at dim
  have split : letterCConst (nb dep) C₀ * S.P.ε * S.X.l0 S.P = cCirc (nb dep) C₀ * S.P.ε * S.X.l0 S.P +
      20 * (Fintype.card (WittPolynomials.Var dep) : ℝ) * S.P.ε * S.X.l0 S.P + cTot (nb dep) C₀ * S.P.ε * S.X.l0 S.P +
      cCnt (nb dep) C₀ * S.P.ε * S.X.l0 S.P := by
    simp only [letterCConst, nb]; ring
  rw [split]
  linarith

section Privates
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem finrank_eq_card_index (S : BlockActionData dep) :
    Module.finrank (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N) = Fintype.card (BoundedDegreeExponent S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
theorem card_index_pos (S : BlockActionData dep) : 0 < Fintype.card (BoundedDegreeExponent S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WittPolynomials.generatorDegree₂] using S.N_pos⟩⟩
theorem relativeDim_nonneg_and_le_card_index (S : BlockActionData dep) (b b' : Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N)) :
    0 ≤ relativeFinrank b b' ∧ relativeFinrank b b' ≤ Fintype.card (BoundedDegreeExponent S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (PrimeFieldClosure₂ S.p) b' : ℝ) ≤ Module.finrank (PrimeFieldClosure₂ S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (PrimeFieldClosure₂ S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (BoundedDegreeExponent S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (finrank_eq_card_index S))
  rw [relativeFinrank]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (PrimeFieldClosure₂ S.p) b')]
theorem abs_relativeDim_mul_length_sub_le₂ (S : BlockActionData dep) (t : WittPolynomials.Var dep → ℕ)
    (b b' : Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (BoundedDegreeExponent S.p dep S.P.N) * lg (S.cell t) - S.X.l0 S.P| ≤ e) :
    |relativeFinrank b b' * lg (S.cell t) -
      S.X.l0 S.P * (relativeFinrank b b' / Module.finrank (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (BoundedDegreeExponent S.p dep S.P.N) := Nat.cast_pos.2 (card_index_pos S)
  obtain ⟨low, high⟩ := relativeDim_nonneg_and_le_card_index S b b'
  have factor : relativeFinrank b b' * lg (S.cell t) - S.X.l0 S.P * (relativeFinrank b b' / Fintype.card (BoundedDegreeExponent S.p dep S.P.N)) =
      relativeFinrank b b' / Fintype.card (BoundedDegreeExponent S.p dep S.P.N) *
        (Fintype.card (BoundedDegreeExponent S.p dep S.P.N) * lg (S.cell t) - S.X.l0 S.P) := by
    field_simp
  rw [finrank_eq_card_index S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
theorem mul_eps_mul_length_le_of_le (S : BlockActionData dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.l0 S.P ≤ C' * S.P.ε * S.X.l0 S.P := by
  gcongr
  exacts [S.l0_pos.le, S.ok.ε_pos.le]

theorem pair_near_of_max_letterConst (letTS : LetterTExplicit) (letCS : LetterCExplicit) (dep : ι → ℕ) (C₀ : ℝ) (S : BlockActionData dep) (hS : S.P.ε ≤ 1)
    (t : WittPolynomials.Var dep → ℕ) (ht : S.Gen t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N)) (pair : S.Pair Z b) :
    (S.X.O S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      ValLat.d1 (S.circ t Z) (S.mt t b) ≤ max (letterTConst (nb dep) C₀) (letterCConst (nb dep) C₀) * S.P.ε * S.X.l0 S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.letterT_mem z T θ, (letTS dep C₀ S hS t ht z T θ hT).trans (mul_eps_mul_length_le_of_le S (le_max_left _ _))⟩
  · exact ⟨S.letterC_mem ω γ, (letCS dep C₀ S hS t ht ω γ h₁ h₂).trans (mul_eps_mul_length_le_of_le S (le_max_right _ _))⟩
end Privates

theorem situationReduction_holds : SituationReduction := by
  intro genS letTS letCS circS totalS
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : dictionaryConst (nb dep) = 6 * max (max (max (letterTConst (nb dep) (c0 (nb dep))) (letterCConst (nb dep) (c0 (nb dep))))
      (cCirc (nb dep) (c0 (nb dep)))) (cTot (nb dep) (c0 (nb dep))) := rfl
  show _ ≤ dictionaryConst (nb dep) * (wordSize₂ x + wordSize₂ y) * S.P.ε * S.X.l0 S.P
  rw [hD]
  set C := max (max (max (letterTConst (nb dep) (c0 (nb dep))) (letterCConst (nb dep) (c0 (nb dep))))
      (cCirc (nb dep) (c0 (nb dep)))) (cTot (nb dep) (c0 (nb dep))) with hC
  obtain ⟨t, ht⟩ := genS dep S hS
  have letters : ∀ a, S.Pair (Z a) (b a) → (S.X.O S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      ValLat.d1 (S.circ t (Z a)) (S.mt t (b a)) ≤ C * S.P.ε * S.X.l0 S.P := fun a pa =>
    have hp := pair_near_of_max_letterConst letTS letCS dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (mul_eps_mul_length_le_of_le S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have lengths : ∀ Z', S.X.O S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |lg (S.circ t Z') - (lg Z' - lg (S.X.O S.P))| ≤ C * S.P.ε * S.X.l0 S.P := fun Z' h₁ h₂ =>
    (circS dep _ S hS t ht Z' h₁ h₂).trans (mul_eps_mul_length_le_of_le S (le_max_of_le_left (le_max_right _ _)))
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

end AbcNumberFields.E.EffectiveCorrespondence
