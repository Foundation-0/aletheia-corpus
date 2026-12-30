module

public import AbcConjecture.Foundations.WittJets.LengthDimension.LatticeMaps
public import AbcConjecture.Foundations.WittJets.LengthDimension.LetterMirrors
public import AbcConjecture.Foundations.WittJets.LengthDimension.GeneratorCell
public import AbcConjecture.Foundations.WittJets.Definitions.RelativeDimension

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def BlockActionData.Pair (S : BlockActionData dep) (Z : S.Ω.Sub Unit) (b : Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N)) : Prop :=
  (∃ z T θ, (above dep T).Nonempty ∧ Z = S.letterT z T θ ∧ b = S.mirrorT z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : WittPolynomials.Var dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.letterC ω γ ∧ b = S.mirrorC ω γ
private theorem eval_comm {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : LatticeWord α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [LatticeWord.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [LatticeWord.eval, ih, ih', inf]

namespace BlockActionData
variable (S : BlockActionData dep) (t : WittPolynomials.Var dep → ℕ) (b b' : Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N))
private theorem tensorGeneratorCell_sup : S.mt t (b ⊔ b') = S.mt t b ⊔ S.mt t b' := by
  rw [mt, Submodule.map_sup, tens_sup, mt, mt]
private theorem tensorGeneratorCell_inf : S.mt t (b ⊓ b') = S.mt t b ⊓ S.mt t b' := by
  rw [mt, Submodule.map_inf _ S.h.bas.equivFun.injective, tens_inf, mt, mt]
private theorem length_mt_eq_finrank_mul : lg (S.mt t b) = Module.finrank (PrimeFieldClosure₂ S.p) b * lg (S.cell t) := by
  rw [mt, length_tens_eq_finrank_mul, LinearEquiv.finrank_map_eq]
private theorem finrank_eq_card_boundedDegreeExponent :
    Module.finrank (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N) = Fintype.card (BoundedDegreeExponent S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
private theorem card_pos : 0 < Fintype.card (BoundedDegreeExponent S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WittPolynomials.generatorDegree₂] using S.N_pos⟩⟩
private theorem relativeDim_nonneg_and_le_card : 0 ≤ relativeFinrank b b' ∧ relativeFinrank b b' ≤ Fintype.card (BoundedDegreeExponent S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (PrimeFieldClosure₂ S.p) b' : ℝ) ≤ Module.finrank (PrimeFieldClosure₂ S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (PrimeFieldClosure₂ S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (BoundedDegreeExponent S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.finrank_eq_card_boundedDegreeExponent)
  rw [relativeFinrank]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (PrimeFieldClosure₂ S.p) b')]
private theorem abs_relativeDim_mul_length_sub_le {e : ℝ} (total : |Fintype.card (BoundedDegreeExponent S.p dep S.P.N) * lg (S.cell t) - S.X.l0 S.P| ≤ e) :
    |relativeFinrank b b' * lg (S.cell t) -
      S.X.l0 S.P * (relativeFinrank b b' / Module.finrank (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (BoundedDegreeExponent S.p dep S.P.N) := Nat.cast_pos.2 S.card_pos
  obtain ⟨low, high⟩ := S.relativeDim_nonneg_and_le_card b b'
  have factor : relativeFinrank b b' * lg (S.cell t) - S.X.l0 S.P * (relativeFinrank b b' / Fintype.card (BoundedDegreeExponent S.p dep S.P.N)) =
      relativeFinrank b b' / Fintype.card (BoundedDegreeExponent S.p dep S.P.N) *
        (Fintype.card (BoundedDegreeExponent S.p dep S.P.N) * lg (S.cell t) - S.X.l0 S.P) := by
    field_simp
  rw [S.finrank_eq_card_boundedDegreeExponent, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end BlockActionData

theorem BlockActionData.rel_mt_eq_relativeFinrank_mul (S : BlockActionData dep) (t : WittPolynomials.Var dep → ℕ) {α : Type}
    (b : α → Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N)) (x y : LatticeWord α) :
    ValLat.rel (x.eval fun a => S.mt t (b a)) (y.eval fun a => S.mt t (b a)) =
      relativeFinrank (x.eval b) (y.eval b) * lg (S.cell t) := by
  rw [eval_comm (S.tensorGeneratorCell_sup t) (S.tensorGeneratorCell_inf t), eval_comm (S.tensorGeneratorCell_sup t) (S.tensorGeneratorCell_inf t), ValLat.rel_eq_sup, ← S.tensorGeneratorCell_sup,
    val_eq_length, val_eq_length, S.length_mt_eq_finrank_mul, S.length_mt_eq_finrank_mul, relativeFinrank, sub_mul]

private theorem HoldsUniformly.and {Q Q' : BlockActionData dep → ℝ → Prop} (h : HoldsUniformly dep Q) (h' : HoldsUniformly dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    HoldsUniformly dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', ε₀', -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ ε₀', le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))),
      mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩

private theorem BlockActionData.err_mono (S : BlockActionData dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.l0 S.P ≤ C' * S.P.ε * S.X.l0 S.P := by
  gcongr
  exacts [S.l0_pos.le, S.ok.ε_pos.le]

private theorem pair_near (dep : ι → ℕ) (C₀ : ℝ) : HoldsUniformly dep fun S C => ∀ t, S.Gen t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.O S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ ValLat.d1 (S.circ t Z) (S.mt t b) ≤ C * S.P.ε * S.X.l0 S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (letter_t dep C₀).and (letter_c dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.err_mono le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.err_mono le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.letterT_mem z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.letterC_mem ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩

theorem abs_relativeLength_sub_relativeDim_le (dep : ι → ℕ) : HoldsUniformly dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : LatticeWord α),
    (x.All fun a => S.Pair (Z a) (b a)) → (y.All fun a => S.Pair (Z a) (b a)) →
    |ValLat.rel (x.eval Z) (y.eval Z) - S.X.l0 S.P * (relativeFinrank (x.eval b) (y.eval b) /
      Module.finrank (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N))| ≤ C * (wordSize₂ x + wordSize₂ y) * S.P.ε * S.X.l0 S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := exists_gen dep
  obtain ⟨C, ε₁, hC, hε₁, h⟩ := (((pair_near dep C₀).and (abs_length_circ_sub_le dep C₀)
    (fun S _ _ le h t ht Z b pair => ⟨(h t ht Z b pair).1, (h t ht Z b pair).2.trans (S.err_mono le)⟩)
    fun S _ _ le h t ht Z h₁ h₂ => (h t ht Z h₁ h₂).trans (S.err_mono le)).and (total dep C₀)
    (fun S _ _ le h => ⟨fun t ht Z b pair => ⟨(h.1 t ht Z b pair).1, (h.1 t ht Z b pair).2.trans (S.err_mono le)⟩,
      fun t ht Z h₁ h₂ => (h.2 t ht Z h₁ h₂).trans (S.err_mono le)⟩)
    fun S _ _ le h t ht => (h t ht).trans (S.err_mono le))
  refine ⟨6 * C, min ε₀ ε₁, by positivity, lt_min hε₀ hε₁, fun S hS α Z b x y hx hy => ?_⟩
  obtain ⟨t, ht⟩ := gen S (hS.trans (min_le_left ..))
  obtain ⟨⟨letters, lengths⟩, mass⟩ := h S (hS.trans (min_le_right ..))
  have words := rel_near (f := S.circ t) (b := fun a => S.mt t (b a)) (fun Z _ => S.circ_inf t Z) (lengths t ht)
    (hx.mono fun a => letters t ht _ _) (hy.mono fun a => letters t ht _ _)
  have dims := S.abs_relativeDim_mul_length_sub_le t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.l0 S.P := (abs_nonneg _).trans dims
  have size : (1 : ℝ) ≤ wordSize₂ x + wordSize₂ y := by exact_mod_cast (one_le_wordSize₂ x).trans (Nat.le_add_right ..)
  rw [S.rel_mt_eq_relativeFinrank_mul] at words
  calc _ ≤ _ := abs_sub_le _ (relativeFinrank (x.eval b) (y.eval b) * lg (S.cell t)) _
    _ ≤ 5 * (wordSize₂ x + wordSize₂ y) * (C * S.P.ε * S.X.l0 S.P) + (wordSize₂ x + wordSize₂ y) * (C * S.P.ε * S.X.l0 S.P) :=
      add_le_add words (dims.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end AbcFoundations.WittJets.AutomorphicFormDictionary
