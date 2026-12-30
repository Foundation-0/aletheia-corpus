module

public import AbcConjecture.Foundations.Places.Torsion
import AbcConjecture.Foundations.Places.FiltrationHeights.Local
import AbcConjecture.Foundations.WittJets.LiouvillePoints.RelativeLengths.RelativeLength

@[expose] public section

open scoped ENNReal

noncomputable section

namespace AbcFoundations.WindowLength
open ValLat

variable {A : Arith} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev windowLengthAtPrime (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.bar ℓ U) ((A.pl ℓ).T.win φ (A.bar ℓ U'))).toReal

private theorem pure (U : A.M.Sub ι) : (A.pl ℓ).T.Pure (A.bar ℓ U) := (A.bar_pure ℓ U).1

private theorem relLength_win_ne_top (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) :
    (A.pl ℓ).T.rel (A.bar ℓ U) ((A.pl ℓ).T.win φ (A.bar ℓ U')) ≠ ∞ :=
  rel_window_ne_top₂ (pure ℓ U).2.1 hφ _

private theorem defect_ne_top (d : Degree A) (h : A.Word U) (h' : A.Word U') :
    (A.pl ℓ).T.rel (A.bar ℓ (U ⊔ U')) (A.bar ℓ U ⊔ A.bar ℓ U') ≠ ∞ := by
  classical
  rw [← Arith.tauAtE_add]
  exact Arith.tauAtE_ne_top ℓ (d.summable _ _ (Arith.word_osum_of_word h h'))

theorem summable_supDef (d : Degree A) (h : A.Word U) (h' : A.Word U') :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.supDef ℓ U U' := by
  classical
  simp only [Arith.supDef_eq]
  exact Arith.summable_tau (d.summable _ _ (Arith.word_osum_of_word h h'))

theorem windowLengthAtPrime_le (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) : windowLengthAtPrime ℓ φ U U' ≤ φ * rel U U' := by
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (FiniteLengthSystem.rel_ne_top U U'))
    ((A.bars ℓ).rel_bar_window_le U U' hφ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ, FiniteLengthSystem.toReal_rel] at le

theorem windowLengthAtPrime_triangle (hφ : 0 ≤ φ) (U U' U'' : A.M.Sub ι) :
    windowLengthAtPrime ℓ φ U U'' ≤ windowLengthAtPrime ℓ φ U U' + windowLengthAtPrime ℓ φ U' U'' :=
  ENNReal.toReal_le_add (relLength_win_triangle φ _ _ _) (relLength_win_ne_top ℓ hφ U U') (relLength_win_ne_top ℓ hφ U' U'')

private theorem toReal_le_add₃ {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem windowLengthAtPrime_sup (d : Degree A) (hφ : 0 ≤ φ) (h : A.Word U) (h' : A.Word U') (V : A.M.Sub ι) :
    windowLengthAtPrime ℓ φ (U ⊔ U') V ≤ windowLengthAtPrime ℓ φ U V + windowLengthAtPrime ℓ φ U' V + A.supDef ℓ U U' :=
  toReal_le_add₃ (rel_le_add_defect _ _ _ _) (relLength_win_ne_top ℓ hφ U V) (relLength_win_ne_top ℓ hφ U' V) (defect_ne_top ℓ d h h')

theorem windowLengthAtPrime_inf (d : Degree A) (hφ : 0 ≤ φ) (h : A.Word U) (h' : A.Word U') (V : A.M.Sub ι) :
    windowLengthAtPrime ℓ φ V (U ⊓ U') ≤ windowLengthAtPrime ℓ φ V U + windowLengthAtPrime ℓ φ V U' + A.supDef ℓ U U' := by
  refine toReal_le_add₃ ?_ (relLength_win_ne_top ℓ hφ V U) (relLength_win_ne_top ℓ hφ V U') (defect_ne_top ℓ d h h')
  rw [Arith.bar_inf]
  refine relLength_win_inf_le (pure ℓ U) (pure ℓ U') (pure ℓ _) ?_ hφ _
  simp only [← Arith.bar_inf, (A.bar_pure ℓ _).2, FiniteLengthSystem.length_modular₂]

theorem mul_rel_le (d : Degree A) (hφ : 0 ≤ φ) (h : A.Word U) (h' : A.Word U') :
    φ * rel U U' ≤ windowLengthAtPrime ℓ φ U U' + A.supDef ℓ U U' := by
  have le := ENNReal.toReal_le_add (mul_rk_le (pure ℓ U') (pure ℓ (U ⊔ U')) ((A.bar ℓ).mono le_sup_right) hφ _)
    (relLength_win_ne_top ℓ hφ U U') (defect_ne_top ℓ d h h')
  rwa [(A.bar_pure ℓ _).2, (A.bar_pure ℓ _).2, ← FiniteLengthSystem.val_eq_length, ← FiniteLengthSystem.val_eq_length, ← rel_eq_sup,
    ENNReal.toReal_ofReal (mul_nonneg hφ (rel_nonneg U U'))] at le

end AbcFoundations.WindowLength
