import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Statement
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthModular

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.TwistB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace GoodComparator
variable {A : Host}

theorem bar_inf (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.bar ℓ (S ⊓ S') = A.B.bar ℓ S ⊓ A.B.bar ℓ S' := by
  have h1 : intCastMatrix₂ A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simpa only [h1, PP.Sub.comap_one] using A.B.bar_comap ℓ 1 S S'

theorem tauAtE_fromCols_one (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.tauAtE ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.oplus S') =
      (A.pl ℓ).T.rel (A.B.bar ℓ (S ⊔ S')) (A.B.bar ℓ S ⊔ A.B.bar ℓ S') := by
  have : intCastMatrix₂ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [intCastMatrix₂]
  rw [ArithOver.tauAtE, this, A.B.bar_oplus, PP.Sub.map_fromCols, PP.Sub.map_fromCols]
  simp only [PP.Sub.map_one]

theorem logFin_rel_bar_sup {S S' : A.M.Sub Unit} (h : A.Word S) (h' : A.Word S') :
    LogFin fun ℓ => (A.pl ℓ).T.rel (A.B.bar ℓ (S ⊔ S')) (A.B.bar ℓ S ⊔ A.B.bar ℓ S') := by
  simp only [← tauAtE_fromCols_one]
  exact A.dg.summable _ _ (PP.Word.oplus h h')

theorem index_subobjectWithBarsWire (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (subobjectWithBarsWire S).index ℓ = 0 :=
  (A.pl ℓ).T.rel_of_le le_rfl

theorem good_subobjectWithBarsWire {S : A.M.Sub Unit} (h : A.Word S) : (subobjectWithBarsWire S).Good :=
  ⟨h, fun _ => le_rfl, LogFin.zero.mono fun ℓ => (index_subobjectWithBarsWire S ℓ).le⟩

variable {a b : SubobjectWithReductionsWire A}

theorem index_sup_add_index_inf (ha : a.Good) (hb : b.Good) (ℓ : Nat.Primes) :
    (a ⊔ b).index ℓ + (a ⊓ b).index ℓ =
      a.index ℓ + b.index ℓ + (A.pl ℓ).T.rel (A.B.bar ℓ (a.1 ⊔ b.1)) (A.B.bar ℓ a.1 ⊔ A.B.bar ℓ b.1) := by
  have hle : A.B.bar ℓ a.1 ⊔ A.B.bar ℓ b.1 ≤ A.B.bar ℓ (a.1 ⊔ b.1) := (A.B.bar ℓ).mono.le_map_sup _ _
  simp only [SubobjectWithReductionsWire.index, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [bar_inf, (A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.pl ℓ).T.rel_modular (ha.le ℓ) (hb.le ℓ), add_comm]

theorem Good.sup (ha : a.Good) (hb : b.Good) : (a ⊔ b).Good where
  word := PP.Word.sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.B.bar ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (logFin_rel_bar_sup ha.word hb.word)).mono fun ℓ =>
    le_self_add.trans (index_sup_add_index_inf ha hb ℓ).le

theorem Good.inf (ha : a.Good) (hb : b.Good) : (a ⊓ b).Good where
  word := PP.Word.inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (bar_inf ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (logFin_rel_bar_sup ha.word hb.word)).mono fun ℓ =>
    le_add_self.trans (index_sup_add_index_inf ha hb ℓ).le

theorem tsum_index_sup_add_inf (ha : a.Good) (hb : b.Good) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).index ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).index ℓ).toReal =
      ∑' ℓ, w ℓ * (a.index ℓ).toReal + ∑' ℓ, w ℓ * (b.index ℓ).toReal + ∑' ℓ, w ℓ * A.B.supDef ℓ a.1 b.1 := by
  have hs := logFin_rel_bar_sup ha.word hb.word
  have hsup := Good.sup ha hb
  have hinf := Good.inf ha hb
  rw [← (hsup.fin.summable_mul hw).tsum_add (hinf.fin.summable_mul hw),
    ← (ha.fin.summable_mul hw).tsum_add (hb.fin.summable_mul hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summable_mul hw).add (hb.fin.summable_mul hw)).tsum_add (hs.summable_mul hw))
  rw [← mul_add, ← ENNReal.toReal_add (hsup.fin.ne_top ℓ) (hinf.fin.ne_top ℓ),
    index_sup_add_index_inf ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).ne_top ℓ) (hs.ne_top ℓ),
    ENNReal.toReal_add (ha.fin.ne_top ℓ) (hb.fin.ne_top ℓ), mul_add, mul_add]
  rfl

end GoodComparator

open GoodComparator in
theorem goodComparator : GoodComparator := fun _ =>
  ⟨fun _ h => good_subobjectWithBarsWire h, fun _ _ ha hb =>
    ⟨Good.sup ha hb, Good.inf ha hb, fun _ _ hw => tsum_index_sup_add_inf ha hb hw⟩⟩

end AbcNumberFields.DegreeFree.Laws.TwistB
