module

public import AbcConjecture.Foundations.Places.Heights
public import AbcConjecture.Foundations.Places.Torsion
public import AbcConjecture.Foundations.Preliminaries.Order.OddEvenMerge
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthModular

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

def LogFin (f : Nat.Primes → ℝ≥0∞) : Prop := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞

namespace LogFin
variable {f g : Nat.Primes → ℝ≥0∞}

theorem zero : LogFin fun _ => 0 := by simp [LogFin]
theorem mono (hg : LogFin g) (h : ∀ ℓ, f ℓ ≤ g ℓ) : LogFin f :=
  ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
theorem add (hf : LogFin f) (hg : LogFin g) : LogFin fun ℓ => f ℓ + g ℓ := by
  simp only [LogFin, mul_add, ENNReal.tsum_add]
  exact ENNReal.add_ne_top.2 ⟨hf, hg⟩
theorem ne_top (hf : LogFin f) (ℓ : Nat.Primes) : f ℓ ≠ ∞ := fun h => by
  have hl : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have := ENNReal.ne_top_of_tsum_ne_top hf ℓ
  rw [h, ENNReal.mul_top (by simpa using hl)] at this
  exact this rfl
theorem summable (hf : LogFin f) : Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using
    ENNReal.summable_toReal hf
theorem summable_mul (hf : LogFin f) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    Summable fun ℓ => w ℓ * (f ℓ).toReal :=
  (hf.summable.mul_left c).of_norm_bounded fun ℓ => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end LogFin

namespace Arith
variable {A : Arith}

private theorem tauAtE_fromCols_one (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.tauAtE ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (subDirectSum S S') =
      (A.pl ℓ).T.rel (A.bar ℓ (S ⊔ S')) (A.bar ℓ S ⊔ A.bar ℓ S') := by
  have : intCastMatrix₂ ℚ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [intCastMatrix₂]
  rw [tauAtE, this, A.bar_oplus, PP.Sub.map_fromCols, PP.Sub.map_fromCols]
  simp only [PP.Sub.map_one]

variable (A) in
abbrev MergeNetworkEntryWire := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.toPP.Sub Unit

instance : IsModularLattice A.MergeNetworkEntryWire where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

def mergeNetworkInputWire (S : A.M.Sub Unit) : A.MergeNetworkEntryWire := (S, fun ℓ => A.bar ℓ S)

namespace MergeNetworkEntryWire
def ind (a : A.MergeNetworkEntryWire) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.bar ℓ a.1) (a.2 ℓ)

structure Good (a : A.MergeNetworkEntryWire) : Prop where
  word : A.Word a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.bar ℓ a.1
  fin : LogFin a.ind

variable {a b : A.MergeNetworkEntryWire}

theorem ind_wire_eq_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (mergeNetworkInputWire S).ind ℓ = 0 := (A.pl ℓ).T.rel_of_le le_rfl

theorem good_mergeNetworkInputWire {S : A.M.Sub Unit} (h : A.Word S) : (mergeNetworkInputWire S).Good :=
  ⟨h, fun _ => le_rfl, LogFin.zero.mono fun ℓ => (ind_wire_eq_zero S ℓ).le⟩

theorem ind_sup_add_ind_inf (ha : a.Good) (hb : b.Good) (ℓ : Nat.Primes) :
    (a ⊔ b).ind ℓ + (a ⊓ b).ind ℓ =
      a.ind ℓ + b.ind ℓ + (A.pl ℓ).T.rel (A.bar ℓ (a.1 ⊔ b.1)) (A.bar ℓ a.1 ⊔ A.bar ℓ b.1) := by
  have hle : A.bar ℓ a.1 ⊔ A.bar ℓ b.1 ≤ A.bar ℓ (a.1 ⊔ b.1) := (A.bar ℓ).mono.le_map_sup _ _
  simp only [ind, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [bar_inf, (A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.pl ℓ).T.rel_modular (ha.le ℓ) (hb.le ℓ), add_comm]

variable (d : Degree A)
include d

theorem logFin_supDef (ha : a.Good) (hb : b.Good) :
    LogFin fun ℓ => (A.pl ℓ).T.rel (A.bar ℓ (a.1 ⊔ b.1)) (A.bar ℓ a.1 ⊔ A.bar ℓ b.1) := by
  simp only [← tauAtE_fromCols_one]
  exact d.summable _ _ (word_osum_of_word ha.word hb.word)

theorem Good.sup (ha : a.Good) (hb : b.Good) : (a ⊔ b).Good where
  word := word_sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.bar ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (logFin_supDef d ha hb)).mono fun ℓ =>
    le_self_add.trans (ind_sup_add_ind_inf ha hb ℓ).le

theorem Good.inf (ha : a.Good) (hb : b.Good) : (a ⊓ b).Good where
  word := word_inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (bar_inf ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (logFin_supDef d ha hb)).mono fun ℓ =>
    le_add_self.trans (ind_sup_add_ind_inf ha hb ℓ).le

theorem tsum_ind_sup_add_inf (ha : a.Good) (hb : b.Good) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).ind ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).ind ℓ).toReal =
      ∑' ℓ, w ℓ * (a.ind ℓ).toReal + ∑' ℓ, w ℓ * (b.ind ℓ).toReal + ∑' ℓ, w ℓ * A.supDef ℓ a.1 b.1 := by
  have hs := logFin_supDef d ha hb
  rw [← ((ha.sup d hb).fin.summable_mul hw).tsum_add ((ha.inf d hb).fin.summable_mul hw),
    ← (ha.fin.summable_mul hw).tsum_add (hb.fin.summable_mul hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summable_mul hw).add (hb.fin.summable_mul hw)).tsum_add (hs.summable_mul hw))
  rw [← mul_add, ← ENNReal.toReal_add ((ha.sup d hb).fin.ne_top ℓ) ((ha.inf d hb).fin.ne_top ℓ),
    ind_sup_add_ind_inf ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).ne_top ℓ) (hs.ne_top ℓ),
    ENNReal.toReal_add (ha.fin.ne_top ℓ) (hb.fin.ne_top ℓ), mul_add, mul_add]
  rfl
end MergeNetworkEntryWire

variable {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}

theorem mergeNetworkInputWire_bot : mergeNetworkInputWire (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => bar_bot ℓ)

theorem mergeNetworkInputWire_mono : Monotone (mergeNetworkInputWire : A.M.Sub Unit → A.MergeNetworkEntryWire) := fun _ _ h => ⟨h, fun ℓ => (A.bar ℓ).mono h⟩

theorem ranged_mergeNetworkInputWire (hY : Merge.IsBoundedRangeChain r Y) : Merge.IsBoundedRangeChain r fun j => mergeNetworkInputWire (Y j) :=
  ⟨mergeNetworkInputWire_mono.comp_antitone hY.anti, fun j => mergeNetworkInputWire_mono (hY.top j), fun j hj => by rw [hY.bot j hj, mergeNetworkInputWire_bot]⟩

def mergeNetworkOutputWire (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : A.MergeNetworkEntryWire :=
  Merge.conv r (fun j => mergeNetworkInputWire (Y j)) (fun j => mergeNetworkInputWire (Z j)) i

theorem mergeNetworkOutputWire_fst (i : ℤ) : (mergeNetworkOutputWire r Y Z i).1 = Merge.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : A.MergeNetworkEntryWire => a.1) (fun _ _ => rfl) rfl

theorem mergeNetworkOutputWire_snd (i : ℤ) (ℓ : Nat.Primes) :
    (mergeNetworkOutputWire r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.bar ℓ (Y j ⊓ Z (i - j)) := by
  simp only [bar_inf]
  exact Finset.apply_sup_eq_sup_comp (fun a : A.MergeNetworkEntryWire => a.2 ℓ) (fun _ _ => rfl) rfl

theorem good_mergeNetworkOutputWire (d : Degree A) (h : ∀ j, A.Word (Y j) ∧ A.Word (Z j)) (i : ℤ) : (mergeNetworkOutputWire r Y Z i).Good := by
  unfold mergeNetworkOutputWire Merge.conv
  exact Finset.sup_induction (mergeNetworkInputWire_bot ▸ MergeNetworkEntryWire.good_mergeNetworkInputWire word_bot) (fun _ ha _ hb => MergeNetworkEntryWire.Good.sup d ha hb)
    fun j _ => (MergeNetworkEntryWire.good_mergeNetworkInputWire (h j).1).inf d (MergeNetworkEntryWire.good_mergeNetworkInputWire (h (i - j)).2)

theorem sum_le_sum_outWire_merge (d : Degree A) (hY : Merge.IsBoundedRangeChain r Y) (hZ : Merge.IsBoundedRangeChain r Z) {q : ℕ}
    (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r)) (h : ∀ j, A.Word (Y j) ∧ A.Word (Z j))
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    {e : ℝ} (hχ : ∀ S S', A.Word S → A.Word S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.supDef ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * ((mergeNetworkOutputWire r Y Z i).ind ℓ).toReal - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (Merge.conv r Y Z i) := by
  have key := Merge.sum_le_sum_conv (ranged_mergeNetworkInputWire hY) (ranged_mergeNetworkInputWire hZ) hq (congrArg mergeNetworkInputWire h0) MergeNetworkEntryWire.Good
    (fun j => ⟨MergeNetworkEntryWire.good_mergeNetworkInputWire (h j).1, MergeNetworkEntryWire.good_mergeNetworkInputWire (h j).2⟩) (fun _ _ => MergeNetworkEntryWire.Good.sup d)
    (fun _ _ => MergeNetworkEntryWire.Good.inf d) (fun a => χ a.1 - ∑' ℓ, w ℓ * (a.ind ℓ).toReal)
    (by rw [← mergeNetworkInputWire_bot]; simp only [MergeNetworkEntryWire.ind_wire_eq_zero]; simpa [mergeNetworkInputWire] using h₀) e fun a b ha hb => by
      have := hχ _ _ ha.word hb.word
      have := MergeNetworkEntryWire.tsum_ind_sup_add_inf d ha hb hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [MergeNetworkEntryWire.ind_wire_eq_zero, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← mergeNetworkOutputWire_fst]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [mergeNetworkOutputWire, mergeNetworkInputWire] at this ⊢; linarith)

end Arith
end AbcFoundations
