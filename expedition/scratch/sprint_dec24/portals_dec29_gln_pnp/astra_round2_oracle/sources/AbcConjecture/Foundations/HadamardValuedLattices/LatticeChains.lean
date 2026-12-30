module

public import AbcConjecture.Foundations.HadamardValuedLattices.ValuedLatticeLemmas
public import AbcConjecture.Foundations.HadamardValuedLattices.GeodesicLemmas
import AbcConjecture.Foundations.Preliminaries.Probability.Antitone

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

@[ext] structure Chain (L : Type*) [Lattice L] [ShiftLat L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ ShiftLat.shift s pt
  fin₁ : IntegrableOn (fun r => ValLat.rel pt (ShiftLat.shift r ShiftLat.base)) (Set.Ioi 0)
  fin₂ : IntegrableOn (fun r => ValLat.rel ShiftLat.base (ShiftLat.shift r pt)) (Set.Ioi 0)
namespace Chain
variable {L : Type*} [Lattice L] [ShiftLat L]
def ell (F G : Chain L) (r : ℝ) : ℝ := ValLat.rel F.pt (ShiftLat.shift r G.pt)
def cdist (F G : Chain L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (ell F G r + ell G F r))
theorem base_fin : IntegrableOn
    (fun r => ValLat.rel (ShiftLat.base : L) (ShiftLat.shift r ShiftLat.base)) (Set.Ioi 0) :=
  integrableOn_zero.congr_fun (fun r hr => (ValLat.rel_of_le (ShiftLat.base_chain r (le_of_lt hr))).symm)
    measurableSet_Ioi
def o : Chain L := ⟨ShiftLat.base, ShiftLat.base_chain, base_fin, base_fin⟩
def vol (F : Chain L) : ℝ := val F.pt
end Chain
namespace ShiftLat
variable {L : Type*} [Lattice L] [ShiftLat L]
theorem shift_zero (a : L) : shift 0 a = a := (shift 0).injective (by rw [← shift_add, add_zero])
theorem shift_neg_shift (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by rw [← shift_add, neg_add_cancel, shift_zero]
theorem shift_comm (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem rel_shift (s : ℝ) (a b : L) : ValLat.rel (shift s a) (shift s b) = ValLat.rel a b := by
  simp only [ValLat.rel, ← OrderIso.map_inf, val_shift]; ring
theorem rank_nonneg : 0 ≤ rank L := by
  have := ValLat.val_mono (base_chain (L := L) 1 zero_le_one)
  rw [val_shift] at this; linarith
end ShiftLat
namespace Chain
variable {L : Type*} [Lattice L] [ShiftLat L]
theorem shift_mono (F : Chain L) : Monotone fun s => ShiftLat.shift s F.pt := fun s t h => by
  have := (ShiftLat.shift s).monotone (F.chain (t - s) (sub_nonneg.2 h))
  rwa [← ShiftLat.shift_add, add_sub_cancel] at this
private theorem antitone_rel (a : L) (G : Chain L) : Antitone fun r => ValLat.rel a (ShiftLat.shift r G.pt) :=
  fun _ _ h => ValLat.rel_anti_right a (G.shift_mono h)
theorem shift_fin (s : ℝ) (F : Chain L) :
    IntegrableOn (fun r => ValLat.rel (ShiftLat.shift s F.pt) (ShiftLat.shift r ShiftLat.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => ValLat.rel ShiftLat.base (ShiftLat.shift r (ShiftLat.shift s F.pt))) (Set.Ioi 0) := by
  constructor
  · refine (integrableOn_comp_add_of_antitone (antitone_rel F.pt o) F.fin₁ (-s)).congr_fun (fun r _ => ?_)
      measurableSet_Ioi
    refine (ShiftLat.rel_shift s _ _).symm.trans ?_
    rw [← ShiftLat.shift_add, add_add_neg_cancel'_right]
    rfl
  · simpa only [← ShiftLat.shift_add] using integrableOn_comp_add_of_antitone (antitone_rel _ F) F.fin₂ s
def shift (s : ℝ) (F : Chain L) : Chain L where
  pt := ShiftLat.shift s F.pt
  chain t ht := by rw [ShiftLat.shift_comm]; exact (ShiftLat.shift s).monotone (F.chain t ht)
  fin₁ := (shift_fin s F).1
  fin₂ := (shift_fin s F).2
@[simp] theorem shift_pt (s : ℝ) (F : Chain L) : (F.shift s).pt = ShiftLat.shift s F.pt := rfl
@[simp] theorem o_pt : (o : Chain L).pt = ShiftLat.base := rfl
theorem vol_shift (s : ℝ) (F : Chain L) : (F.shift s).vol = F.vol + s * ShiftLat.rank L := ShiftLat.val_shift s F.pt
theorem fin_of_between {F G : Chain L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => ValLat.rel a (ShiftLat.shift r ShiftLat.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => ValLat.rel ShiftLat.base (ShiftLat.shift r a)) (Set.Ioi 0) := by
  have back : ∀ r, ValLat.rel ShiftLat.base (ShiftLat.shift r a) = ValLat.rel (ShiftLat.shift (-r) o.pt) a :=
    fun r => by rw [← ShiftLat.rel_shift (-r), ShiftLat.shift_neg_shift, o_pt]
  have anti : Antitone fun r => ValLat.rel ShiftLat.base (ShiftLat.shift r a) := fun r r' h => by
    simpa only [back] using ValLat.rel_mono_left (o.shift_mono (neg_le_neg h)) a
  exact ⟨G.fin₁.mono_nonneg (antitone_rel a o).measurable.aestronglyMeasurable
      (.of_forall fun _ => ValLat.rel_nonneg _ _) (.of_forall fun _ => ValLat.rel_mono_left h₂ _),
    F.fin₂.mono_nonneg anti.measurable.aestronglyMeasurable (.of_forall fun _ => ValLat.rel_nonneg _ _)
      (.of_forall fun r => ValLat.rel_anti_right _ ((ShiftLat.shift r).monotone h₁))⟩
variable {L' : Type*} [Lattice L'] [ShiftLat L']
def mapFun (f : L → L') (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (hv : ∀ a, val (f a) = val a)
    (hs : ∀ s a, f (ShiftLat.shift s a) = ShiftLat.shift s (f a)) (hb : f ShiftLat.base = ShiftLat.base)
    (F : Chain L) : Chain L' where
  pt := f F.pt
  chain s h := by rw [← hs, ← inf_eq_left, ← hi, inf_eq_left.2 (F.chain s h)]
  fin₁ := by simpa only [← hb, ← hs, ValLat.rel, ← hi, hv] using F.fin₁
  fin₂ := by simpa only [← hb, ← hs, ValLat.rel, ← hi, hv] using F.fin₂
end Chain

end AbcFoundations
