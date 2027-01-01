import Foundations.SmallerFilter

/-! Computing an earlier hierarchy inside a larger section. Restricting
the external predicate to the larger section preserves every stage. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet
variable {X F V B : Z} {α : Ord} {ι : Type}

theorem truth_restrict (s : X ⊆ V) (φ : Form ι)
    (v : ι → Z) (hv : InModel X v) :
    φ.sat X (· ∈ F) v ↔ φ.sat X (· ∈ F ∩ V) v := by
  induction φ with
  | eq | mem => rfl
  | pred i => exact ⟨fun k => mem_inter.mpr ⟨k,s (hv i)⟩,fun k => (mem_inter.mp k).1⟩
  | neg p ih => exact not_congr (ih v hv)
  | conj p q i j => exact and_congr (i v hv) (j v hv)
  | ex p ih =>
    apply exists_congr
    intro a
    apply and_congr_right
    intro h
    exact ih _ (by rintro (_|i); exact h; exact hv i)

theorem def_restrict (s : X ⊆ V) :
    Definable X F B ↔ Definable X (F ∩ V) B := by
  unfold Definable
  refine and_congr_right fun _ => exists_congr fun _ => exists_congr fun φ =>
    exists_congr fun v => and_congr_right fun hv => forall_congr' fun x =>
      forall_congr' fun hx => iff_congr Iff.rfl ?_
  exact truth_restrict s φ _ (by rintro (_|i); exact hx; exact hv i)

theorem stage_restrict (d : ModelsZF V) (hx : X ∈ V) (hf : F ∩ V ∈ V)
    (h : α.toZFSet ∈ V) : stage X F α = stage X (F ∩ V) α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    ext x
    rw [mem_stage,mem_stage]
    refine or_congr_right (exists_congr fun β => and_congr_right fun lt => ?_)
    have k := d.trans _ h (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
    rw [ih β lt k]
    have u := (stage_value d hx hf k).1
    exact def_restrict (fun _ t => d.trans _ u t)

end
end UniversalDet.Foundations.Construct

namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Construct
variable {M : Z} {η γ δ : Ord} {s : OrdinaryTower M δ}

theorem nesting (m : ModelsZFC M) (high : Companion.Abundant M)
    (he : γ.toZFSet ∈ M) (hd : η.toZFSet ∈ M)
    (le : η ≤ γ) (old : ClosedLetters M γ.toZFSet) :
    component M η.toZFSet ⊆ component M γ.toZFSet := by
  have d := component_zf m.1 he
  have hi := component_ordinal m.1 he hd
  have l := Limit.Packing.sub le
  have hb := base_in d (small_sets m.1 he hi l)
  have hf := small_filter m high he hi l old
  intro x h
  obtain ⟨α,k,t⟩ := (mem_section m.1 (base_in m.1 (sets_in m.1 hd))
    (filter_in m.1 hd)).mp h
  have u := component_ordinal m.1 he k
  rw [stage_restrict d hb hf u] at t
  exact d.trans _ (stage_value d hb hf u).1 t

theorem nesting_of_comparison (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (high : Companion.Abundant M) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) (h : CanonicalAt s N)
    (card : CardinalIn M γ) (big : Ordinal.omega0 ≤ γ) (hd : η.toZFSet ∈ M)
    (le : η ≤ γ) : component M η.toZFSet ⊆ component M γ.toZFSet :=
  nesting m high card.1 hd le (fun _ => sequence_of_comparison m cnt unb sc h card big)

end
end UniversalDet.Foundations.Berkeley
