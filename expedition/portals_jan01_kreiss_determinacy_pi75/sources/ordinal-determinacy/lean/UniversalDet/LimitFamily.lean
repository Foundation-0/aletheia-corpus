import UniversalDet.LimitSupported
import UniversalDet.StageRows

/-!
# The uniform presentation of the iteration

There are no set parameters in either of the two formulas. They refer
to the same transfinite recursion with parameter ∅. A stage is named by
the first two fields of its five-entry record, and two conditions are
compared by the order at a stage containing the indicated pair.
-/
namespace UniversalDet.Limit.Family
noncomputable section
open ZFSet Forcing Search.Code
variable {r : Recurrence.Rule} {D P R p q : Z} {S : Stages.Series}
    {i b : Ord} {α : Type}

def Stage (r : Recurrence.Rule) (M A B : Z) :=
  ∃ z ∈ M, (∀ x ∈ z, ¬ x = x) ∧ ∃ i ∈ M, Listing.OrdinalTest i ∧
    ∃ y ∈ M, Recurrence.Value r M z i y ∧
      ∃ k ∈ M, ∃ d ∈ M, ∃ u ∈ M, y = Stages.record A B k d u

def OrderAt (r : Recurrence.Rule) (M x y : Z) :=
  ∃ A ∈ M, ∃ B ∈ M, Stage r M A B ∧ pair x y ∈ B

theorem stage_code (c : Recurrence.Code r) (a b : α) :
    Expressible (fun W v => Stage r W (v a) (v b)) := by
  unfold Stage
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · unfold Listing.OrdinalTest
    firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · apply Recurrence.value_code c
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.bound
  apply Stages.record_code

theorem order_code (c : Recurrence.Code r) (x y : α) :
    Expressible (fun W v => OrderAt r W (v x) (v y)) := by
  unfold OrderAt
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply stage_code c
  · firstOrder

def presentation (c : Recurrence.Code r) : Presentation :=
  ⟨(order_code c (α := Two Empty) none (some none)).choose,
    (stage_code c (α := Two Empty) none (some none)).choose⟩

structure Process (r : Recurrence.Rule) (D : Z) (S : Stages.Series) : Prop where
  code : Recurrence.Code r
  model : ModelsZF D
  record : ∀ i : Ord, i.toZFSet ∈ D → Recurrence.process r D ∅ i.toZFSet = (S i).code

namespace Process
variable (w : Process r D S)
include w

theorem inside (hi : i.toZFSet ∈ D) : (S i).code ∈ D := by
  rw [← w.record _ hi]
  exact (Recurrence.process_spec w.code w.model w.model.empty (isOrdinal_toZFSet i) hi).1

theorem fields (hi : i.toZFSet ∈ D) :
    (S i).P ∈ D ∧ (S i).R ∈ D ∧ (S i).γ.toZFSet ∈ D ∧
      (S i).δ.toZFSet ∈ D ∧ (S i).U ∈ D := by
  have m := w.model.trans
  have h := w.inside hi
  have x := fst_in m h
  have y := snd_in m h
  exact ⟨fst_in m x,snd_in m x,fst_in m (fst_in m y),snd_in m (fst_in m y),snd_in m y⟩

theorem table (hi : i.toZFSet ∈ D) : Stages.Table D S i
    (graphOn i.toZFSet (Recurrence.process r D ∅)) := by
  refine ⟨(Recurrence.graph w.code w.model w.model.empty (isOrdinal_toZFSet i) hi).1,?_⟩
  intro b hb y
  have h := Ordinal.toZFSet_mem_toZFSet_iff.mpr hb
  rw [pair_graphOn,and_iff_right h,w.record b (w.model.trans _ hi h)]

theorem cut (h : Reflected D i) : Stages.Cut D S i := by
  refine ⟨h.toDirect,?_⟩
  intro b hb
  have e := h.process_below w.code w.model (z := ∅) (b := b)
    (h.model w.model).empty hb
  rw [w.record _ (w.model.trans _ h.mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb))] at e
  have m := (h.model w.model).trans
  exact ⟨(rankIn_iff.mp (fst_in m (fst_in m e))).2,
    (Ordinal.rank_toZFSet _).symm.trans_lt
      (rankIn_iff.mp (fst_in m (fst_in m (snd_in m e)))).2⟩

theorem stage (hi : i.toZFSet ∈ D) : Stage r D (S i).P (S i).R := by
  obtain ⟨_,_,k,d,u⟩ := w.fields hi
  have z := w.model.empty
  exact ⟨_,z,fun _ hx => (notMem_empty _ hx).elim,_,hi,
    Listing.ordinal_iff.mpr (isOrdinal_toZFSet i),_,w.inside hi,
    (Recurrence.value_iff w.code w.model z (isOrdinal_toZFSet _) hi (w.inside hi)).mpr
      (w.record i hi).symm,_,k,_,d,_,u,rfl⟩

theorem read (h : Stage r D P R) :
    ∃ i : Ord, i.toZFSet ∈ D ∧ P = (S i).P ∧ R = (S i).R := by
  obtain ⟨z,_,k,I,hi,o,y,hy,hv,a,_,d,_,u,_,eq⟩ := h
  have ez : z = ∅ := ZFSet.ext fun x => iff_of_false (fun hx => k x hx rfl) (notMem_empty x)
  subst z
  have eo := Listing.ordinal_iff.mp o
  have ex := (Recurrence.value_iff w.code w.model w.model.empty eo hi hy).mp hv
  have hm : I.rank.toZFSet ∈ D := eo.toZFSet_rank_eq.symm ▸ hi
  have h' : Recurrence.process r D ∅ I = (S I.rank).code := by
    simpa only [eo.toZFSet_rank_eq] using w.record _ hm
  obtain ⟨e,f,_⟩ := Stages.record_inj (eq.symm.trans (ex.trans h'))
  exact ⟨_,hm,e,f⟩

theorem stage_iff (hp : P ∈ D) (hr : R ∈ D) :
    (presentation w.code).stage D P R ↔
      ∃ i : Ord, i.toZFSet ∈ D ∧ P = (S i).P ∧ R = (S i).R := by
  have hv : InModel D (bindVar P (bindVar R (Empty.elim : Empty → Z))) :=
    in_bind hp (in_bind hr (fun j => j.elim))
  exact ((stage_code w.code none (some none)).choose_spec D w.model.trans
    (fun _ => False) _ hv).trans ⟨w.read,by rintro ⟨i,hi,rfl,rfl⟩; exact w.stage hi⟩

theorem le_iff (hp : p ∈ D) (hq : q ∈ D) :
    (presentation w.code).le D p q ↔ ∃ i : Ord, i.toZFSet ∈ D ∧ relates (S i).R p q := by
  have hv : InModel D (bindVar p (bindVar q (Empty.elim : Empty → Z))) :=
    in_bind hp (in_bind hq (fun j => j.elim))
  apply ((order_code w.code none (some none)).choose_spec D w.model.trans
    (fun _ => False) _ hv).trans
  constructor
  · rintro ⟨A,_,B,_,h,k⟩
    obtain ⟨i,hi,_,rfl⟩ := w.read h
    exact ⟨i,hi,k⟩
  · rintro ⟨i,hi,k⟩
    exact ⟨_,(w.fields hi).1,_,(w.fields hi).2.1,w.stage hi,k⟩

end Process
end
end UniversalDet.Limit.Family
