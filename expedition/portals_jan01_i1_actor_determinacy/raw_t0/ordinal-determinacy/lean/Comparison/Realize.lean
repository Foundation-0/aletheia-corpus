import Comparison.Request

/-! Realize the closure operations of a target domain and control
every ordinal of the resulting countable substructure. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tuples
namespace Control
variable {R S P n k j x y p q r l G : Z}


def Responds (Y B : Z) (P : Z → Z → Z → Prop) :=
  ∀ x ∈ B, x ∈ Y → ∀ y ∈ B, y ∈ Y → (∃ z ∈ Y, P x y z) → ∃ z ∈ B, z ∈ Y ∧ P x y z

theorem answer (c : Arena D I Y U) (ht : T ∈ D) :
    Prepare D (fun _ H => ∀ A b f, Witness D I Y U H A b f →
      Responds Y (hull Y H b f) (Holds D T)) := by
  apply (Prepare.both c.zf c.dc (names c.zf c.dc c.domain) (request_ready c ht)).refine_of
  rintro _ _ _ H _ _ ⟨nm,ready⟩ A b f w x hx a y hy d e
  obtain ⟨p,hp,u,j,readX⟩ := nm _ _ w.play x hx
  obtain ⟨q,hq,v,k,readY⟩ := nm _ _ w.play y hy
  obtain ⟨n,le,R,_,r,ar,_,_,_,_,⟨t,tP,bT,tf⟩,act⟩ :=
    w.visits _ (ready p hp u q hq v) (by unfold request filterPairs; exact sep_subset) (max j k)
  have h := act (request_exists c ht u v r)
  unfold request at h
  obtain ⟨s,_,bs,st,i,hi,z,hz,entry,_,reply⟩ := (pair_filterPairs.mp h).2 _ w.index t tP bT
  have sf : Tuples.Sub s f := fun _ e => tf _ (st _ e)
  have px := readX n (le_trans (le_max_left _ _) le) s (ar.fn bs) sf
  have py := readY n (le_trans (le_max_right _ _) le) s (ar.fn bs) sf
  exact ⟨_,mem_hull.mpr (.inr (.inr ⟨hz,i,hi,tf _ entry⟩)),hz,reply x a y d px py e⟩

def Simple (P : Z → Z → Z → Prop) :=
  ∀ {β : Type} (x y z : β), Expressible (fun _ v => P (v x) (v y) (v z))

theorem triple (m : ModelsZF D) (hy : Y ∈ D) {P : Z → Z → Z → Prop} (p : Simple P) :
    ∃ T ∈ D, ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, Holds D T x y z ↔ P x y z := by
  let Q := fun (_ : Z) (v : Fin 1 → Z) (a z : Z) =>
    ∃ x ∈ v 0, ∃ y ∈ v 0, a = pair x y ∧ P x y z
  have code : Definable Q := by intro β g a z; unfold Q; firstOrder; apply p
  have w : InModel D (fun _ : Fin 1 => Y) := fun _ => hy
  refine ⟨_,internal_pairs m (m.product (m.product hy hy) hy) (@code) w,?_⟩
  intro x hx y h z k
  constructor
  · rintro ⟨_,_,rfl,e⟩
    obtain ⟨_,_,_,_,_,b,t⟩ := pair_filterPairs.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp b
    exact t
  · intro e
    exact ⟨_,m.ordered (m.trans _ hy hx) (m.trans _ hy h),rfl,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hx,h⟩,k⟩,_,hx,_,h,rfl,e⟩⟩

theorem meet_request (c : Arena D I Y U) {P : Z → Z → Z → Prop} (p : Simple P) :
    Prepare D (fun _ H => ∀ A b f, Witness D I Y U H A b f →
      Responds Y (hull Y H b f) P) := by
  obtain ⟨T,ht,h⟩ := triple c.zf c.domain (@p)
  apply (answer c ht).refine_of
  rintro _ _ _ _ _ _ k A b f w x u a y v d ⟨z,l,t⟩
  obtain ⟨i,hi,hY,e⟩ := k A b f w x u a y v d ⟨_,l,(h x a y d z l).mpr t⟩
  exact ⟨_,hi,hY,(h x a y d i hY).mp e⟩

theorem closed (c : Arena D I Y U) (sub : I ⊆ Y) :
    Prepare D (fun _ H => ∀ A b f, Witness D I Y U H A b f → Closed Y (hull Y H b f)) := by
  have p : Simple (fun x y z => z = pair x y) := by intro β x y z; firstOrder
  have q : Simple Adjoins := by intro β x y z; unfold Adjoins; firstOrder
  have r : Simple (fun x y z => pair x z ∈ y) := by intro β x y z; firstOrder
  apply (Prepare.both c.zf c.dc (meet_request c (@p))
    (Prepare.both c.zf c.dc (meet_request c (@q)) (meet_request c (@r)))).refine_of
  rintro _ _ _ H hh _ ⟨a,d,g⟩ A b f v x hx y hy
  have small := (countable_parts (hull_small c sub v hh)).2
  have X := small hx
  have Y' := small hy
  refine ⟨?_,?_,?_⟩
  · intro z hz e
    obtain ⟨_,h,_,l⟩ := a _ _ _ v x hx X y hy Y' ⟨_,hz,e⟩
    exact (l.trans e.symm) ▸ h
  · intro z hz e
    obtain ⟨_,h,_,l⟩ := d _ _ _ v x hx X y hy Y' ⟨_,hz,e⟩
    exact ((adjoins_iff.mp l).trans (adjoins_iff.mp e).symm) ▸ h
  · intro e
    obtain ⟨_,h,_,l⟩ := g _ _ _ v x hx X y hy Y' e
    exact ⟨_,h,l⟩

structure Extension (D I Y U H B b : Z) : Prop where
  countable : B ∈ CountableIn D Y
  closed : Closed Y B
  contains : H ∩ Y ⊆ B
  seed : b ∈ B
  point : b ∈ I
  hits : Covers U H b
  controlled : Controlled I H B b

theorem extension_for (c : Arena D I Y U)
    {w : Weak.Program D (moves D I Y U)} (win : w.Wins .second (game D I Y U)) (o : I.IsOrdinal) (sub : I ⊆ Y) :
    Prepare D (fun _ H => ∃ B b, Extension D I Y U H B b) := by
  have p := Prepare.both c.zf c.dc (achieves_for c win) (Prepare.named c.zf (data (opening c)).1)
  apply (Prepare.both c.zf c.dc p (Prepare.both c.zf c.dc (closed c sub) (control c o))).refine_of
  rintro _ _ _ H hh _ ⟨⟨a,k⟩,u,v⟩
  obtain ⟨b,f,w,p⟩ := a _ k (opening c)
  exact ⟨_,b,hull_small c sub w hh,u _ _ _ w,fun _ k =>
    mem_hull.mpr (.inr (.inl (mem_inter.mp k))),mem_hull.mpr (.inl rfl),
    w.index,p,v _ _ _ w⟩

theorem extension (c : Arena D I Y U) (ta : Weak.Universal D) (o : I.IsOrdinal) (sub : I ⊆ Y) :
    Prepare D (fun _ H => ∃ B b, Extension D I Y U H B b) := by
  obtain ⟨w,win⟩ := nonempty_wins c ta
  exact extension_for c win o sub

end Control

end
end UniversalDet.TA
