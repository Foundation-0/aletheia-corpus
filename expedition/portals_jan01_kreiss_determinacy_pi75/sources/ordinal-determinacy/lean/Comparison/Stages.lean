import Comparison.Capture
import Comparison.Hulls

/-! The small domain and its parameters are fixed first. Every
suitable small hull captures *all* the points by actual measures.
The larger hull only needs the ordinal code of the captured measure. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}


structure SmallStage (D I X d K : Z) : Prop where
  internal : X ∈ D
  trans : X.IsTransitive
  domain : I ⊆ X
  code : d ∈ X
  constants : K ∈ CountableIn D X
  realizes : ∀ B ∈ CountableIn D X, K ⊆ B → Hull B X → CaptureSpace D I X B ∧ Captures D I B

theorem small_stage (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (ne : I.Nonempty) (o : I.IsOrdinal) (hd : d ∈ D) :
    ∃ X K, SmallStage D I X d K := by
  have a := m.power _ hi
  have p := Prepare.both m dc (Cut.captures m dc ta hi ne o)
    (Prepare.both m dc (Prepare.named m hi) (Prepare.both m dc (Prepare.named m m.omega_mem)
      (Prepare.both m dc (Prepare.named m a) (Prepare.both m dc
        (Prepare.named m (countable_in m a)) (Prepare.bound m (m.power _ (m.product m.omega_mem a)))))))
  obtain ⟨X,hx,tr,s,K,hk,v⟩ := Prepare.realize m (m.un hi (m.sing hd)) p
  refine ⟨X,K,hx,tr,fun _ t => s (mem_union.mpr (.inl t)),
    s (mem_union.mpr (.inr (mem_singleton.mpr rfl))),hk,?_⟩
  intro B hb k h
  obtain ⟨cap,i,w,u,c,l⟩ := v _ hb k h.closed
  exact ⟨⟨m,m.trans _ hx,h,i,w,u,c,l⟩,cap⟩

theorem SmallStage.capture (r : SmallStage D I X d K) (hb : B ∈ CountableIn D X)
    (k : K ⊆ B) (h : Hull B X) (ha : a ∈ I) :
    ∃ T ∈ B, IsMeasure D I T ∧ Realizes I B T a := by
  obtain ⟨c,f⟩ := r.realizes B hb k h
  obtain ⟨T,t,s,p⟩ := f a ha
  exact ⟨_,t,c.measure t s p,p⟩

theorem SmallStage.convert (r : SmallStage D I X d K) (c : Context D I W M)
    (u : IsMeasure D I U) (e : Language.Realized D I X L K U M B b) :
    Realization D I M U X B b ∧ Captures D I B := by
  obtain ⟨g,p⟩ := r.realizes _ e.countable e.constants (e.elementary.hull r.trans)
  exact ⟨⟨g,e.countable,e.contains,e.seed,c.realizes u e.index e.hit,e.control⟩,p⟩

theorem SmallStage.minimum (r : SmallStage D I X d K) (c : IndexedContext D I W M G d)
    (hu : U ∈ M) (u : IsMeasure D I U) (e : Language.Realized D I X L K U M B b) :
    Least I U (trace D I M) b := by
  obtain ⟨q,p⟩ := r.convert c.toContext u e
  exact c.least_point hu u r.code q p

theorem indexed_stage (m : ModelsZF D) (dc : DC D) (hi : I ∈ D) (o : I.IsOrdinal)
    (hg : G ∈ D) (hd : d ∈ D) (idx : Index (measures D I) G d) :
    Prepare D (fun W M => Hull M W → IndexedContext D I W M G d) := by
  have box := m.power _ (m.product hi (measures_internal m hi))
  apply (Prepare.both m dc (Language.context m dc hi o) (Prepare.both m dc
    (Prepare.named m hd) (Prepare.both m dc (Prepare.named m hg) (Prepare.named m box)))).refine_of
  rintro W _ _ M hm _ ⟨g,x,y,z⟩ h
  exact ⟨g h,hm,idx,x,y,z⟩

def Arrives (D I X K U M : Z) :=
  U ∈ M ∧ ∃ B b, Language.Realized D I X ∅ K U M B b

theorem SmallStage.arrives (s : SmallStage D I X d K)
    (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) (u : IsMeasure D I U) :
    Prepare D (fun _ M => Arrives D I X K U M) :=
  Prepare.both m dc (Prepare.named m u.internal) (Language.realize m dc ta hi o u
    s.internal s.domain (empty_small m) s.constants)

theorem joint (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) (u : IsMeasure D I U) (v : IsMeasure D I V) :
    ∃ G d X K, SmallStage D I X d K ∧
      Prepare D (fun W M => (Hull M W → IndexedContext D I W M G d) ∧
        X ∈ M ∧ K ∈ M ∧ Arrives D I X K U M ∧ Arrives D I X K V M) := by
  obtain ⟨G,hg,d,hd,idx,_⟩ := measure_index m dc ta hi o
  obtain ⟨X,K,s⟩ := small_stage m dc ta hi u.domain o hd
  exact ⟨G,d,X,K,s,Prepare.both m dc (indexed_stage m dc hi o hg hd idx)
    (Prepare.both m dc (Prepare.named m s.internal)
      (Prepare.both m dc (Prepare.named m (countable_parts s.constants).1)
        (Prepare.both m dc (s.arrives m dc ta hi o u) (s.arrives m dc ta hi o v))))⟩

end
end UniversalDet.TA
