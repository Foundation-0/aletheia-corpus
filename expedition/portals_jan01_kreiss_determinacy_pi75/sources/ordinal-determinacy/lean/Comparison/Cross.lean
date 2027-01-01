import Comparison.TwoTests

/-! Decode in both directions. Capture b in the hull grown at a
and a in the hull grown at b. For each old relation both sides
then test the same ordered pair. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Square
variable {P Q E : Z}


theorem read_other (c : IndexedContext D I Y M K d)
    (hu : U ∈ M) (u : IsMeasure D I U) (dx : d ∈ X)
    (r : Realization D I M U X A a) (cap : Captures D I A) (hb : b ∈ I) :
    ∃ F ∈ M, Family D I F ∧ ∃ T, pair a T ∈ F ∧ Realizes I A T b := by
  obtain ⟨T,t,s,q⟩ := cap b hb
  have m := r.space.measure t s q
  have i := c.idx
  obtain ⟨k,hk,p⟩ := (isFunc_iff.mp i.fn).2.2 _ (measures_iff.mpr m)
  have dd := r.contains (mem_inter.mpr ⟨c.code,dx⟩)
  have l := r.space.hull.entry dd t (isFunc_iff.mp i.fn).2.1 p
  obtain ⟨f,hf,_,_,fn,e⟩ := r.control k l (i.ord.mem hk)
  have h := c.large.decode_mem c.zf c.sub c.domain c.family c.bound c.code hf hu c.box
  have g := i.decode_fn (I := I) (isFunc_iff.mp fn).2.1 (measures_iff.mpr u)
  have v := decode_value (U := U) r.realizes.1 (measures_iff.mpr m)
    (show Reads K d f a T from ⟨k,hk,e,p⟩)
  exact ⟨_,h,⟨c.old h,g⟩,_,v,q⟩

theorem local_pair (c : IndexedContext D I Y M K d) (dx : d ∈ X)
    (room : powers D (prod I I) ∈ X) (box : powers D (prod I I) ∈ M)
    (hu : U ∈ M) (hv : V ∈ M) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (r : Realization D I M U X A a) (cap : Captures D I A)
    (s : Realization D I M V X B b) (cap' : Captures D I B) :
    ∃ F G, Family D I F ∧ Family D I G ∧
      ∀ R ∈ powers D (prod I I), major D I F R ∈ U ↔ minor D I G R ∈ V := by
  obtain ⟨F,hf,fn,T,t,q⟩ := read_other c hu u dx r cap s.realizes.1
  obtain ⟨G,hg,gn,P,p,w⟩ := read_other c hv v dx s cap' r.realizes.1
  refine ⟨F,G,fn,gn,every_relation c.toContext u v hu hv hf hg box ?_⟩
  intro R h k
  have e := mem_inter.mpr ⟨h,r.space.hull.trans _ room k⟩
  have l := row_in r.space r.seed r.realizes.1 (r.contains e)
  have z := column_in s.space s.seed (s.contains e)
  have first : major D I F R ∈ U ↔ pair a b ∈ R :=
    (r.realizes.2 _ (major_in c.toContext hf fn h) sep_subset).symm.trans
      ((row_iff fn t).trans ((q.2 _ l sep_subset).symm.trans
        (mem_sep.trans (and_iff_right s.realizes.1))))
  have second : minor D I G R ∈ V ↔ pair a b ∈ R :=
    (s.realizes.2 _ (minor_in c.toContext hg gn h) sep_subset).symm.trans
      ((column_iff gn p).trans ((w.2 _ z sep_subset).symm.trans
        (mem_sep.trans (and_iff_right r.realizes.1))))
  exact first.trans second.symm

theorem direct (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) : Comparisons D I := by
  intro U V u v
  obtain ⟨G,hg,d,hd,idx,_⟩ := measure_index m dc ta hi o
  have hbox : powers D (prod I I) ∈ D := m.power _ (m.product hi hi)
  obtain ⟨X,K,s⟩ := small_stage m dc ta hi u.domain o (m.ordered hd hbox)
  have dx := fst_in s.trans s.code
  have room := snd_in s.trans s.code
  have p := Prepare.both m dc (indexed_stage m dc hi o hg hd idx)
    (Prepare.both m dc (Prepare.named m hbox)
      (Prepare.both m dc (s.arrives m dc ta hi o u) (s.arrives m dc ta hi o v)))
  obtain ⟨_,_,_,_,_,_,⟨M,hm,k,h⟩,z⟩ := Language.elementary_stage m dc s.internal p
  obtain ⟨g,box,⟨hu,A,a,r⟩,hv,B,b,t⟩ := z _ hm k h
  have c := g h
  obtain ⟨ru,x⟩ := s.convert c.toContext u r
  obtain ⟨rv,y⟩ := s.convert c.toContext v t
  exact local_pair c dx room box hu hv u v ru x rv y

end Square

theorem direct_UA (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) : UA D :=
  fun _ hi o => Square.from_comparisons m dc hi (Square.direct m dc ta hi o)

theorem from_TA (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    Consequences D ∧ UA D :=
  ⟨abstract_result m dc ta,direct_UA m dc ta⟩

end
end UniversalDet.TA
