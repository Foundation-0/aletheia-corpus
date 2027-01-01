import Foundations.SimultaneousChoose

/-! Enlarge the sample using only a smaller fragment of the
domain of the hull functions. Restrictions in the sample ensure
the new trace is exactly the requested one. -/
namespace UniversalDet.Foundations.Simultaneous
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

def Restrictable (a : Z) := ∀ f ∈ a, ∀ L ∈ a, f ∩ prod L L ∈ a

theorem fragment (s : Stage M K W) (ha : a ∈ CountableIn M W)
    (p : Prepared M K W a) (t : Restrictable a)
    (l : Local M D X L B C) (la : L ∈ a) (lk : L ∈ K) (hc : c ∈ C)
    (k : ∀ x ∈ a, x ∈ ambient M L → x ∈ c) :
    a ⊆ hull M K W a (c ∩ L) ∧ hull M K W a (c ∩ L) ∩ L = c ∩ L := by
  have r := l.ready _ hc
  have sub : L ⊆ K := fun _ e => s.small.trans _ lk e
  constructor
  · intro y hy
    obtain ⟨f,hf,j,w⟩ := p.2.1 _ hy
    exact mem_sep.mpr ⟨(countable_parts ha).2 hy,_,hf,j,_,
      mem_inter.mpr ⟨r.1,l.empty⟩,w _ s.small.empty⟩
  ext y
  constructor
  · intro h
    obtain ⟨u,b⟩ := mem_inter.mp h
    obtain ⟨_,f,hf,j,x,hx,z⟩ := mem_sep.mp u
    obtain ⟨xc,xl⟩ := mem_inter.mp hx
    have a' : f ∩ prod L L ∈ ambient M L := mem_inter.mpr
      ⟨mem_powerset.mpr (fun _ v => l.pairs (mem_inter.mp v).2),
        s.model.1.intersection (book_iff.mp j).1
          (s.model.1.product (s.old (s.sub lk)) (s.old (s.sub lk)))⟩
    have i : UniqueValues (f ∩ prod L L) := fun {_ _ _} h k =>
      isFunc_unique (book_iff.mp j).2 (mem_inter.mp h).1 (mem_inter.mp k).1
    exact mem_inter.mpr ⟨r.2.2 _ (k _ (t _ hf _ la) a') i _ xc _ b
      (mem_inter.mpr ⟨z,pair_mem_prod.mpr ⟨xl,b⟩⟩),b⟩
  intro h
  have b := (mem_inter.mp h).2
  have e := sub b
  exact mem_inter.mpr ⟨mem_sep.mpr ⟨s.sub e,_,p.1,s.identity,_,h,
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,e⟩,rfl⟩⟩,b⟩

theorem move_capture (m : ModelsZF M) (hp : p ∈ space M κ) (l : L.IsTransitive)
    (h : p ∈ L) (e : a ∩ L = b ∩ L) (z : Captures M b p) : Captures M a p := by
  obtain ⟨X,_,A,rfl,_⟩ := unpack m hp
  have i := fst_in l h
  have y := congrArg (fun x => x ∩ X) e
  simp only [trace_trace (show X ⊆ L from fun _ t => l _ i t)] at y
  obtain ⟨j,q⟩ := (captures_iff m hp).mp z
  exact (captures_iff m hp).mpr ⟨(mem_inter.mp (e.symm ▸ mem_inter.mpr
    ⟨j,h⟩ : pair X A ∈ a ∩ L)).1,by rwa [y]⟩

theorem advance (s : Stage M (rankIn M κ) W) (ha : a ∈ T)
    (c : Stable M (rankIn M κ) W T) (p : Prepared M (rankIn M κ) W a)
    (t : Restrictable a) (l : Local M D X L B C)
    (la : L ∈ a) (lk : L ∈ rankIn M κ) (i : a ∩ ambient M L ∈ B)
    (d : D ⊆ space M κ) :
    ∃ b ∈ T, EndExtends X a b ∧ ∃ q ∈ D, q ∈ L ∧ Captures M b q := by
  obtain ⟨u,hu,e,q,hq,r⟩ := l.next _ i
  have x := s.model.1
  have m := low lk
  have j := trace_count x (l.answers.domain hu) m
  have z : L ⊆ rankIn M κ := fun _ y => s.small.trans _ lk y
  obtain ⟨k,y⟩ := fragment s (c.domain ha) p t l la lk hu
    (fun _ h g => e.1 _ (mem_inter.mpr ⟨h,g⟩))
  have b := c.stays _ ha _ (count_mono j z) (l.ready _ hu).2.1 k
  obtain ⟨qd,ql⟩ := mem_inter.mp hq
  refine ⟨_,b,⟨fun _ h => k h,?_⟩,_,qd,ql,move_capture x (d qd) l.trans ql y r⟩
  intro A hA ax v hv va
  have al := l.trans _ l.contains ax
  have vl := l.trans _ al va
  have vu := (mem_inter.mp (y ▸ mem_inter.mpr ⟨hv,vl⟩ : v ∈ u ∩ L)).1
  have g := lower x m l.trans al
  exact (mem_inter.mp (e.2 _ (mem_inter.mpr ⟨hA,g⟩) al _ vu va)).1

end
end UniversalDet.Foundations.Simultaneous
