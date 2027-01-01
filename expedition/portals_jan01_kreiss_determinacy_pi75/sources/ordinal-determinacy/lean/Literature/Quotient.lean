import Literature.Values
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}


open Search.Code.Foundation


/-- The ordinal collapse of the actual internal functions modulo N. -/
structure OrdinalPower (D K N J B : Z) : Prop where
  zf : ModelsZF D
  base : IsMeasure D K N
  ord : K.IsOrdinal
  height : J ∈ D
  ordinal : J.IsOrdinal
  graph : B ∈ D
  fn : IsFunc (names D K) J B
  onto : ∀ a ∈ J, ∃ F ∈ names D K, pair F a ∈ B
  lt : ∀ {F G a b}, pair F a ∈ B → pair G b ∈ B → (a ∈ b ↔ Lower N F G)
  same : ∀ {F G a b}, pair F a ∈ B → pair G b ∈ B → (a = b ↔ AE N fun i => ev F i = ev G i)

def Signed (D K N f a : Z) :=
  f ∈ names D K ∧ a ∈ D ∧ Label D (names D K) (edges D K N) f a

theorem Signed.under (m : ModelsZF D) (p : Signed D K N F a) (q : Signed D K N G b)
    (l : Lower N F G) : a ∈ b := by
  obtain ⟨u,y,t⟩ := q.2.2.next q.1 q.2.1 p.1 ((edge q.1 p.1).mpr l)
  rw [Label.unique m p.1 p.2.1 (m.trans _ q.2.1 y) p.2.2 t]
  exact y

theorem Signed.pre (p : Signed D K N F a) (e : b ∈ a) (m : ModelsZF D) :
    ∃ G, Signed D K N G b ∧ Lower N G F := by
  obtain ⟨G,g,l,q⟩ := p.2.2.prev p.1 p.2.1 e
  exact ⟨_,⟨g,m.trans _ p.2.1 e,q⟩,(edge p.1 g).mp l⟩

theorem Signed.sub (m : ModelsZF D) (n : IsMeasure D K N)
    (p : Signed D K N F a) (q : Signed D K N G b)
    (l : AE N fun i => ev F i = ev G i) : a ⊆ b := by
  intro x t
  obtain ⟨H,r,e⟩ := p.pre t m
  exact r.under m q ((l.and n e).mono n fun _ _ s => s.1 ▸ s.2)

theorem Signed.eq_iff (m : ModelsZF D) (o : K.IsOrdinal) (n : IsMeasure D K N)
    (p : Signed D K N F a) (q : Signed D K N G b) :
    a = b ↔ AE N fun i => ev F i = ev G i := by
  refine ⟨?_,fun l => ZFSet.ext fun _ => ⟨fun k => p.sub m n q l k,
    fun k => q.sub m n p (l.mono n fun _ _ f => f.symm) k⟩⟩
  rintro rfl
  rcases trichotomy m o n p.1 q.1 with e|e|e
  · exact (mem_irrefl _ (p.under m q e)).elim
  · exact (mem_irrefl _ (q.under m p e)).elim
  exact e

theorem Signed.lt_iff (m : ModelsZF D) (o : K.IsOrdinal) (n : IsMeasure D K N)
    (p : Signed D K N F a) (q : Signed D K N G b) : a ∈ b ↔ Lower N F G := by
  refine ⟨fun h => ?_,p.under m q⟩
  rcases trichotomy m o n p.1 q.1 with e|e|e
  · exact e
  · exact (mem_asymm h (q.under m p e)).elim
  exact (mem_irrefl _ ((p.eq_iff m o n q).mpr e ▸ h)).elim

theorem collapse (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D I) (k : K ∈ I) (n : IsMeasure D K N) :
    ∃ J B, OrdinalPower D K N J B := by
  have m := lr.1.1
  have o := t.2.1.mem k
  have a := names_old m (dom n)
  have r := edges_old m n
  have g := names_good w lr ad t k n
  obtain ⟨J,hj,e⟩ := allLabels m a r
  have val (x : Z) : x ∈ J ↔ ∃ f, Signed D K N f x := by
    rw [e]
    exact ⟨fun ⟨b,f,h,q⟩ => ⟨f,(good_iff.mp h).1,b,q⟩,fun ⟨f,u,b,q⟩ => ⟨b,f,g u,q⟩⟩
  have oj : J.IsOrdinal := by
    apply Listing.ordinal_iff.mp
    intro x hx y hy
    obtain ⟨f,p⟩ := (val x).mp hx
    obtain ⟨u,q,l⟩ := p.pre hy m
    refine ⟨(val y).mpr ⟨_,q⟩,?_⟩
    intro z hz
    obtain ⟨v,s,b⟩ := q.pre hz m
    exact s.under m p ((AE.and b n l).mono n fun i d t =>
      (o.mem (value (name_iff.mp p.1).2 d)).mem_trans t.1 t.2)
  let B := (prod (names D K) J).sep fun z => Label D (names D K) (edges D K N) (left z) (right z)
  have h : B ∈ D := by
    have l : Fn D left := by unfold left; model
    have d : Fn D right := by unfold right; model
    apply Rel.sep m (m.product a hj)
    unfold Label Labels
    model
  have rel (f x : Z) : pair f x ∈ B ↔ Signed D K N f x := by
    simp only [B,mem_sep,pair_mem_prod,left_pair,right_pair]
    exact ⟨fun ⟨⟨u,v⟩,q⟩ => ⟨u,m.trans _ hj v,q⟩,fun y => ⟨⟨y.1,(val x).mpr ⟨_,y⟩⟩,y.2.2⟩⟩
  refine ⟨J,B,m,n,o,hj,oj,h,⟨sep_subset,?_⟩,?_,?_,?_⟩
  · intro f u
    obtain ⟨x,b,p⟩ := (good_iff.mp (g u)).2
    refine ⟨x,(rel _ _).mpr ⟨u,b,p⟩,?_⟩
    intro y r
    have q := (rel _ _).mp r
    exact Label.unique m u q.2.1 b q.2.2 p
  · intro x u
    obtain ⟨f,p⟩ := (val x).mp u
    exact ⟨_,p.1,(rel _ _).mpr p⟩
  · exact fun f g => Signed.lt_iff m o n ((rel _ _).mp f) ((rel _ _).mp g)
  exact fun f g => Signed.eq_iff m o n ((rel _ _).mp f) ((rel _ _).mp g)

end Propagation

end
end UniversalDet.Literature
