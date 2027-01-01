import Foundations.PovedaPoints

/-! Reflect a stationary collection of samples to one small seed.
The new tower condition refines any prescribed trace restriction. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

def Hits (M K U A p : Z) :=
  ∃ X ∈ K, ∃ B ∈ M, p = pair X B ∧ ∃ S ∈ M, (∀ x ∈ S, x ∈ U) ∧
    Segment K S ∧ ∃ F ∈ M, Onto X S F ∧ Pushes S F B A

theorem hits_code (k u a p : ι) :
    Expressible (fun W v => Hits W (v k) (v u) (v a) (v p)) := by
  unfold Hits Segment Onto Pushes RangeTest
  firstOrder

theorem Focus.fix_trace (v : Focus M κ η ζ) (hx : X ∈ rankIn M η)
    (xk : X ∈ rankIn M κ) (e : v.j X = X) (ha : a ∈ rankIn M η) :
    v.j a ∩ X = a ∩ X := by
  ext y
  simp only [mem_inter]
  apply and_congr_left
  intro hy
  have u := v.d.trans _ hx hy
  have t := (v.e.mem u hx).mp hy
  rw [e] at t
  have f := v.back _ u (rankIn_trans v.m.trans κ _ xk t)
  rw [v.e.mem u ha,f]

theorem Site.reflect (s : Site M κ U P) (m : ModelsZF M) (sk : SupercompactIn M κ)
    (unb : UnboundedSupercompacts M) (hx : pair X B ∈ space M κ)
    (h : Positive M U C) (a : C ⊆ A) (k : ∀ c ∈ C, c ∩ X ∈ B) :
    ∃ q ∈ space M κ, Hits M (rankIn M κ) U A q ∧
      relates (Tower.order M κ) q (pair X B) := by
  have xk := (positive_of_pair m hx).1
  obtain ⟨η,ζ,v,xd,e,r⟩ := Focus.make m sk unb xk (m.ordered s.levels.member h.member)
  obtain ⟨⟨Y,hy,rfl⟩,D,hd,rfl⟩ := v.split r
  have t := (positive_map v.toReflectionMap hy hd).mpr h
  have yk := rankIn_iff.mpr ⟨low hy,(rankIn_iff.mp hy).2.trans v.small⟩
  have q := t.condition m sk yk
  have f := v.graph_in hy
  obtain ⟨j,b⟩ := direct_mem m (low hy) s.levels.member f (v.acts hy)
  refine ⟨_,q,⟨_,yk,_,t.member,rfl,_,j,fun _ h => b h,v.segment hy s.sub,_,
    f,direct_onto _ _,push_direct v.j t.domain (fun _ l => a (v.direct hy hd t.domain l))⟩,?_⟩
  apply (Tower.below m q hx).mpr
  constructor
  · intro x h
    have xi := v.d.trans _ xd h
    have ik := rankIn_trans m.trans κ _ xk h
    have l := (v.e.mem xi xd).mp h
    rw [e] at l
    exact (v.e.mem xi hy).mpr (by rw [v.back _ xi (rankIn_trans m.trans κ _ xk l)]; exact s.sub ik)
  intro d l
  have dm := v.d.trans _ hd l
  have p := k _ ((v.e.mem dm hd).mp l)
  rwa [v.fix_trace xd xk e dm] at p

theorem Site.hits (s : Site M κ U P) (w : Founded M κ g) (unb : UnboundedSupercompacts M)
    (ha : A ∈ M) (sub : A ⊆ P)
    (h : ∀ X B, pair X B ∈ g → ∃ C, Positive M U C ∧ C ⊆ A ∧ ∀ c ∈ C, c ∩ X ∈ B) :
    ∃ S, Point w U P S ∧ imageSupport w.map S ∈ w.map A := by
  have m := w.model.1
  have b := w.forcing
  have r := (hits_code (ι := Option (Fin 3)) (some 0) (some 1) (some 2) none).sep m
    b.order.conditions ![rankIn M κ,U,A] (by
      intro i; fin_cases i; exact m.rank_mem w.card.2.1.1; exact s.levels.member; exact ha)
  obtain ⟨q,hq,t⟩ := b.meet w.gen r (by
    intro p hp
    obtain ⟨X,_,B,rfl,_⟩ := unpack m (w.gen.cond _ hp)
    obtain ⟨C,c,d,k⟩ := h _ _ hp
    obtain ⟨q,z,l,u⟩ := s.reflect m w.card unb (w.gen.cond _ hp) c d k
    exact ⟨_,mem_sep.mpr ⟨z,l⟩,u⟩)
  obtain ⟨X,hx,B,_,rfl,S,hs,l,e,F,hf,f,k⟩ := (mem_sep.mp t).2
  have j := push_seed w hs hf ha hq f k
  exact ⟨_,⟨hs,fun _ z => l _ z,⟨_,hx,_,hf,f⟩,e,
    Persist.map_subset m w.image ha s.club.member sub j⟩,j⟩

end
end UniversalDet.Foundations.Poveda
