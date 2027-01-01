import Foundations.TowerDecide

/-! Coherence gives a unique checked code at each index. Its reading
at the sample is unique as well, by totality of the representative. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Limit.OrderTest Persist
variable {P n o t : Z}

def Picked (M : Z) (κ : Ord) (S T p a i x : Z) :=
  x ∈ S ∧ ∃ q ∈ space M κ, Captures M a q ∧ relates (order M κ) q p ∧ pair q (pair i x) ∈ T

theorem Picked.unique (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (sk : SupercompactIn M κ) (hn : n ∈ M) (hs : S ∈ M)
    (k : Record M κ n S T) (hp : p ∈ space M κ) (f : FallName M κ S n p)
    (c : Coherent M κ a) (hi : i ∈ omegaZ)
    (u : Picked M κ S T p a i x) (v : Picked M κ S T p a i y) : x = y := by
  obtain ⟨hx,q,hq,r,t,e⟩ := u
  obtain ⟨hy,q',hq',r',_,e'⟩ := v
  have b := base m.1 sk.2.1.1
  have tp := top m.1 sk
  obtain ⟨z,hz,l,l'⟩ := c _ hq _ hq' r r'
  obtain ⟨g,gen,h⟩ := b.through cnt hz
  have j := gen.upward _ h _ hq l
  have j' := gen.upward _ h _ hq' l'
  have fn := (f _ gen (gen.upward _ j _ hp t)).1
  have d := m.1.product m.1.omega_mem hs
  exact isFunc_unique fn (TruthTable.sound b tp hn d k gen j (pair_mem_prod.mpr ⟨hi,hx⟩) e)
    (TruthTable.sound b tp hn d k gen j' (pair_mem_prod.mpr ⟨hi,hy⟩) e')

theorem picked_step (hp : p ∈ space M κ) (ha : a ∈ Samples M κ)
    (c : Coherent M κ a) (r : Captures M a p) (j : ℕ)
    (e : ∃ q ∈ demand M κ S T p (natZ j), Captures M a q) :
    ∃ x y, Picked M κ S T p a (natZ j) x ∧ Picked M κ S T p a (natZ (j+1)) y ∧
      DropAt M a x y := by
  obtain ⟨q,hq,l⟩ := e
  obtain ⟨h,z⟩ := mem_sep.mp hq
  obtain ⟨v,i,_,w,x,hx,y,hy,⟨_,_,rfl,s⟩,⟨_,_,rfl,t⟩,k⟩ :=
    z.resolve_left (fun n => n (c _ hp _ h r l))
  obtain rfl := (succ_iff j _).mp w
  exact ⟨_,_,⟨hx,_,h,l,v,s⟩,⟨hy,_,h,l,v,t⟩,k _ ha l⟩

theorem no_fall (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (hn : n ∈ M) (hb : B ∈ M) (hp : p ∈ space M κ) :
    ¬ FallName M κ (roster M κ B) n p := by
  intro f
  let S := roster M κ B
  have hs := roster_mem m.1 sk hb
  obtain ⟨T,ht,k⟩ := table_exists (base m.1 sk.2.1.1) (top m.1 sk) hn
    (m.1.product m.1.omega_mem hs)
  obtain ⟨a,ha,c,h,w⟩ := decisions m cnt sk unb hn hb ht k hp f
  let V := {u : Z | ∃ i : ℕ, ∃ x, Picked M κ S T p a (natZ i) x ∧ Reads M x a u}
  have nonempty : V.Nonempty := by
    obtain ⟨x,_,e,_,u,_,_,_,r,_⟩ := picked_step hp ha c h 0 (w 0)
    exact ⟨u,0,x,e,r⟩
  obtain ⟨u,⟨i,x,d,r⟩,least⟩ := ZFSet.mem_wf.has_min V nonempty
  obtain ⟨z,y,e,l,b,_,v,_,j,s,t⟩ := picked_step hp ha c h i (w i)
  obtain rfl := Picked.unique m cnt sk hn hs k hp f c (natZ_in_omega i) d e
  obtain ⟨g,rfl,_⟩ := roster_rep m.1 d.1
  have eq : u = b := ((g.reads m.1 ha).mp r).symm.trans ((g.reads m.1 ha).mp j)
  exact least _ ⟨i+1,y,l,s⟩ (eq.symm ▸ t)

end
end UniversalDet.Foundations.Tower
