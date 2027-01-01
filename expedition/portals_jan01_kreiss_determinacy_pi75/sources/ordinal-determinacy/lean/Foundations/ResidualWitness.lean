import Foundations.ResidualReflect

/-! Reflect the refinement name as well as its tower condition. -/
namespace UniversalDet.Foundations.Residual
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion
variable {τ σ ν u v : Z}
open Double
variable {s : Z}

def Pairs (S : Z) := ∀ x ∈ S, ∀ y ∈ S, pair x y ∈ S

theorem pairs (m : ModelsZF M) (lim : IsSuccLimit β) : Pairs (rankIn M β) :=
  fun _ x _ y => rankIn_iff.mpr ⟨m.ordered (Preserve.low x) (Preserve.low y),
    pair_below lim (rankIn_iff.mp x).2 (rankIn_iff.mp y).2⟩

theorem reflect_names (d : Ground M κ) (v : ModelsZFC V) (i : M ⊆ V)
    (hu : U ∈ V) (s : rankIn M κ ⊆ U) :
    HoldsClub V U (fun a => Pairs (a ∩ rankIn M κ) → ∀ D ∈ a,
      ∀ t ∈ a ∩ rankIn M κ, ∀ q ∈ a ∩ rankIn M κ, can (steps M κ) (rankIn M κ) D t q →
        can (steps M κ) (a ∩ rankIn M κ) D t q) := by
  let K := rankIn M κ
  let T : Rule3 (Fin 2) := fun _ r D y z =>
    ∀ t ∈ r 0, ∀ q ∈ r 0, y = pair t q → can (r 1) (r 0) D t q →
      z ∈ r 0 ∧ witness (r 1) D t q z
  have c : Described3 T := by
    intro β r x y z
    unfold T can witness relates
    firstOrder
  have h : InModel V ![K,steps M κ] := by intro j; fin_cases j; exact i d.cap; exact i d.steps_mem
  have l := answer_club v hu c h (by
    intro x hx y _
    by_cases p : ∃ t ∈ K, ∃ q ∈ K, y = pair t q ∧ can (steps M κ) K x t q
    · obtain ⟨t,_,q,_,rfl,_,a,b⟩ := p
      refine ⟨_,s a,?_⟩
      intro t' _ q' _ e _
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact ⟨a,b⟩
    exact ⟨_,hx,fun _ j _ k e o => (p ⟨_,j,_,k,e,o⟩).elim⟩)
  apply l.mono
  intro a _ k p D x t y q o b
  obtain ⟨_,j,z⟩ := k _ x _ (mem_inter.mp (p _ y _ o)).1
  obtain ⟨r,m⟩ := z _ (mem_inter.mp y).2 _ (mem_inter.mp o).2 rfl b
  exact ⟨_,mem_inter.mpr ⟨j,r⟩,m⟩

theorem family_club (d : Ground M κ) (f : Selector M κ F) (v : ModelsZFC V) (i : M ⊆ V)
    (hu : U ∈ V) (s : rankIn M κ ⊆ U) (e : Subtower.opens M κ ⊆ U) :
    HoldsClub V U (fun a => Pairs (a ∩ rankIn M κ) →
      ∀ D ∈ a, D ∈ ideals M κ → D ∈ family M κ F (a ∩ rankIn M κ)) := by
  have l := (pool_club d f v i hu s).and v hu
    ((reflect_decisions d v i hu e).and v hu (reflect_names d v i hu s))
  apply l.mono
  rintro a _ ⟨r,y,b⟩ h D x o
  refine mem_sep.mpr ⟨o,?_⟩
  intro t u k
  have c := decide_open d o k
  exact ⟨⟨_,r _ (y _ x o _ (mem_inter.mp u).1 k) c,(decides_iff c).mpr rfl⟩,b h _ x _ u⟩

def Meets (M : Z) (κ : Ord) (F S g : Z) :=
  ∀ E ∈ pool M κ F S, ∃ q ∈ E, q ∈ S ∧ q ∈ g

theorem master (d : Ground M κ) (f : Selector M κ F) (c : Simultaneous.Cut M κ S)
    (hp : p ∈ space M κ) (s : p ∈ S) :
    ∃ g, Gen M κ g ∧ p ∈ g ∧ Meets M κ F S g := by
  obtain ⟨_,a,b,k⟩ := Simultaneous.trace_master d.model d.unb d.card c hp s
  obtain ⟨_,z,w⟩ := d.tower.through d.count a
  exact ⟨_,z,z.upward _ w _ hp b,fun _ i => k _ z w _ (mem_sep.mp i).1 (f.useful _ c _ i)⟩

theorem reflect (d : Ground M κ) (gen : Gen M κ g) (z : Meets M κ F S g)
    (hd : D ∈ family M κ F S) (ht : t ∈ nodes M κ) (s : t ∈ S)
    (hp : p ∈ g) (k : can (steps M κ) (rankIn M κ) D t p) :
    ∃ q ∈ g, q ∈ S ∧ can (steps M κ) S D t q := by
  obtain ⟨⟨E,i,j⟩,b⟩ := (mem_sep.mp hd).2 _ s ht
  obtain rfl := (decides_iff (mem_sep.mp i).1).mp j
  obtain ⟨q,u,v,w⟩ := z _ i
  exact ⟨_,w,v,b _ v (decided d gen (mem_sep.mp hd).1 w u hp k)⟩

end
end UniversalDet.Foundations.Residual
