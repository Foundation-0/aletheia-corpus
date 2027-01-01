import SupportBase.Closed

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

variable {Y T h q : Z}

def application (Y : Z) := (prod (prod Y Y) Y).sep fun p =>
  ∃ f ∈ Y, ∃ x ∈ Y, p = pair (pair f x) (ev f x)

theorem app_mem (m : ModelsZF D) (h : Y ∈ D) : application Y ∈ D := by
  unfold application
  apply Rel.sep m (m.product (m.product h h) h)
  model

theorem app_edges : pair (pair f x) y ∈ application Y ↔
    f ∈ Y ∧ x ∈ Y ∧ y ∈ Y ∧ y = ev f x := by
  constructor
  · intro h
    obtain ⟨e,_,u,_,v,c⟩ := mem_sep.mp h
    obtain ⟨p,r⟩ := pair_inj.mp c
    obtain ⟨rfl,rfl⟩ := pair_inj.mp p
    exact ⟨u,v,(pair_mem_prod.mp e).2,r⟩
  rintro ⟨u,v,w,c⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨u,v⟩,w⟩,_,u,_,v,by rw [c]⟩

theorem app_unique : UniqueValues (application Y) := by
  intro a b c p q
  obtain ⟨f,_,x,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (mem_sep.mp p).1).1
  exact (app_edges.mp p).2.2.2.trans (app_edges.mp q).2.2.2.symm

structure Family (D : Z) where
  I : Z
  H : Z
  ordinal : I.IsOrdinal
  dom : I ∈ D
  graph : H ∈ D
  unique : UniqueValues H

def Family.Has (r : Family D) (x : Z) := Hit r.I r.H x

def Family.Applies (r : Family D) :=
  ∀ {f x y : Z}, r.Has f → r.Has x → UniqueValues f → pair x y ∈ f → r.Has y

theorem closed_seed (m : ModelsZF D) (o : L.IsOrdinal) (hl : L ∈ D) (hf : F ∈ D)
    (g : UniqueValues F) : ∃ r : Family D, r.Applies ∧ ∀ l ∈ L, ∀ x, pair l x ∈ F → r.Has x := by
  let Y := rankIn D (F.rank+1)
  have h : Y ∈ D := m.rank_mem (by
    rw [Ordinal.toZFSet_add_one]
    exact m.adjoin (m.rankOrdinal hf) (m.rankOrdinal hf))
  have t := rankIn_trans m.trans (F.rank+1)
  have inY : F ∈ Y := rankIn_iff.mpr ⟨hf,Order.lt_succ _⟩
  obtain ⟨i,hi,d,H,b,u,c⟩ := closed m h hl hf (app_mem m h) o g app_unique
  let G := H ∩ prod i Y
  have bg : G ∈ D := by
    have u := m.product hi h
    change H.sep (fun a => a ∈ prod i Y) ∈ D
    apply Rel.sep m b
    model
  have ug : UniqueValues G := fun _ _ _ a z => u (mem_inter.mp a).1 (mem_inter.mp z).1
  let r : Family D := ⟨i,G,d,hi,bg,ug⟩
  have pin (z : Z) : r.Has z ↔ Hit i H z ∧ z ∈ Y := by
    constructor
    · rintro ⟨j,e,w⟩
      exact ⟨⟨_,e,(mem_inter.mp w).1⟩,(pair_mem_prod.mp (mem_inter.mp w).2).2⟩
    rintro ⟨⟨j,e,w⟩,a⟩
    exact ⟨_,e,mem_inter.mpr ⟨w,pair_mem_prod.mpr ⟨e,a⟩⟩⟩
  refine ⟨r,?_,fun l a x p => (pin x).mpr
    ⟨c.1 l a _ (snd_in t (t _ inY p)) p,snd_in t (t _ inY p)⟩⟩
  intro f x y a v k q
  obtain ⟨j,l⟩ := (pin _).mp a
  obtain ⟨n,z⟩ := (pin _).mp v
  have hy := snd_in t (t _ l q)
  exact (pin _).mpr ⟨c.2 f l x z y hy j n (app_edges.mpr ⟨l,z,hy,(ev_eq k q).symm⟩),hy⟩

end
end VerificationMaster.Support
