import Goldberg.BisimTest

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

def repaired (D I G a x : Z) := if Bottom D I (ev G x) then x else a

def recoverSet (D I P G a z : Z) :=
  score D I (ev G (repaired D I G a (arg D z))) (ev P (param D z))

def directory (D I P G a : Z) := graphOn (Cantor D) (recoverSet D I P G a)

structure IndexBook (D I P G a : Z) : Prop where
  model : ModelsZF D
  base : I ∈ D
  points : RealCover D I P
  tables : Displays D I P G
  fallback : a ∈ Cantor D
  null : ev G a = ∅

namespace IndexBook
variable (ib : IndexBook D I P G a)
include ib

theorem blank : Bottom D I (ev G a) := by
  rw [ib.null]
  exact bottom_of_rank (f := id) (fun _ _ _ _ h => (notMem_empty _ h).elim)

theorem desk (h : x ∈ Cantor D) :
    ev G (repaired D I G a x) ∈ powers D (prod I I) ∧
    Bottom D I (ev G (repaired D I G a x)) := by
  unfold repaired
  split
  · exact ⟨value ib.tables.1.2.1 h,by assumption⟩
  exact ⟨value ib.tables.1.2.1 ib.fallback,ib.blank⟩

theorem decoder : Fn D (recoverSet D I P G a) := by
  have m := ib.model
  have p := ib.points.1
  have i := ib.base
  have g := ib.tables.1.1
  have r := (arg_cont (A₀ := fun _ => True) m).1
  have t := (param_cont (A₀ := fun _ => True) m).1
  have h := (mem_powers.mp ib.fallback).1
  have q := m.power _ i
  unfold recoverSet
  apply score_term m i
  · unfold repaired Bottom
    model
  model

theorem onto : RealCover D (objects D I) (directory D I P G a) := by
  have m := ib.model
  have h (z) (b : z ∈ Cantor D) : recoverSet D I P G a z ∈ objects D I := by
    obtain ⟨i,j⟩ := ib.desk (col_mem m 1 b)
    exact object_iff.mpr ⟨_,i,j,_,value ib.points.2.1 (col_mem m 2 b),rfl⟩
  refine ⟨graph_mem m (cantor_mem m) ib.decoder,graph_fn h,?_⟩
  intro x t
  obtain ⟨R,r,s,b,u,e⟩ := object_iff.mp t
  obtain ⟨z,j,rfl⟩ := im_iff.mp (ib.tables.1.2.2 r)
  obtain ⟨y,k,rfl⟩ := im_iff.mp (ib.points.2.2 u)
  obtain ⟨l,_,v,w⟩ := CodesAD.links m 0 j k
  apply im_iff.mpr
  refine ⟨_,l,?_⟩
  rw [directory,ev_graph l,recoverSet,arg,param,v,w,repaired,ite_eq_left s,e]
end IndexBook

end
end VerificationMaster.Goldberg
