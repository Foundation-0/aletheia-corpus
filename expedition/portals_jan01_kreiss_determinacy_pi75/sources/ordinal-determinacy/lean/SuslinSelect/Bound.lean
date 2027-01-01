import SuslinSelect.Maps
import SuslinSelect.Union

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD

def StrictSuslin (D P : Z) :=
  ∃ K, Represented D K fun x y => ev P x ∈ ev P y

theorem enlarge (h : K ⊆ I) (v : p ∈ sequences D K) : p ∈ sequences D I := by
  obtain ⟨a,g⟩ := stream.mp v
  refine stream.mpr ⟨a,?_,g.2⟩
  intro z t
  obtain ⟨i,b,j,c,rfl⟩ := mem_prod.mp (g.1 t)
  exact pair_mem_prod.mpr ⟨b,h c⟩

theorem Closed.enlarge (c : Closed D K T) (d : Bound D I) (b : K ⊆ I) : Closed D I T := by
  refine ⟨d.label,d.ord,c.old,?_,?_⟩
  · intro z e
    obtain ⟨x,a,t,l,rfl⟩ := mem_prod.mp (c.typed e)
    obtain ⟨y,q,t,p,rfl⟩ := mem_prod.mp l
    exact pair_mem_prod.mpr ⟨a,pair_mem_prod.mpr ⟨q,SuslinSelect.enlarge b p⟩⟩
  intro x a y h t v l
  have k : t ∈ sequences D K := by
    obtain ⟨old,f⟩ := stream.mp v
    refine stream.mpr ⟨old,?_,f.2⟩
    intro z e
    obtain ⟨i,p,j,_,rfl⟩ := mem_prod.mp (f.1 e)
    obtain ⟨n,rfl⟩ := omegaZ_cases p
    obtain ⟨_,_,_,_,_,_,u,_,w⟩ := l _ (natZ_in_omega (n+1))
    have m := (w _ (natZ_lt.mpr (Nat.lt_succ_self n))).2
    rw [ev_eq (isFunc_iff.mp f).2.1 e] at m
    exact pair_mem_prod.mpr ⟨p,m.symm ▸ value (stream.mp (c.types u).2.2).2 p⟩
  apply c.limit _ a _ h _ k
  intro n g
  obtain ⟨u,a,v,p,w,_,e,q,r⟩ := l _ g
  exact ⟨_,a,_,p,_,(c.types e).2.2,e,q,r⟩

theorem StrictSuslin.bound (m : ModelsZF D) (h : StrictSuslin D P) :
    ∃ K, Bound D K ∧ Represented D K (fun x y => ev P x ∈ ev P y) := by
  obtain ⟨K,T,c,l⟩ := h
  have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  rcases c.ord.mem_trichotomous o with h|h|h
  · have d : Bound D omegaZ := ⟨m,m.omega_mem,o,fun _ e => e⟩
    have b := o.subset_of_mem h
    refine ⟨_,d,T,c.enlarge d b,?_⟩
    intro x a y q
    rw [l _ a _ q]
    exact ⟨fun ⟨_,k,e⟩ => ⟨_,enlarge b k,e⟩,fun ⟨_,_,e⟩ => ⟨_,(c.types e).2.2,e⟩⟩
  · subst K
    exact ⟨_,⟨m,m.omega_mem,o,fun _ e => e⟩,T,c,l⟩
  exact ⟨_,⟨m,c.labels,c.ord,c.ord.subset_of_mem h⟩,T,c,l⟩

theorem Represented.columns (d : Bound D K) (h : Represented D K fun x y => ev P x ∈ ev P y) :
    Represented D K fun x y => ev P (col D (natZ 1) x) ∈ ev P (col D (natZ 1) y) := by
  obtain ⟨T,c,l⟩ := h
  let m := d.zf
  let p := fun x y t => At T (col D (natZ 1) x) (col D (natZ 1) y) t
  have ex : Explicit D p := by
    have a := c.old
    have b := natZ_mem m 1
    have w := m.omega_mem
    have r := table_mem m
    unfold Explicit Pred p At col num left right
    model
  have st : Stable D K p := by
    intro x y t f v u a b z X Y Z' A
    exact c.stable (col_mem m 1 a) (col_mem m 1 b) z (X.column m 1) (Y.column m 1) Z'
      (A.map fun _ e => ⟨col_mem m 1 e.1,col_mem m 1 e.2.1,e.2.2⟩)
  exact represented d ex st fun _ a _ b => l _ (col_mem m _ a) _ (col_mem m _ b)

end
end VerificationMaster.SuslinSelect
