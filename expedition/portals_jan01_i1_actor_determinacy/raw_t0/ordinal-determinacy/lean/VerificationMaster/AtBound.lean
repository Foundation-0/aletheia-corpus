import VerificationMaster.ForcedIff
import VerificationMaster.External

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}
open Descriptive

theorem restriction (hs : s ∈ M) (sf : IsFunc j X s) (tf : IsFunc i X t) (e : s ⊆ t) :
    Sieve.restricts (Sieve.inside M) t j s := by
  refine ⟨((maps_iff (M := Sieve.inside M)).mpr ⟨hs,sf⟩).1,?_⟩
  intro k h x
  rw [at_iff,at_iff]
  refine ⟨fun u => e u,?_⟩
  intro b
  obtain ⟨y,hy,_⟩ := sf.2 _ h
  obtain rfl := (UniversalDet.isFunc_iff.mp tf).2.1 (e hy) b
  exact hy

theorem tree (m : ModelsZF M) (hx : X ∈ M) (hy : Y ∈ M)
    (t : Sieve.tree (Sieve.inside M) X Y T) :
    ∃ z : Descriptive.tree (Letter X × Letter Y), treeZ z = T := by
  apply read_tree m hx hy
  constructor
  · intro z h
    obtain ⟨i,s,t,k,a,b,l⟩ := t.2.1 z h
    obtain ⟨s',f⟩ := maps_iff.mp a
    obtain ⟨t',g⟩ := maps_iff.mp b
    exact ⟨_,(fin_iff m).mp k,_,s',_,t',pair_iff.mp l,f,g⟩
  intro i _ p hp q _ n u j k _ a ha b hb f v w
  exact at_iff.mp (t.2.2 i j p q a b (maps_iff.mpr ⟨hp,u.1⟩) (at_iff.mpr n) k
    (restriction ha f.1 u.1 (fun z => v z)) (restriction hb f.2 u.2 (fun z => w z)))

theorem bound (m : ModelsZF M) (hx : X ∈ M) {δ : Ord} (hd : δ.toZFSet ∈ M) :
    Sieve.complementing (Sieve.inside M) X A δ.toZFSet ↔ AtBound M X A δ := by
  constructor
  · rintro ⟨Y,U,T,H,y,u,t,h,l,c⟩
    obtain ⟨hy,o⟩ := ord_iff.mp y
    obtain ⟨hu,v⟩ := ord_iff.mp u
    obtain ⟨γ,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp o
    obtain ⟨ν,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp v
    obtain ⟨s,rfl⟩ := tree m hx hy t
    obtain ⟨z,rfl⟩ := tree m hx hu h
    refine ⟨γ,ν,hy,hu,⟨s,z⟩,⟨t.1,h.1⟩,?_,(iff_forced m hd
      (isOrdinal_toZFSet δ) hx hy hu t.1 h.1).mp c⟩
    intro x w
    obtain ⟨a,b⟩ := l _ ((play_iff m).mpr ⟨w,x,rfl⟩)
    exact ⟨(SieveTransport.path_iff m hx hy s x).symm.trans a,(SieveTransport.path_iff m hx hu z x).symm.trans b⟩
  · intro f
    obtain ⟨Y,U,T,H,y,u,t,h,l,c⟩ := tree_pair m hx f
    exact ⟨_,_,_,_,y,u,t,h,l,(iff_forced m hd (isOrdinal_toZFSet δ) hx y.1 u.1 t.1 h.1).mpr c⟩

theorem absolute (m : ModelsZF M) (hx : X ∈ M) :
    (∀ d, Sieve.ordinal (Sieve.inside M) d →
      Sieve.complementing (Sieve.inside M) X A d) ↔ Absolute M X A := by
  exact ⟨fun e _ h => (bound m hx h).mp (e _ (ord_iff.mpr ⟨h,isOrdinal_toZFSet _⟩)),
    fun e _ h => complementing m hx e h⟩

end
end VerificationMaster.Nice
