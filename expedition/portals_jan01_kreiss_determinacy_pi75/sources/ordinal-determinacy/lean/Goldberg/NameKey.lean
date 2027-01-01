import Goldberg.LastColumn

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

def decodeAnchor (X z T I H : Z) :=
  addOne H (addOne I (addOne T (addOne z (addOne X id))))

theorem Origin.supply_fixed (o : Origin φ M X z T I H) (m : ModelsZF D) (dc : DC D)
    (a : M ∈ D) (s : X ⊆ hereditary D) :
    Supplies D (decodeAnchor X z T I H) (anchors X z T I H) := by
  have r : Supplies D id (fun x => x ∈ X) := ⟨Tm.var (),fun _ i => ⟨_,s i,rfl⟩⟩
  have u := m.trans _ a o.seed
  have y := m.trans _ a o.time
  have b := r.extend m dc u
  have c := b.extend m dc (m.trans _ u o.input)
  have d := c.extend m dc (m.trans _ y o.top)
  have e := d.extend m dc y
  have f := e.extend m dc (m.trans _ a o.book)
  refine ⟨f.1,fun x h => f.2 _ ?_⟩
  unfold anchors at h
  tauto


def viaKey (D M X z T I H u y : Z) :=
  y ∈ M ∧ ∃ n ∈ D, ∃ p ∈ D, ∃ t ∈ D, u = pair n (pair p t) ∧
    readsName D M p n (tupleOf n t (decodeAnchor X z T I H)) y

theorem Origin.via (o : Origin φ M X z T I H) (m : ModelsZF D) (dc : DC D)
    (a : M ∈ D) (tr : X.IsTransitive) (s : X ⊆ hereditary D) (i : x ∈ M) :
    ∃ u ∈ hereditary D, ∀ y, viaKey D M X z T I H u y ↔ y = x := by
  obtain ⟨_,n,ψ,v,b,t,g⟩ := o.all_named m a tr i
  obtain ⟨r,e,d⟩ := (o.supply_fixed m dc a s).tuple m dc t
  let p := serial ψ (lastIndex n) (n+1)
  refine ⟨_,hc_pair m dc (ht_index m n) (hc_pair m dc (ht_index m p) e),fun y => ?_⟩
  constructor
  · rintro ⟨j,_,_,_,_,_,_,eq,k⟩
    obtain ⟨rfl,h⟩ := pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := pair_inj.mp h
    rw [d] at k
    exact (g _ j).mp ((readsName_iff m a b ψ j).mp k)
  rintro rfl
  exact ⟨i,_,natZ_mem m n,_,natZ_mem m p,_,hc_old m e,rfl,
    by rw [d]; exact (readsName_iff m a b ψ i).mpr ((g _ i).mpr rfl)⟩
end
end VerificationMaster.Goldberg
