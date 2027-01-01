import Coding.PairBound

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000

open Propagation Search.Code.Listing

theorem graph_ext (a : IsFunc X K F) (b : IsFunc X K G)
    (eq : ∀ x ∈ X, ev F x = ev G x) : F = G := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,i,_,rfl⟩ := mem_prod.mp (a.1 h)
    rw [← ev_eq (isFunc_iff.mp a).2.1 h,eq x hx]
    exact entry b hx
  intro h
  obtain ⟨x,hx,i,_,rfl⟩ := mem_prod.mp (b.1 h)
  rw [← ev_eq (isFunc_iff.mp b).2.1 h,← eq x hx]
  exact entry a hx

theorem pair_spec (e : pairOp D K K K K P) :
    IsFunc (prod K K) K P ∧ ∀ x ∈ prod K K, Place D K (prod K K) (ev P x) x := by
  obtain ⟨X,_,r,f,t⟩ := e
  obtain rfl := pair_domain.mp r
  exact ⟨f,fun _ h => t _ h _ (value f h) (entry f h)⟩

theorem pair_unique (m : ModelsZF D) (t : Theta D K)
    (s : H ⊆ D) (e : pairOp H K K K K Q) (r : pairOp D K K K K P) : Q = P := by
  obtain ⟨w,b⟩ := prioritize m t.1 t.2.1
  obtain ⟨q,u⟩ := pair_spec e
  obtain ⟨p,v⟩ := pair_spec r
  apply graph_ext q p
  intro x hx
  exact Listing.index_unique w ((place_iff t.2.1 w b).mp ((u _ hx).lift s))
    ((place_iff t.2.1 w b).mp (v _ hx))

theorem pair_injects (m : ModelsZF D) (t : Theta D K)
    (r : pairOp D K K K K P) : Boundary.Injects (prod K K) K P := by
  obtain ⟨w,b⟩ := prioritize m t.1 t.2.1
  obtain ⟨p,v⟩ := pair_spec r
  refine ⟨fun _ h => value p h,?_⟩
  intro x hx y hy a
  have e := v _ hx
  rw [a] at e
  exact Listing.value_unique w ((place_iff t.2.1 w b).mp e)
    ((place_iff t.2.1 w b).mp (v _ hy))

/-- A single canonical coding graph is recovered in every transitive ZF
submodel containing K, with no cardinality assumption internal to it. -/
theorem pairing (m : ModelsZF D) (t : Theta D K) :
    ∃ P ∈ D, OrdinalDefinition.only pairOp D K K K K P ∧ IsFunc (prod K K) K P ∧
      Boundary.Injects (prod K K) K P ∧
      ∀ H, ModelsZF H → H ⊆ D → K ∈ H → P ∈ H ∧ OrdinalDefinition.only pairOp H K K K K P := by
  have s : D ⊆ D := fun _ a => a
  obtain ⟨P,p,r⟩ := pair_exists m t m s t.1
  refine ⟨_,p,⟨r,fun _ _ q => pair_unique m t s q r⟩,(pair_spec r).1,pair_injects m t r,?_⟩
  intro H h a b
  obtain ⟨Q,q,u⟩ := pair_exists m t h a b
  obtain rfl := pair_unique m t a u r
  exact ⟨q,u,fun _ _ e => pair_unique m t a e r⟩

end
end VerificationMaster.Coding
