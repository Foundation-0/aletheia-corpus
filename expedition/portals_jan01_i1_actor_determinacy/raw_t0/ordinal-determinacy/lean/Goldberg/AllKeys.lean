import Goldberg.FirstCode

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

def keyed (D X r y : Z) :=
  ∃ p ∈ D, ∃ z ∈ D, ∃ u ∈ D, r = pair p (pair z u) ∧
    ∃ M ∈ D, ∃ T ∈ D, ∃ I ∈ D, ∃ H ∈ D,
      firstCode D X p z M T I H ∧ viaKey D M X z T I H u y

theorem keyed_rel [Fintype α] (m : ModelsZF D) (x r y : α) :
    Boundary.Rel D (fun v => keyed D (v x) (v r) (v y)) := by
  unfold keyed
  iterate 3 apply Rel.ex
  apply Rel.conj
  · model
  iterate 4 apply Rel.ex
  exact (firstCode_rel m _ _ _ _ _ _ _).conj (viaKey_rel m _ _ _ _ _ _ _ _)

theorem Origin.full_key (o : Origin φ M (Cantor D) z T I H)
    (m : ModelsZF D) (dc : DC D) (a : M ∈ D) (i : x ∈ M) :
    ∃ r ∈ hereditary D, ∀ y, keyed D (Cantor D) r y ↔ y = x := by
  obtain ⟨u,b,d⟩ := o.via m dc a (cantor_transitive m) (fun _ j => real_object m j) i
  let p := serial φ Fin.val 2
  have c := real_object m o.input
  refine ⟨_,hc_pair m dc (ht_index m p) (hc_pair m dc c b),fun y => ?_⟩
  constructor
  · rintro ⟨_,_,_,_,_,_,e,N,h,J,_,K,_,G,_,f,s⟩
    obtain ⟨rfl,q⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    obtain ⟨rfl,rfl,rfl,rfl⟩ := o.identical ((firstCode_at m h).mp f)
    exact (d _).mp s
  intro e
  have g := m.trans _ a
  exact ⟨_,natZ_mem m p,_,hc_old m c,_,hc_old m b,rfl,_,a,_,g (o.display o.top),
    _,g o.time,_,g o.book,(firstCode_at m a).mpr o,(d _).mpr e⟩
end
end VerificationMaster.Goldberg
