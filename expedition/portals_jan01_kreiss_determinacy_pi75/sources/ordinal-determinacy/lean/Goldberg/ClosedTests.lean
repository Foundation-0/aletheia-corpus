import Goldberg.Parameters

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}

theorem local_test (m : ModelsZF D) (a : Positive D A₀) (p : Pred D p₀)
    (cl : ∀ {x : Z} {s : ℕ → Z}, x ∈ Cantor D → A₀ x → RealLim s x →
      Soon (fun i => s i ∈ Cantor D ∧ A₀ (s i) ∧ p₀ (s i)) → p₀ x) :
    On D A₀ p₀ := by
  obtain ⟨K,d,T,c,r⟩ := Project.bound m a
  let b := fun x y t => SuslinSelect.At T x y t ∧ p₀ x
  have e : Explicit D b := by
    have w := c.old
    have q := m.empty
    unfold Explicit Pred b SuslinSelect.At left right
    model
  have st : Stable D K b := by
    intro x y t f g h i j k X Y Z E
    have t := c.stable i j k X Y Z (E.map fun _ e => ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩)
    exact ⟨t,cl i ((r _ i _ j).mpr ⟨_,k,t⟩) X (E.map fun _ e =>
      ⟨e.1,(r _ e.1 _ e.2.1).mpr ⟨_,e.2.2.1,e.2.2.2.1⟩,e.2.2.2.2⟩)⟩
  refine ⟨K,represented d e st ?_⟩
  intro x i y j
  exact ⟨fun ⟨u,w⟩ => by obtain ⟨_,v,z⟩ := (r _ i _ j).mp u; exact ⟨_,v,z,w⟩,
    fun ⟨_,v,z,w⟩ => ⟨(r _ i _ j).mpr ⟨_,v,z⟩,w⟩⟩

theorem equality (m : ModelsZF D) (a : Positive D A₀) (h : ContinuousAt D A₀ f)
    (g' : ContinuousAt D A₀ g) : On D A₀ fun x => f x = g x := by
  have b := h.1
  have c := g'.1
  apply local_test m a (by model)
  intro x s i t l q
  have e := q.map fun _ v => And.intro v.1 v.2.1
  exact RealLim.eq (h.2.1 _ i t) (g'.2.1 _ i t) (h.2.2 i t l e)
    (g'.2.2 i t l e) (q.map fun _ v => v.2.2)

theorem witness_bit (m : ModelsZF D) : Positive D (fun x => x.Nonempty) := by
  let b := fun (x : Z) (_ : Z) t => ev t (natZ 0) ∈ x
  have e : Explicit D b := by
    have z := natZ_mem m 0
    unfold Explicit Pred b left right
    model
  have st : Stable D omegaZ b := by
    intro x y t f g h i j k X Y Z E
    have a := natZ_in_omega 0
    have l := value (stream.mp k).2 a
    obtain ⟨n,u,v,w⟩ := (E.both ((Z _ a).both (X _ l))).some
    exact w.mp (v ▸ u.2.2.2)
  refine ⟨_,represented (natural_bound m) e st ?_⟩
  intro x i y _
  constructor
  · rintro ⟨k,j⟩
    exact ⟨_,stream.mpr ⟨graph_mem m m.omega_mem (Tm.const (m.trans _ (mem_powers.mp i).1 j)),
      graph_fn (fun _ _ => (mem_powers.mp i).2 j)⟩,by unfold b; rwa [ev_graph (natZ_in_omega _)]⟩
  exact fun ⟨_,_,j⟩ => ⟨_,j⟩

end
end VerificationMaster.Goldberg
