import SieveInventory
import TransportProjection

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

open Forcing Cutoffs Limit.Packing
variable {α β γ δ ν κ τ : Ord}
local notation "C" => CountableIn

theorem unct_iff (m : ModelsZF W) :
    Sieve.uncountable (Sieve.inside W) β.toZFSet ↔ Ordinal.omega0 < β ∧ CardinalIn W β := by
  refine ⟨fun h => ⟨?_,(card_iff m).mp h.1⟩,fun h => unct m h.2 h.1⟩
  by_contra! le
  have sub := Ordinal.toZFSet_subset_toZFSet_iff.mpr le
  have e : β.toZFSet ∈ W := h.1.1.1
  apply h.2
  refine ⟨e,_,omega_iff.mpr ⟨m.omega_mem,rfl⟩,graphOn β.toZFSet id,
    maps_iff.mpr ⟨graph_mem m e (Tm.var ()),graph_fn (fun _ h => sub h)⟩,?_⟩
  exact fun _ _ _ a b => (pair_graphOn.mp (at_iff.mp a)).2.symm.trans
    (pair_graphOn.mp (at_iff.mp b)).2

theorem ultra_iff (m : ModelsZF W) :
    Sieve.ultra (Sieve.inside W) I U ↔ FilterOn W I U := by
  constructor
  · rintro ⟨hi,hu,t,sub,c,d,b⟩
    refine ⟨hu,fun _ h => mem_powers.mpr ⟨m.trans _ hu h,fun _ => (sub _ h).1 _⟩,
      t,?_,?_,?_,?_⟩
    · intro h
      obtain ⟨x,hx⟩ := (sub _ h).2
      exact notMem_empty x hx
    · intro A ha B hb s
      obtain ⟨u,v⟩ := mem_powers.mp hb
      exact d _ _ ha u (fun _ hz => s hz) (fun _ hz => v hz)
    · intro A ha B hb
      have h := large_iff.mp (c _ _ ha hb)
      rwa [sep_inter (fun _ => (sub _ ha).1 _)] at h
    · intro A ha
      obtain ⟨u,v⟩ := mem_powers.mp ha
      exact (b _ u (fun _ hz => v hz)).imp_right large_iff.mp
  · intro u
    refine ⟨m.trans _ u.internal u.unit,u.internal,u.unit,fun A h =>
      ⟨fun _ hz => (mem_powers.mp (u.subsets h)).2 hz,?_⟩,?_,?_,?_⟩
    · by_contra bad
      have eq : A = ∅ := ZFSet.ext fun x => ⟨fun k => (bad ⟨x,k⟩).elim,fun k => (notMem_empty x k).elim⟩
      exact u.proper (eq ▸ h)
    · intro A B ha hb
      rw [large_iff,sep_inter (mem_powers.mp (u.subsets ha)).2]
      exact u.inter _ ha _ hb
    · exact fun A B a b s t => u.upward _ a _ (mem_powers.mpr ⟨b,fun _ => t _⟩) (fun _ => s _)
    · intro A ha sub
      exact (u.decides _ (mem_powers.mpr ⟨ha,fun _ => sub _⟩)).imp_right large_iff.mpr

theorem nonprincipal_iff (u : FilterOn W I U) :
    Sieve.nonprincipal U ↔ ∀ i ∈ I, ({i} : Z) ∉ U := by
  refine ⟨fun h i _ a => h _ a ⟨i,fun _ => mem_singleton⟩,?_⟩
  rintro h A a ⟨x,p⟩
  have eq : A = {x} := ZFSet.ext fun y => (p y).trans mem_singleton.symm
  exact h x ((mem_powers.mp (u.subsets a)).2 ((p x).mpr rfl)) (eq ▸ a)

theorem complete_iff (m : ModelsZF W) (u : FilterOn W I U) :
    Sieve.completeBelow (Sieve.inside W) I U I ↔ CompleteBelow W I U := by
  constructor
  · intro h J hj F hf fn
    obtain ⟨S,t,k⟩ := h J hj F (maps_iff.mpr ⟨hf,fn⟩)
    exact ⟨S,t,fun j _ A a x hx => ((k x).mp hx).2 j A (at_iff.mpr a)⟩
  · intro h J hj F f
    obtain ⟨hf,fn⟩ := maps_iff.mp f
    obtain ⟨S,t,k⟩ := h J hj F hf fn
    have hi := m.trans _ u.internal u.unit
    have hJ := m.trans _ hi hj
    have hu := u.internal
    have e : (fun i => ∀ j A, Sieve.atGraph F j A → i ∈ A) =
        (fun i => ∀ j ∈ J, ∀ A ∈ U, pair j A ∈ F → i ∈ A) := by
      funext i
      exact propext ⟨fun g j _ A _ a => g j A (at_iff.mpr a),
        fun g j A a => g j (pair_mem_prod.mp (fn.1 (at_iff.mp a))).1
          A (pair_mem_prod.mp (fn.1 (at_iff.mp a))).2 (at_iff.mp a)⟩
    rw [large_iff,e]
    apply u.upward _ t _ (mem_powers.mpr ⟨Rel.sep m hi (by model),sep_subset⟩)
    exact fun _ a => mem_sep.mpr ⟨(mem_powers.mp (u.subsets t)).2 a,fun j b A _ c => k j b A c a⟩

theorem measurable_iff (m : ModelsZF W) :
    Sieve.measurable (Sieve.inside W) β.toZFSet ↔ Measurable W β := by
  unfold Sieve.measurable
  rw [unct_iff m]
  simp only [ultra_iff m]
  exact ⟨fun ⟨⟨a,b⟩,U,u,p,c⟩ => ⟨a,b,U,u,(nonprincipal_iff u).mp p,(complete_iff m u).mp c⟩,
    fun ⟨a,b,U,u,p,c⟩ => ⟨⟨a,b⟩,U,u,(nonprincipal_iff u).mpr p,(complete_iff m u).mpr c⟩⟩


end
end SieveTransport
