import Goldberg.BareOld

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

theorem next_ordinal (a : T.IsOrdinal) : (insert T T).IsOrdinal := by
  simpa only [Ordinal.toZFSet_add_one,a.toZFSet_rank_eq] using isOrdinal_toZFSet (T.rank + 1)

theorem chronicle_old (m : ModelsZF D) (a : X ∈ D) (i : I ∈ D) (o : I.IsOrdinal) :
    ∃ H ∈ D, H = graphOn I (ev H) ∧ UniqueValues H ∧
      ∀ j ∈ I, pair j (ev H j) ∈ H ∧ ev H j = strata X j := by
  obtain ⟨H,h,k⟩ := Recurrence.exists_history Construct.rule_code m (m.ordered a m.empty) o i
  have aux := k
  obtain ⟨Y,_,u,_⟩ := aux
  have q := (isFunc_iff.mp u).2.1
  refine ⟨_,h,?_,q,?_⟩
  · ext x
    constructor
    · intro r
      obtain ⟨j,b,_,_,rfl⟩ := mem_prod.mp (u.1 r)
      exact pair_graphOn.mpr ⟨b,(ev_eq q r).symm⟩
    intro r
    obtain ⟨_,b,rfl⟩ := mem_graphOn.mp r
    obtain ⟨_,_,p⟩ := k.entry m b
    rwa [ev_eq q p]
  intro j b
  obtain ⟨y,c,p⟩ := k.entry m b
  have t := o.mem b
  have f := stage_value (α := j.rank) m a m.empty (by rw [t.toZFSet_rank_eq]; exact m.trans _ i b)
  rw [t.toZFSet_rank_eq] at f
  rw [ev_eq q p]
  exact ⟨p,Recurrence.Value.unique m t c f.1 (k.value m o i h p) f.2⟩

theorem origin_old (m : ModelsZF D) (a : X ∈ D) (b : z ∈ X) (t : T ∈ D) (o : T.IsOrdinal)
    (e : entryAt φ X z (strata X T)) (l : ∀ i ∈ T, ¬ entryAt φ X z (strata X i)) :
    ∃ M ∈ D, ∃ H, Origin φ M X z T (insert T T) H := by
  have j := m.adjoin t t
  have r := next_ordinal o
  obtain ⟨H,h,w,u,v⟩ := chronicle_old m a j r
  obtain ⟨M,f,y,k,c,d⟩ := bare_old m j h
  have z := v T (mem_insert _ _)
  rw [←z.2] at e
  have s := y _ (snd_in y (y _ c z.1)) e.1
  refine ⟨_,f,_,⟨⟨⟨y,s,k,c,r,u,fun _ i => (v _ i).1⟩,fun _ i => (v _ i).2⟩,
    b,rfl,w,d,e,?_⟩⟩
  intro i g
  rw [(v _ (mem_insert_of_mem _ g)).2]
  exact l _ g
end
end VerificationMaster.Goldberg
