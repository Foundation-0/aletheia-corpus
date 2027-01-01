import UniversalDet.StageCoding
import UniversalDet.IterationRule

/-! The concrete frame supplies the entire stage interface.
There are no additional hypotheses about plans or generics here. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing Search.Code
variable {M H P R : Z} {S : Series} {i j : Ord}

namespace Layer
variable (d : Layer M S i H P R)

theorem earlier (hj : j < i) : d.alphabet.earlier j = (S j).P := by
  ext p
  constructor
  · intro h
    obtain ⟨hp,u⟩ := mem_sep.mp h
    let a : d.Point := ⟨p,hp⟩
    exact (a.earlier hj).mp ((fixed_iff a hj).mp u)
  · intro h
    have k := d.ident.sub d.toPrior hj h
    let a : d.Point := ⟨p,k⟩
    exact mem_sep.mpr ⟨k,(fixed_iff a hj).mpr ((a.earlier hj).mpr h)⟩

theorem rel_eq : d.alphabet.relation = R := by
  ext p
  exact ⟨fun h => (mem_inter.mp h).1,fun h => mem_inter.mpr ⟨h,d.ident.typed h⟩⟩

theorem prefix_eq (hj : j < i) : Frame.prefixOrd d.alphabet j = (S j).R := by
  rw [Frame.prefixOrd,d.earlier hj]
  ext p
  constructor
  · intro h
    obtain ⟨k,u⟩ := mem_inter.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp u
    exact (d.ident.restrict d.toPrior hj hx hy).mpr k
  · intro h
    have u := (d.prev _ hj).typed h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp u
    exact mem_inter.mpr ⟨(d.ident.restrict d.toPrior hj hx hy).mp h,u⟩

theorem staged (prev : ∀ j < i, Success M S j ∅ (S j)) : Frame.Staged d.alphabet S H where
  pres := d.presentation
  ctx := d.toBackground
  table := d.tab
  earlier := fun _ hj => d.earlier hj
  order := fun _ hj => d.prefix_eq hj
  worlds := by rw [d.rel_eq]; rfl
  projection := by
    intro j hj
    rw [d.rel_eq]
    exact d.ident.projection d.toPrior hj
  token := fun _ _ _ _ => Iff.rfl
  bound := fun _ hj _ _ h => d.tab.token d.model hj h.1 h.2
  values := by
    intro j _ G g y _
    rw [d.rel_eq] at g
    exact congrArg (fun u => val u y) (d.atRow_eq g j)
  allowed := by
    intro j _ G g
    rw [d.rel_eq] at g
    exact congrArg (fun u => Frame.ValuesAt (extension M u) (S j).γ (S j).δ) (d.atRow_eq g j)
  small := by
    intro j _ G g X
    rw [d.rel_eq] at g
    change SmallDomain (extension M (d.atRow j (d.visible G))) (S j).γ X ↔ _
    rw [d.atRow_eq g]
  tail := fun a _ _ le hi => tail a le hi
  top := fun _ h => (prev _ h).top
  reservoir := fun _ h => (prev _ h).reservoir

end Layer

theorem modelsLayer (M : Z) : ModelsLayer M := by
  intro S i H P R d prev
  exact ⟨d.coding,d.alphabet,d.staged prev,rfl,d.rel_eq,fun _ => Iff.rfl,fun _ => rfl⟩

end
end UniversalDet.Stages
