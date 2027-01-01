import Continuum.ShiftLiteral
import UniversalDet.StageSupport

/- Adapted from UniversalDet.StageReal and IterationRule for mixed row types. -/
namespace CanonicalContinuum.Flat.Block
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Forcing UniversalDet.Search.Code ZFSet
open UniversalDet.Stages (Series Data Table Background Fits Cut Tidy Over over_iff Limits
  limits_code limits_iff line in_line line_mem Fiber fiber_iff tidy_code tidy_take line_take
  twice terms entries entries_mem take_sub joinAt join_low join_high join_take)
local notation "Ord" => UniversalDet.Ord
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

theorem staged (top : ∀ j < i, IsTop (S j).P (S j).R ∅)
    (reservoir : ∀ j < i, Row.Reservoir M (S j).P (S j).R ∅ (S j).δ.toZFSet (S j).U) :
    Shift.Staged d.alphabet S H where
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
    exact congrArg (fun u => Label.allowed (extension M u) (S j).γ (S j).δ) (d.atRow_eq g j)
  small := by
    intro j _ G g X
    rw [d.rel_eq] at g
    change SmallDomain (extension M (d.atRow j (d.visible G))) (S j).γ X ↔ _
    rw [d.atRow_eq g]
  tail := fun a _ _ le hi => tail a le hi
  top := top
  reservoir := reservoir

end Layer

theorem Layer.top_empty (d : Layer M S i H P R) :
    ∀ j < d.frame.endPt, d.frame.read d.top j = ∅ := by
  intro j _
  ext ⟨a,x,y⟩
  change Row.triple a.code x y ∈ line j.toZFSet ∅ ↔ False
  rw [in_line]
  exact iff_of_false (notMem_empty _) id

theorem Layer.literal (d : Layer M S i H P R) {C : Frame.Coding M d.frame}
    (code : ∀ p, C.code p = p.code) :
    ∀ b ≤ d.frame.endPt, ∀ p, C.code (d.frame.proj b p) = takeBelow b.toZFSet (C.code p) := by
  intro b hb p
  rw [code,code]
  exact p.project hb

end
end CanonicalContinuum.Flat.Block
