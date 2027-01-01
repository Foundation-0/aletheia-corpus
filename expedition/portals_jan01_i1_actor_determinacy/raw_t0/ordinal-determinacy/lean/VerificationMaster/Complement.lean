import VerificationMaster.Selection

namespace VerificationMaster.Selection
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small ExteriorHigh Foundations Descriptive
variable {M X K A B U Z' : Z} {χ : Ord} {μ : List (Letter X) → Z} {x : Play (Letter X)}

open SieveTransport Boundary

def opposite (M X A : Z) := (sequences M X).sep fun p => p ∉ A

theorem payoff (m : ModelsZF M) (hx : X ∈ M) (a : IsPayoff M X A) :
    IsPayoff M X (opposite M X A) := by
  constructor
  · have ha := a.1
    apply Rel.sep m (sequences_in m hx)
    model
  exact fun _ h => isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp h).1).2

theorem opposite_iff {p : Z} (m : ModelsZF M) (t : Sieve.isPlay (Sieve.inside M) X p) :
    p ∈ opposite M X A ↔ p ∉ A := by
  obtain ⟨hp,h⟩ := (play_iff m).mp t
  have f := isFunc_iff_play.mpr h
  exact mem_sep.trans (and_iff_right
    (mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr f.1,hp⟩,f⟩))

theorem swap (m : ModelsZF M) (hx : X ∈ M) (a : Absolute M X A) :
    Absolute M X (opposite M X A) := by
  apply (Nice.absolute m hx).mp
  intro d o
  obtain ⟨Y,Z',T,H,y,z,t,h,g,f⟩ := (Nice.absolute m hx).mpr a d o
  refine ⟨_,_,_,_,z,y,h,t,?_,?_⟩
  · intro p u
    rw [opposite_iff m u,not_not]
    exact (g p u).symm
  intro P R k s p e l n
  obtain ⟨w,b⟩ := f P R k s p e l n
  refine ⟨?_,?_⟩
  · rintro ⟨i,j,r,u⟩
    exact w ⟨_,_,u,r⟩
  intro q v
  obtain ⟨r,d,u⟩ := b q v
  exact ⟨_,d,u.symm⟩

end
end VerificationMaster.Selection
