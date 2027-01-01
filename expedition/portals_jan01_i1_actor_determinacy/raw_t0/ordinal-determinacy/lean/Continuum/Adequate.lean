import Continuum.InnerDirect

/- Reflect to the parameter-free inner world before restricting the graph. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

open UniversalDet.Search.Code
variable {L : Language} {E : Expanded} {K : Z} {high : Bool}

theorem points (m : ModelsZF K) : α < K.rank ↔ α.toZFSet ∈ K := by
  refine ⟨fun h => ?_,fun h => (Ordinal.rank_toZFSet _).symm.trans_lt (rank_lt_of_mem h)⟩
  by_contra no
  apply h.not_ge
  apply rank_le_iff.mpr
  intro x k
  rcases lt_trichotomy x.rank α with l|l|l
  · exact l
  · exact (no (l ▸ m.rankOrdinal k)).elim
  exact (no (Limit.Packing.low m (m.rankOrdinal k) l)).elim

theorem InnerWorld.map (w : InnerWorld W K)
    (l : Seed.Link W (rankIn W b) (rankIn W d) δ jmp j) :
    Elementary (fun _ => False) (rankIn K b) K j := by
  obtain ⟨L,h⟩ := w.defined
  exact inner h l.leftCut (combined l)

theorem InnerWorld.link (w : InnerWorld W K)
    (l : Seed.Link W (rankIn W b) (rankIn W d) δ jmp j)
    (x : HighCut W η) (y : HighCut W (Limit.up j η))
    (z : δ < η) (r : η < b) (t : b < jmp)
    (g : graphOn (rankIn K η) j ∈ K) :
    Seed.Link K (rankIn K η) (rankIn K (Limit.up j η)) δ jmp j := by
  have s : ModelsZF (rankIn K b) := by
    obtain ⟨L,h⟩ := w.defined
    have a := inner h l.leftCut l.leftCut
    have p : Ordinal.omega0 < b :=
      (Ordinal.rank_toZFSet _).symm.trans_lt (rankIn_iff.mp l.critical.source.omega_mem).2
    exact Down.model a (rankIn_trans w.model.trans _) w.model
      (rankIn_iff.mpr ⟨w.model.omega_mem,(Ordinal.rank_toZFSet _).trans_lt p⟩)
  have k := rankIn_iff.mpr ⟨w.ords _ x.1.1,(Ordinal.rank_toZFSet _).trans_lt r⟩
  have e := rank_restrict (w.map l) s w.model.trans k
  rw [nested r.le] at e
  exact make w.model (w.reflects x) (w.reflects y) z (r.trans t) g e l.critical.fixed l.height

def Adequate (W K : Z) (α : Ord) :=
  HighCut W α ∧ ∀ φ : Form (Fin 1),
    (∀ i, CriticalLinks K.rank K (HighCut W) i → Holds K φ (fun _ => i.toZFSet)) →
      Holds K φ (fun _ => α.toZFSet)

theorem moves_adequate (w : InnerWorld W K)
    (l : Seed.Link W (rankIn W b) (rankIn W d) δ jmp j)
    (m : UnboundedSupercompacts W) (x : Adequate W K α) (h : α < b) :
    Adequate W K (Limit.up j α) := by
  have k := rankIn_iff.mpr ⟨w.ords _ x.1.1.1,(Ordinal.rank_toZFSet _).trans_lt h⟩
  obtain ⟨L,u⟩ := w.defined
  have i : Elementary (fun _ => False) (rankIn K b) K id := inner u l.leftCut l.leftCut
  have o := (maps_ordinal (w.map l) (rankIn_trans w.model.trans _) w.model.trans
    k (isOrdinal_toZFSet _)).toZFSet_rank_eq
  refine ⟨sends l m x.1 h,?_⟩
  intro φ a
  unfold Limit.up
  rw [o]
  exact ((w.map l).2 1 φ (fun _ => α.toZFSet) (fun _ => k)).mp
    ((i.2 1 φ (fun _ => α.toZFSet) (fun _ => k)).mpr (x.2 φ a))

end
end CanonicalContinuum.Reuse
