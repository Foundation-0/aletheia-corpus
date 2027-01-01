import Continuum.ReflectFormula

/- Strengthen the read-only lifting calculation at a reflecting cut.
   Keep the full graph before restricting to an arbitrary lower rank. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

def HighCut (W : Z) (α : Ord) := Reflects W α ∧ SupercompactIn W α

theorem Good.high (w : Good W α) (m : ModelsZF W) : HighCut W α :=
  ⟨w.1,supercompact_of_extendible m w.2⟩

theorem nested (k : α ≤ b) : rankIn (rankIn W b) α = rankIn W α := by
  ext x
  rw [rankIn_iff,rankIn_iff,rankIn_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le k⟩,h.2⟩⟩

theorem combined (l : Seed.Link W (rankIn W b) (rankIn W d) δ jmp j) :
    Elementary (fun _ => False) (rankIn W b) W j :=
  ⟨fun _ h => l.rightCut.maps (l.critical.elem.maps h),
    fun n φ v h => (l.critical.elem.2 n φ v h).trans
      (l.rightCut.2 n φ _ (fun i => l.critical.elem.maps (h i)))⟩

theorem sends (l : Seed.Link W (rankIn W b) (rankIn W d) δ jmp j)
    (m : UnboundedSupercompacts W) (x : HighCut W α) (h : α < b) :
    HighCut W (up j α) := by
  have s := l.critical.source
  have w := l.outer
  have e := combined l
  have k := rankIn_iff.mpr ⟨x.1.1,(Ordinal.rank_toZFSet _).trans_lt h⟩
  have u := (CardinalCode.unbounded s w l.leftCut).mpr m
  have y := CardinalCode.map s w l.leftCut u k
  rw [id_eq,Ordinal.rank_toZFSet] at y
  have z := (CardinalCode.map s w e u k).mp (y.mpr x.2)
  refine ⟨⟨z.2.1.1,Magidor.cut w z,?_⟩,z⟩
  have q := cut_elementary l.leftCut s w.trans k (by
    rw [Limit.up,id_eq,Ordinal.rank_toZFSet]
    exact x.1.2.2)
  have a := elementary_up s w.trans e (s.rank_mem k) q
  rw [map_rankIn e s w.trans k] at a
  exact a

theorem higher (l : Seed.Link W (rankIn W b) (rankIn W d) δ jmp j)
    (m : UnboundedSupercompacts W) (x : HighCut W δ) :
    HighCut W jmp := by
  have y := sends l m x ((Ordinal.rank_toZFSet _).symm.trans_lt (rankIn_iff.mp l.critical.high).2)
  rwa [Limit.up,l.height,Ordinal.rank_toZFSet] at y

end
end CanonicalContinuum.Reuse
