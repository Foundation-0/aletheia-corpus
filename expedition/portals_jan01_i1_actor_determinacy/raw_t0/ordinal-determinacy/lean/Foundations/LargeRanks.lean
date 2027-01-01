import Foundations.InternalLift

/-! Use one sufficiently high supercompact rank as target. Removing
the top power set gives an elementary embedding between ZF models. -/
namespace UniversalDet.Foundations.Preserve
noncomputable section
open ZFSet Order Iteration Limit
variable {M D V A a : Z} {δ β η ζ : Ord} {j : Z → Z}

def Under (W A : Z) := ∀ x ∈ W, x ∈ A ↔ ∃ y ∈ W, x ∈ y

theorem under (m : ModelsZF M) : Under (rankIn M (η+1)) (rankIn M η) := by
  intro x hx
  constructor
  · intro h
    have k := rankIn_iff.mp h
    refine ⟨({x,x} : Z),rankIn_iff.mpr ⟨m.pair _ k.1 _ k.1,?_⟩,mem_pair.mpr (.inl rfl)⟩
    rw [rank_pair,max_self]
    exact lt_succ_iff.mpr (succ_le_iff.mpr k.2)
  rintro ⟨y,hy,h⟩
  have le : y.rank ≤ η := lt_succ_iff.mp (rankIn_iff.mp hy).2
  exact rankIn_iff.mpr ⟨low hx,(rank_lt_of_mem h).trans_le le⟩

theorem below_top (m : ModelsZF M) (hη : η.toZFSet ∈ M)
    (e : Elementary (fun _ => False) (rankIn M (η+1)) (rankIn M (ζ+1)) j) :
    Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j := by
  have src := rankIn_trans m.trans (η+1)
  have dst := rankIn_trans m.trans (ζ+1)
  have x : rankIn M η ∈ rankIn M (η+1) :=
    rankIn_iff.mpr ⟨m.rank_mem hη,(rankIn_le _ _).trans_lt (lt_succ _)⟩
  have c : Expressible (fun W (v : Fin 1 → Z) => Under W (v 0)) := by
    unfold Under
    firstOrder
  have k : Under (rankIn M (ζ+1)) (j (rankIn M η)) :=
    (c.transfer e src dst (fun _ => _) (fun _ => x)).mp (under m)
  have eq : j (rankIn M η) = rankIn M ζ := by
    ext z
    constructor
    · intro u
      have p := dst _ (e.maps x) u
      exact (under m _ p).mpr ((k _ p).mp u)
    intro u
    have p : z ∈ rankIn M (ζ+1) :=
      rankIn_iff.mpr ⟨low u,(rankIn_iff.mp u).2.trans (lt_succ _)⟩
    exact (k _ p).mpr ((under m _ p).mp u)
  exact eq ▸ restriction e src dst x

theorem ranks (m : ModelsZF M) (sc : SupercompactIn M δ) (unb : UnboundedSupercompacts M)
    (lt : β < δ) (ha : a ∈ M) :
    ∃ η < δ, ∃ α < η, β < α ∧ ∃ ζ > δ, ζ.toZFSet ∈ M ∧
      ModelsZF (rankIn M η) ∧ ModelsZF (rankIn M ζ) ∧ ∃ j : Z → Z,
      graphOn (rankIn M η) j ∈ M ∧
      Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j ∧
      (∀ ξ < α, j ξ.toZFSet = ξ.toZFSet) ∧ j α.toZFSet = δ.toZFSet ∧
      ∃ b ∈ rankIn M η, j b = a := by
  have hd := sc.2.1.1
  let ξ := max β Ordinal.omega0
  have l : ξ < δ := max_lt lt sc.1
  have hm := m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  let p := pair ξ.toZFSet a
  let K := ({δ.toZFSet,p} : Z)
  have hk : K ∈ M := m.pair _ hd _ (m.ordered hm ha)
  obtain ⟨ζ,hz,large⟩ := unb _ (m.rankOrdinal hk)
  have dz : δ < ζ := (Ordinal.rank_toZFSet _).symm.trans_lt
    ((rank_lt_of_mem (show δ.toZFSet ∈ K by simp [K])).trans hz)
  have pk : p ∈ rankIn M ζ := rankIn_iff.mpr ⟨m.ordered hm ha,
    (rank_lt_of_mem (show p ∈ K by simp [K])).trans hz⟩
  obtain ⟨η,ed,α,ae,q,hq,j,hj,e,fix,mov,eq⟩ := sc.2.2 _ dz large.2.1.1 _ pk
  have hη := m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr ed)
  have d := rankIn_trans m.trans η
  have k := below_top m hη e
  obtain ⟨first,second⟩ := Magidor.unpack k d (rankIn_trans m.trans ζ) hq eq
  have ax : α.toZFSet ∈ rankIn M η :=
    rankIn_iff.mpr ⟨m.trans _ hη (Ordinal.toZFSet_mem_toZFSet_iff.mpr ae),
      (Ordinal.rank_toZFSet _).trans_lt ae⟩
  have lo := Magidor.below k ax fix mov l first
  have w := Magidor.cut m large
  have v := Down.model k d w (d _ ax
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_right _ _).trans_lt lo)))
  have sub : rankIn M η ⊆ rankIn M (η+1) :=
    fun _ h => rankIn_iff.mpr ⟨low h,(rankIn_iff.mp h).2.trans (lt_succ _)⟩
  exact ⟨η,ed,α,ae,(le_max_left _ _).trans_lt lo,ζ,dz,large.2.1.1,v,w,j,
    m.restrictGraph hj (m.rank_mem hη) sub,k,fix,mov,second⟩

end
end UniversalDet.Foundations.Preserve
