import Foundations.TowerPrecipitous

/-! Simultaneous capture reflects below the height. For stationarity
on the height cut itself the preimage is the critical rank cut and
every countable sample maps to itself. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

theorem reflect_cut (m : ModelsZF M) (sk : SupercompactIn M κ)
    (unb : UnboundedSupercompacts M) (p : Positive M (rankIn M κ) A) :
    ∃ X ∈ rankIn M κ, X.IsTransitive ∧ ∃ B, Positive M X B ∧ B ⊆ A := by
  obtain ⟨η,ek,α,ae,l,ζ,kz,_,d,v,j,g,e,h,r,B,hb,b⟩ :=
    ranks m sk unb sk.1 p.member
  have fix := fixes d v e ae h
  have wo : omegaZ.rank < α := (Ordinal.rank_toZFSet _).trans_lt l
  have n := fun i => fix (natZ i) (m.trans _ m.omega_mem (natZ_in_omega i))
    ((rank_lt_of_mem (natZ_in_omega i)).trans wo)
  let w : ReflectionMap M κ η ζ := ⟨m,d,v,ek,j,g,e,n,fix _ m.omega_mem wo⟩
  have a : α.toZFSet ∈ rankIn M η := rankIn_iff.mpr
    ⟨m.trans _ sk.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ae.trans ek)),
      (Ordinal.rank_toZFSet _).trans_lt ae⟩
  have hx := d.rank_mem a
  have eq := map_rankIn e d v.trans a
  rw [Preserve.nested ae.le,r,Ordinal.rank_toZFSet,Preserve.nested kz.le] at eq
  rw [Preserve.nested ae.le] at hx
  have t := (positive_map w hx hb).mpr (by
    change Positive M (j (rankIn M α)) (j B)
    rwa [eq,b])
  have y := rankIn_iff.mpr ⟨low hx,(rankIn_iff.mp hx).2.trans ek⟩
  refine ⟨_,y,rankIn_trans m.trans _,_,t,?_⟩
  intro x k
  have q := (e.mem (d.trans _ hb k) hb).mp k
  rw [b] at q
  apply Eq.mp (congrArg (· ∈ A) (show j x = x from ?_)) q
  have c := t.domain k
  rw [Cross.same d hx] at c
  have u : j x = imageSupport j x := countable_image d w.image c
  rw [u]
  have z : ∀ y ∈ x, j y = y := by
    intro y hy
    exact fix y (low ((countable_parts c).2 hy)) (rankIn_iff.mp ((countable_parts c).2 hy)).2
  ext y
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := mem_range.mp h
    exact (z _ i.property).symm ▸ i.property
  exact fun h => mem_range.mpr ⟨⟨_,h⟩,z _ h⟩

end
end UniversalDet.Foundations.Tower
