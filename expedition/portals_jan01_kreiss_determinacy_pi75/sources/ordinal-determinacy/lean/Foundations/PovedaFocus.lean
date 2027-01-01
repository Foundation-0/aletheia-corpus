import Foundations.PovedaSeed

/-! A reflecting map can be required to fix an arbitrary bounded
initial segment. Every point mapped into the height cut is fixed. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

structure Focus (M : Z) (κ η ζ : Ord) extends ReflectionMap M κ η ζ where
  back : ∀ y ∈ rankIn M η, j y ∈ rankIn M κ → j y = y

namespace Focus
variable (w : Focus M κ η ζ)

theorem make (m : ModelsZF M) (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (hy : Y ∈ rankIn M κ) (ha : a ∈ M) :
    ∃ η ζ, ∃ w : Focus M κ η ζ, Y ∈ rankIn M η ∧ w.j Y = Y ∧ w.Hit a := by
  obtain ⟨η,ek,α,ae,l,ζ,_,_,d,v,j,g,e,h,r,z,hz,o⟩ :=
    ranks m sk unb (max_lt sk.1 (rankIn_iff.mp hy).2) ha
  obtain ⟨wo,yl⟩ := max_lt_iff.mp l
  have fix := fixes d v e ae h
  have om : omegaZ.rank < α := (Ordinal.rank_toZFSet _).trans_lt wo
  have n := fun i => fix (natZ i) (m.trans _ m.omega_mem (natZ_in_omega i))
    ((rank_lt_of_mem (natZ_in_omega i)).trans om)
  let u : ReflectionMap M κ η ζ := ⟨m,d,v,ek,j,g,e,n,fix _ m.omega_mem om⟩
  have t : α.toZFSet ∈ rankIn M η := rankIn_iff.mpr
    ⟨m.trans _ sk.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ae.trans ek)),
      (Ordinal.rank_toZFSet _).trans_lt ae⟩
  have k : ∀ y ∈ rankIn M η, j y ∈ rankIn M κ → j y = y := by
    intro y yi l
    apply fix y (low yi)
    apply Ordinal.toZFSet_mem_toZFSet_iff.mp
    apply (e.mem (d.rankOrdinal yi) t).mpr
    rw [map_rank e d v yi,r]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rankIn_iff.mp l).2
  exact ⟨_,_,⟨u,k⟩,rankIn_iff.mpr ⟨low hy,yl.trans ae⟩,fix _ (low hy) yl,_,hz,o⟩

theorem down (h : w.Hit Y) (hy : Y ∈ rankIn M κ) :
    Y ∈ rankIn M η ∧ w.j Y = Y := by
  obtain ⟨y,hi,rfl⟩ := h
  have k := w.back _ hi hy
  exact ⟨k.symm ▸ hi,congrArg w.j k⟩

theorem segment (hx : X ∈ rankIn M η) (s : rankIn M κ ⊆ w.j X) :
    Segment (rankIn M κ) (imageSupport w.j X) := by
  intro y hy l x h
  obtain ⟨a,rfl⟩ := mem_range.mp hy
  have am := w.d.trans _ hx a.property
  have b := w.back _ am l
  have xm := w.d.trans _ am (b ▸ h)
  have xk := rankIn_iff.mpr ⟨low xm,(rankIn_iff.mp xm).2.trans w.small⟩
  have k := w.back _ xm (by
    have z := (w.e.mem xm am).mp (b ▸ h)
    exact rankIn_trans w.m.trans κ _ l z)
  exact mem_range.mpr ⟨⟨_,(w.e.mem xm hx).mpr (by rw [k]; exact s xk)⟩,k⟩

theorem includes (hx : X ∈ rankIn M η) (x : Z) (h : x ∈ w.j X) (k : w.Hit x) :
    x ∈ imageSupport w.j X := by
  obtain ⟨y,r,rfl⟩ := k
  exact mem_range.mpr ⟨⟨_,(w.e.mem r hx).mpr h⟩,rfl⟩

theorem direct (hx : X ∈ rankIn M η) (hb : B ∈ rankIn M η)
    (s : B ⊆ CountableIn M X) (ha : a ∈ B) : imageSupport w.j a ∈ w.j B := by
  have k : a ∈ CountableIn (rankIn M η) X := (Cross.same w.d hx) ▸ (s ha)
  have eq : w.j a = imageSupport w.j a := countable_image w.d w.image k
  rw [← eq]
  exact (w.e.mem (w.d.trans _ hb ha) hb).mp ha

end Focus
end
end UniversalDet.Foundations.Poveda
