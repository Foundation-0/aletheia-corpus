import Foundations.LargeRanks

/-! Recover the exact supercompact hypothesis from rank embeddings
with prescribed elements in their range. Cardinality is a conclusion. -/
namespace UniversalDet.Foundations.Preserve
noncomputable section
open ZFSet Order Iteration
variable {M V W : Z} {j : Z → Z} {δ κ η θ α : Ord}

def RangeProperty (M : Z) (δ : Ord) :=
  ∀ β < δ, ∀ a ∈ M, ∃ η < δ, ∃ α < η, β < α ∧ ∃ ζ > δ,
    ModelsZF (rankIn M η) ∧ ModelsZF (rankIn M ζ) ∧ ∃ j : Z → Z,
    graphOn (rankIn M η) j ∈ M ∧
    Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j ∧
    (∀ ξ < α, j ξ.toZFSet = ξ.toZFSet) ∧ j α.toZFSet = δ.toZFSet ∧
    ∃ b ∈ rankIn M η, j b = a

theorem ranked (ha : α.toZFSet ∈ M) (lt : α < η) : α.toZFSet ∈ rankIn M η :=
  rankIn_iff.mpr ⟨ha,(Ordinal.rank_toZFSet _).trans_lt lt⟩

theorem cardinal (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (p : RangeProperty M δ) :
    CardinalIn M δ := by
  refine ⟨hd,?_⟩
  rintro β lt ⟨F,hf,u,surj⟩
  obtain ⟨η,ed,α,ae,ba,ζ,_,v,w,j,_,e,fix,mov,b,hb,rfl⟩ := p β lt F hf
  have ad := ae.trans ed
  have am := m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr ad)
  have ax := ranked am ae
  obtain ⟨i,hi,entry⟩ := surj _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ad)
  obtain ⟨ξ,hξ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  have l := hξ.trans ba
  have xs := v.trans _ ax (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  have code : Expressible (fun _ (r : Fin 3 → Z) =>
      ∃ y ∈ r 0, pair (r 1) y ∈ r 2) := by firstOrder
  have hv : InModel (rankIn M η) ![α.toZFSet,ξ.toZFSet,b] := by
    intro i; fin_cases i; exact ax; exact xs; exact hb
  have ex : ∃ y ∈ α.toZFSet, pair ξ.toZFSet y ∈ b := by
    apply (code.transfer e v.trans w.trans _ hv).mpr
    change ∃ y ∈ j α.toZFSet, pair (j ξ.toZFSet) y ∈ j b
    rw [mov,fix _ l]
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ad,entry⟩
  obtain ⟨y,hy,k⟩ := ex
  obtain ⟨γ,hγ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
  have t := e.entry v.trans w.trans hb k
  rw [fix _ l,fix _ hγ] at t
  exact hγ.ne (Ordinal.toZFSet_injective (isFunc_unique u t entry))

theorem successor_image (v : ModelsZF V) (w : ModelsZF W)
    (e : Elementary (fun _ => False) V W j)
    (h : θ.toZFSet ∈ V) (eq : j θ.toZFSet = κ.toZFSet) :
    (θ+1).toZFSet ∈ V ∧ j (θ+1).toZFSet = (κ+1).toZFSet := by
  have hs : (θ+1).toZFSet ∈ V := by rw [Ordinal.toZFSet_add_one]; exact v.adjoin h h
  have code : Expressible (fun D (r : Fin 2 → Z) =>
      ∀ z ∈ D, z ∈ r 1 ↔ z = r 0 ∨ z ∈ r 0) := by firstOrder
  have hv : InModel V ![θ.toZFSet,(θ+1).toZFSet] := by
    intro i; fin_cases i; exact h; exact hs
  have t : ∀ z ∈ W, z ∈ j (θ+1).toZFSet ↔ z = j θ.toZFSet ∨ z ∈ j θ.toZFSet := by
    apply (code.transfer e v.trans w.trans _ hv).mp
    change ∀ z ∈ V, z ∈ (θ+1).toZFSet ↔ z = θ.toZFSet ∨ z ∈ θ.toZFSet
    simp only [Ordinal.toZFSet_add_one,mem_insert_iff,implies_true]
  rw [eq] at t
  have hm : κ.toZFSet ∈ W := eq ▸ e.maps h
  refine ⟨hs,?_⟩
  ext z
  rw [Ordinal.toZFSet_add_one κ,mem_insert_iff]
  exact ⟨fun k => (t _ (w.trans _ (e.maps hs) k)).mp k,fun k => (t _
    (k.elim (fun l => l.symm ▸ hm) (fun l => w.trans _ hm l))).mpr k⟩

theorem nested (le : θ ≤ η) : rankIn (rankIn M η) θ = rankIn M θ := by
  ext z
  simp only [rankIn_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le le⟩,h.2⟩⟩

theorem sufficient (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (big : Ordinal.omega0 < δ)
    (p : RangeProperty M δ) : SupercompactIn M δ := by
  refine ⟨big,cardinal m hd p,?_⟩
  intro κ lt hk a ha
  obtain ⟨η,ed,α,ae,_,ζ,_,v,w,j,hj,e,fix,mov,b,hb,eq⟩ :=
    p _ big _ (m.ordered hk (low ha))
  obtain ⟨⟨x,hx,k⟩,y,hy,rfl⟩ := Magidor.unpack e v.trans w.trans hb eq
  have theta := v.rankOrdinal hx
  have t := map_rank e v w hx
  rw [k,Ordinal.rank_toZFSet] at t
  have ax := ranked (m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ae.trans ed))) ae
  have l : α < x.rank := Ordinal.toZFSet_mem_toZFSet_iff.mp ((e.mem ax theta).mpr
    (by rw [mov,t]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))
  have yy := map_rank e v w hy
  have yr := (e.mem (v.rankOrdinal hy) theta).mpr (by
    rw [yy,t]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rankIn_iff.mp ha).2)
  obtain ⟨hs,u⟩ := successor_image v w e theta t
  have es : x.rank+1 < η := by simpa using (rankIn_iff.mp hs).2
  have zs : κ+1 < ζ := by
    have z := (rankIn_iff.mp (e.maps hs)).2
    rwa [u,Ordinal.rank_toZFSet] at z
  have cut := rank_restrict e v w.trans hs
  rw [u,Ordinal.rank_toZFSet,nested es.le,nested zs.le] at cut
  exact ⟨_,(rankIn_iff.mp hx).2.trans ed,α,l,y,rankIn_iff.mpr
    ⟨low hy,Ordinal.toZFSet_mem_toZFSet_iff.mp yr⟩,j,
    m.restrictGraph hj (m.rank_mem (low hs)) (fun _ h =>
      rankIn_iff.mpr ⟨low h,(rankIn_iff.mp h).2.trans es⟩),cut,fix,mov,rfl⟩

end
end UniversalDet.Foundations.Preserve
