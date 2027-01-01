import Foundations.Regular
import UniversalDet.LimitCutModel

/-! Replacement in the actual rank at a supercompact. Reflect the
functional relation as a single set. Its small arguments and values
then all lie in one smaller rank. -/
namespace UniversalDet.Foundations.Magidor
noncomputable section
open ZFSet Order Limit Iteration
variable {M X H Y : Z} {δ : Ord}

theorem bounded_image (m : ModelsZF M) (sc : SupercompactIn M δ)
    (hx : X ∈ rankIn M δ) (hh : H ∈ M) (u : UniqueValues H)
    (hy : Y ∈ M) (img : ∀ y ∈ Y, y ∈ rankIn M δ ∧ ∃ x ∈ X, pair x y ∈ H) :
    Y ∈ rankIn M δ := by
  obtain ⟨xm,xr⟩ := rankIn_iff.mp hx
  obtain ⟨α,ad,xa,_,_,η,_,ae,ζ,_,j,e,_,level,fix,b,hb,rfl⟩ := reflect m sc xr hh
  have s := rankIn_trans m.trans η
  have t := rankIn_trans m.trans ζ
  have hm := m.trans _ sc.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr ad)
  have low : rankIn M α ∈ rankIn M η :=
    rankIn_iff.mpr ⟨m.rank_mem hm,(rankIn_le _ _).trans_lt ae⟩
  refine rankIn_iff.mpr ⟨hy,lt_of_le_of_lt (rank_le_iff.mpr ?_) ad⟩
  intro y h
  obtain ⟨k,x,l,v⟩ := img _ h
  have xw := m.trans _ xm l
  have lt := (rank_lt_of_mem l).trans xa
  have xs := rankIn_iff.mpr ⟨xw,lt.trans ae⟩
  have c : Expressible (fun _ (r : Fin 3 → Z) =>
      ∃ z ∈ r 0, pair (r 1) z ∈ r 2) := by firstOrder
  have hv : InModel (rankIn M η) ![rankIn M α,x,b] := by
    intro i; fin_cases i; exact low; exact xs; exact hb
  have ex : ∃ z ∈ rankIn M α, pair x z ∈ b := by
    apply (c.transfer e s t _ hv).mpr
    change ∃ z ∈ j (rankIn M α), pair (j x) z ∈ j b
    rw [level,fix _ xw lt]
    exact ⟨_,k,v⟩
  obtain ⟨z,hz,w⟩ := ex
  obtain ⟨zm,zr⟩ := rankIn_iff.mp hz
  have eq := e.entry s t hb w
  rw [fix _ xw lt,fix _ zm zr] at eq
  rwa [u v eq]

theorem replacement (m : ModelsZF M) (sc : SupercompactIn M δ) :
    Replaces (rankIn M δ) := by
  intro k p v hv X hx uniq
  let W := rankIn M δ
  let T (x y : Z) := Holds W p (bindVar y (bindVar x v))
  let Y := W.sep (fun y => ∃ x ∈ X, T x y)
  let H := filterPairs (prod X W) T
  have h := m.rank_mem sc.2.1.1
  have hv' : InModel M v := fun i => (rankIn_iff.mp (hv i)).1
  have hX := (rankIn_iff.mp hx).1
  have hy : Y ∈ M := image_rank m h hX p v hv'
  have hh : H ∈ M := relation_mem m h hX p v hv'
  have u : UniqueValues H := by
    intro x y z a b
    obtain ⟨a,t⟩ := pair_filterPairs.mp a
    obtain ⟨b,t'⟩ := pair_filterPairs.mp b
    obtain ⟨xa,ya⟩ := pair_mem_prod.mp a
    exact (uniq _ xa).unique ⟨ya,t⟩ ⟨(pair_mem_prod.mp b).2,t'⟩
  refine ⟨Y,bounded_image m sc hx hh u hy ?_,fun _ => mem_sep⟩
  intro y hy'
  obtain ⟨yw,x,xh,hxy⟩ := mem_sep.mp hy'
  exact ⟨yw,x,xh,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨xh,yw⟩,hxy⟩⟩

theorem cut (m : ModelsZF M) (sc : SupercompactIn M δ) : ModelsZF (rankIn M δ) := by
  have lim := sc.2.1.limit m sc.1.le
  refine ⟨rankIn_trans m.trans δ,?_,?_,?_,?_,?_,?_,replacement m sc⟩
  · exact rankIn_iff.mpr ⟨m.empty,rank_empty.trans_lt lim.pos⟩
  · intro x hx y hy
    obtain ⟨a,b⟩ := rankIn_iff.mp hx
    obtain ⟨c,d⟩ := rankIn_iff.mp hy
    refine rankIn_iff.mpr ⟨m.pair x a y c,?_⟩
    rw [rank_pair]
    exact max_lt (lim.succ_lt b) (lim.succ_lt d)
  · intro x hx
    obtain ⟨a,b⟩ := rankIn_iff.mp hx
    exact rankIn_iff.mpr ⟨m.union x a,(rank_sUnion_le x).trans_lt b⟩
  · intro x hx
    obtain ⟨a,b⟩ := rankIn_iff.mp hx
    have h : x.powerset ∩ rankIn M δ = x.powerset ∩ M := by
      ext y
      simp only [mem_inter,mem_powerset,rankIn_iff]
      exact ⟨fun k => ⟨k.1,k.2.1⟩,fun k => ⟨k.1,k.2,(rank_mono k.1).trans_lt b⟩⟩
    rw [h]
    refine rankIn_iff.mpr ⟨m.power x a,?_⟩
    have sub : x.powerset ∩ M ⊆ x.powerset := fun _ k => (mem_inter.mp k).1
    exact (rank_mono sub).trans_lt ((rank_powerset x).trans_lt (lim.succ_lt b))
  · rw [← omegaZ_eq]
    exact rankIn_iff.mpr ⟨m.omega_mem,(Ordinal.rank_toZFSet _).trans_lt sc.1⟩
  · intro n p v hv x hx
    obtain ⟨a,b⟩ := rankIn_iff.mp hx
    exact rankIn_iff.mpr ⟨sep_rank m (m.rank_mem sc.2.1.1) a p v
      (fun i => (rankIn_iff.mp (hv i)).1),(rank_mono sep_subset).trans_lt b⟩

theorem zfc (m : ModelsZFC M) (sc : SupercompactIn M δ) : ModelsZFC (rankIn M δ) := by
  have w := cut m.1 sc
  refine ⟨w,?_⟩
  intro a ha ne
  obtain ⟨f,hf,u,p⟩ := m.2 _ (rankIn_iff.mp ha).1 ne
  have r := rank_prod_lt (sc.2.1.limit m.1 sc.1.le) (rankIn_iff.mp ha).2
    (rankIn_iff.mp (w.union _ ha)).2
  exact ⟨_,rankIn_iff.mpr ⟨hf,(rank_mono u.1).trans_lt r⟩,u,p⟩

end
end UniversalDet.Foundations.Magidor
