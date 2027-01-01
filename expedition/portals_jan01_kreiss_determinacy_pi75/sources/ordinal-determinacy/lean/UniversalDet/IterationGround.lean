import UniversalDet.GraphTools
import UniversalDet.IterationSupport

/-! Derive the closure needed by the direct-limit construction from
ordinary first-order separation in a transitive ZF carrier. -/

namespace UniversalDet
open ZFSet Iteration
noncomputable section
variable {W X Y R S B : Z}

theorem Iteration.cut_eq_rankIn (W : Z) (β : Ord) : cut W β = rankIn W β := by
  ext x
  rw [mem_cut,rankIn,mem_inter,mem_vonNeumann,and_comm]

theorem ModelsZF.difference (m : ModelsZF W) (hX : X ∈ W) (hY : Y ∈ W) :
    X \ Y ∈ W := by
  apply m.chooseSubset hX (fun _ h => (mem_sdiff.mp h).1)
    (fun _ : Fin 1 => Y) (fun _ => hY) (.neg (.mem none (some 0)))
  intro z hz
  rw [mem_sdiff,and_iff_right hz]
  exact Iff.rfl

theorem Iteration.pairSep_eq (X Y : Z) (r : Z → Z → Prop) :
    pairSep r X Y = filterPairs (prod X Y) r := by
  ext e
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl,hxy⟩ := mem_pairSep.mp h
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,hy⟩,hxy⟩
  · intro h
    obtain ⟨ht,x,y,rfl,hxy⟩ := mem_sep.mp h
    obtain ⟨hx,hy⟩ := pair_mem_prod.mp ht
    exact pair_mem_sep.mpr ⟨hx,hy,hxy⟩

theorem ModelsZF.ltGraph_mem (m : ModelsZF W) (hX : X ∈ W) : ltGraph X ∈ W := by
  rw [ltGraph,pairSep_eq]
  exact m.filter (m.product hX hX) _ (fun _ : Fin 1 => X) (fun _ => hX)
    (.mem (some none) none) (fun _ _ _ _ _ _ => Iff.rfl)

theorem ModelsZF.incidence_mem (m : ModelsZF W) (hX : X ∈ W) (hY : Y ∈ W) :
    incidence X Y ∈ W := by
  rw [incidence,pairSep_eq]
  exact m.filter (m.product hX hY) _ (fun _ : Fin 1 => X) (fun _ => hX)
    (.mem none (some none)) (fun _ _ _ _ _ _ => Iff.rfl)

theorem ModelsZF.firstGraph_mem (m : ModelsZF W) (hX : X ∈ W) (hY : Y ∈ W) :
    firstGraph X Y ∈ W := by
  rw [firstGraph,pairSep_eq]
  let v := fun _ : Fin 1 => Y
  apply m.filter (m.product (m.product hX hY) hX) _ v (fun _ => hY)
    (.under (some (some (some 0))) (.ordered (some none) none (some (some none))))
  intro z hz x _ t _
  let a := bindVar x (bindVar z (bindVar t v))
  unfold Holds
  rw [Form.sat_under m.trans _ a (some (some (some 0))) _ hY]
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  exact Form.sat_ordered m.trans _ (bindVar y a) (some none) none (some (some none)) hz

theorem ModelsZF.compose_mem (m : ModelsZF W) (hX : X ∈ W) (hB : B ∈ W)
    (hY : Y ∈ W) (hR : R ∈ W) (hS : S ∈ W) :
    Iteration.compose X B Y R S ∈ W := by
  rw [Iteration.compose,pairSep_eq]
  let v : Fin 3 → Z := ![B,R,S]
  have hv : InModel W v := by
    intro i
    fin_cases i
    · exact hB
    · exact hR
    · exact hS
  let tag := fun i : Fin 3 => some (some (some i))
  apply m.filter (m.product hX hY) _ v hv (.under (tag 0)
    (.conj (.link (some (some none)) none (some (tag 1)))
      (.link none (some none) (some (tag 2)))))
  intro x _ y _ t _
  let a := bindVar y (bindVar x (bindVar t v))
  unfold Holds
  rw [Form.sat_under m.trans _ a (tag 0) _ hB]
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  rw [Form.sat]
  exact and_congr
    (Form.sat_link m.trans _ (bindVar b a) (some (some none)) none (some (tag 1)) hR)
    (Form.sat_link m.trans _ (bindVar b a) none (some none) (some (tag 2)) hS)

theorem ModelsZF.rudimentary (m : ModelsZF W) : Rudimentary W where
  trans := m.trans
  union := m.union
  product _ hx _ hy := m.product hx hy
  diff _ hx _ hy := m.difference hx hy
  lt _ hx := m.ltGraph_mem hx
  inc _ hx _ hy := m.incidence_mem hx hy
  fst _ hx _ hy := m.firstGraph_mem hx hy
  comp _ hx _ hb _ hy _ hr _ hs := m.compose_mem hx hb hy hr hs

end
end UniversalDet
