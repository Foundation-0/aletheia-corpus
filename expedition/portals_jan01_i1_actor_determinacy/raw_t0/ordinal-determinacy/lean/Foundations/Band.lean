import Foundations.FreeFactor

/-! Decompose the Lévy collapse at an arbitrary column. A nontrivial
column in the remaining interval supplies incompatible extensions. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Forcing Iteration
variable {M G p q x y : Z} {α β δ : Ord}

def band (α δ : Ord) := (levy δ).sep fun p => ∀ z ∈ p, z ∉ ambient α.toZFSet

theorem band_mem (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (ha : α.toZFSet ∈ M) :
    band α δ ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 1) → Z) =>
    ∀ z ∈ v none, z ∉ v (some 0)) := by firstOrder
  exact c.sep m (levy_in m hd) (fun _ => ambient α.toZFSet)
    (fun _ => m.product (m.product m.omega_mem ha) ha)

theorem band_top (α δ : Ord) : IsTop (band α δ) (reverse (band α δ)) ∅ := by
  have h : (∅ : Z) ∈ band α δ :=
    mem_sep.mpr ⟨(Collapse.top δ).1,fun _ k => False.elim (notMem_empty _ k)⟩
  exact ⟨h,fun _ k => reverse_mem.mpr ⟨k,h,fun _ z => (notMem_empty _ z).elim⟩⟩

theorem band_split (le : α ≤ δ) : Split (levy δ) (levy α) (band α δ) := by
  refine ⟨levy_mono le,sep_subset,fun _ hp _ hq z k h =>
    (mem_sep.mp hq).2 _ h (levy_bound (levy_mem.mp hp) k),?_,?_⟩
  · intro p hp q hq
    have k := levy_mem.mp (levy_mono le hp)
    have h := levy_mem.mp (mem_sep.mp hq).1
    have cross {i x y : Z} (px : pair i x ∈ p) (qy : pair i y ∈ q) : False := by
      obtain ⟨n,_,c,_,z,hz,e⟩ := h.2.2 _ qy
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      have hnc := (pair_mem_prod.mp (levy_bound (levy_mem.mp hp) px)).1
      exact (mem_sep.mp hq).2 _ qy (pair_mem_prod.mpr
        ⟨hnc,(isOrdinal_toZFSet α).mem_trans hz (pair_mem_prod.mp hnc).2⟩)
    refine levy_mem.mpr ⟨finite_union k.1 h.1,?_,fun _ z =>
      (mem_union.mp z).elim (k.2.2 _) (h.2.2 _)⟩
    intro i x y a b
    rcases mem_union.mp a with u|u <;> rcases mem_union.mp b with v|v
    · exact k.2.1 u v
    · exact (cross u v).elim
    · exact (cross v u).elim
    · exact h.2.1 u v
  intro p hp
  let X := ambient α.toZFSet
  let b := p.sep (fun z => z ∉ X)
  have pb : b ⊆ p := sep_subset
  have a : p ∩ X ∈ levy α :=
    restrict_columns hp (fun _ h => (mem_inter.mp h).1) (fun _ h => (mem_inter.mp h).2)
  have c : b ∈ band α δ := mem_sep.mpr
    ⟨restrict_columns hp pb (fun _ h => levy_bound (levy_mem.mp hp) (pb h)),
      fun _ k => (mem_sep.mp k).2⟩
  refine ⟨_,a,b,c,?_⟩
  ext z
  simp only [mem_union,mem_inter,b,mem_sep]
  exact ⟨fun h => (em (z ∈ X)).imp (fun k => ⟨h,k⟩) (fun k => ⟨h,k⟩),
    fun h => h.elim And.left And.left⟩

theorem fresh_row (hp : p ∈ band α δ) (lo : α ≤ β) (hi : β < δ) :
    ∃ n : ℕ, ∀ y ∈ β.toZFSet, insert (cell n β.toZFSet y) p ∈ band α δ := by
  obtain ⟨h,out⟩ := mem_sep.mp hp
  have k := levy_mem.mp h
  obtain ⟨n,f⟩ := finite_bound k.1
  have fresh (x : Z) (hx : cell n β.toZFSet x ∈ p) : False := by
    have l := f _ hx
    rw [parse_cell] at l
    exact (lt_irrefl n) l
  refine ⟨n,?_⟩
  intro y hy
  let z := cell n β.toZFSet y
  have eq : insert z p = ({z} : Z) ∪ p := insert_eq _ _
  rw [eq]
  refine mem_sep.mpr ⟨levy_mem.mpr ⟨finite_union ⟨[z],by simp⟩ k.1,?_,?_⟩,?_⟩
  · intro a b c u v
    rcases mem_union.mp u with u|u <;> rcases mem_union.mp v with v|v
    · exact (pair_inj.mp ((mem_singleton.mp u).trans (mem_singleton.mp v).symm)).2
    · have e := (pair_inj.mp (mem_singleton.mp u)).1
      rw [e] at v
      exact (fresh _ v).elim
    · have e := (pair_inj.mp (mem_singleton.mp v)).1
      rw [e] at u
      exact (fresh _ u).elim
    · exact k.2.1 u v
  · intro a ha
    rcases mem_union.mp ha with u|u
    · exact ⟨_,natZ_in_omega n,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,y,hy,mem_singleton.mp u⟩
    exact k.2.2 _ u
  intro a ha
  rcases mem_union.mp ha with u|u
  · rw [mem_singleton.mp u]
    intro bad
    exact lo.not_gt (Ordinal.toZFSet_mem_toZFSet_iff.mp
      (pair_mem_prod.mp (pair_mem_prod.mp bad).1).2)
  exact out _ u

theorem band_atomless (big : Ordinal.omega0 < α) (lt : α < δ) :
    Atomless (band α δ) := by
  intro p hp
  obtain ⟨n,h⟩ := fresh_row hp le_rfl lt
  have low (i : ℕ) : natZ i ∈ α.toZFSet :=
    (isOrdinal_toZFSet α).mem_trans (natZ_in_omega i) (Ordinal.toZFSet_mem_toZFSet_iff.mpr big)
  refine ⟨_,h _ (low 0),_,h _ (low 1),fun _ z => mem_insert_iff.mpr (.inr z),
    fun _ z => mem_insert_iff.mpr (.inr z),?_⟩
  rintro ⟨r,hr,a,b⟩
  have u := (levy_mem.mp (mem_sep.mp hr).1).2.1
  exact Nat.zero_ne_one (natZ_inj.mp (u (a (mem_insert _ _)) (b (mem_insert _ _))))

theorem make_full (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (gen : LevyGeneric M δ G) :
    FullCollapse M δ (extension M G) := by
  refine ⟨(levy_order m hd).ground gen,G,?_,_,(valuation_iff m.trans).mpr (eval_extension M G)⟩
  refine ⟨gen.nonempty,fun _ h => levy_mem.mp (gen.cond _ h),
    fun _ hp _ hq le => up gen hp (levy_mem.mpr hq) le,fun _ hp _ hq => together gen hp hq,?_⟩
  intro D hD dense
  exact revMeet m (levy_in m hd) gen hD (fun _ k => levy_mem.mpr (dense.1 _ k))
    (fun _ h => dense.2.1 _ (levy_mem.mp (gen.cond _ h)))

end
end UniversalDet.Foundations
