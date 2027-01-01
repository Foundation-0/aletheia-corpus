import UniversalDet.CompanionReduction

/-! Countable domains, products, finite positions, and subsets. We use
the tower criterion to recover internal countability from pointwise
images. This avoids relying on external countability of actual sets. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {D W X Y a U : Z}

structure Pointwise (W X : Z) : Prop where
  mem : X ∈ W
  covers : ∀ j : Image W, j.map X ⊆ imageSupport j.map X

theorem pointwise (m : ModelsZF W) (h : X ∈ CountableIn W U) : Pointwise W X :=
  ⟨(countable_parts h).1,fun j => by rw [countable_image m j h]⟩

theorem pointwise_nat (m : ModelsZF W) : Pointwise W omegaZ := by
  refine ⟨m.omega_mem,?_⟩
  intro j n hn
  rw [j.omega] at hn
  obtain ⟨k,rfl⟩ := omegaZ_cases hn
  exact mem_range.mpr ⟨⟨_,natZ_in_omega k⟩,j.nat k⟩

theorem Pointwise.small (h : Pointwise W X) (m : ModelsZF W) (cnt : (W : Set Z).Countable)
    (high : Towers W) : X ∈ CountableIn W X := by
  obtain ⟨δ,lt,⟨r⟩⟩ := high _ (m.rankOrdinal h.mem)
  obtain ⟨k⟩ := r.system.some_index cnt
  let j := r.images k
  apply (j.elem.mem h.mem (countable_in m h.mem)).mpr
  have e : j.map X = imageSupport j.map X := by
    ext z
    refine ⟨fun hz => h.covers j hz,?_⟩
    intro hz
    obtain ⟨x,rfl⟩ := mem_range.mp hz
    exact (j.elem.mem (m.trans _ h.mem x.property) h.mem).mp x.property
  rw [e]
  exact r.domain _ h.mem lt k

theorem Pointwise.subset (h : Pointwise W X) (m : ModelsZF W)
    (hy : Y ∈ W) (sub : Y ⊆ X) : Pointwise W Y := by
  refine ⟨hy,?_⟩
  intro j z hz
  have code : Expressible (fun _ (v : Fin 2 → Z) => ∀ y ∈ v 0, y ∈ v 1) := by firstOrder
  have hv : InModel W ![Y,X] := by intro i;fin_cases i;exact hy;exact h.mem
  have inc : j.map Y ⊆ j.map X :=
    fun _ k => (code.transfer j.elem m.trans j.trans _ hv).mp (fun _ t => sub t) _ k
  obtain ⟨y,rfl⟩ := mem_range.mp (h.covers j (inc hz))
  exact mem_range.mpr ⟨⟨_,(j.elem.mem (m.trans _ h.mem y.property) hy).mpr hz⟩,rfl⟩

theorem Pointwise.prod (h : Pointwise W X) (m : ModelsZF W) (k : Pointwise W Y) :
    Pointwise W (ZFSet.prod X Y) := by
  have b := m.product h.mem k.mem
  refine ⟨b,?_⟩
  intro j z hz
  have code : Expressible (fun _ (v : Fin 3 → Z) =>
      ∀ u ∈ v 0, ∃ x ∈ v 1, ∃ y ∈ v 2, u = pair x y) := by firstOrder
  have hv : InModel W ![ZFSet.prod X Y,X,Y] :=
    by intro i;fin_cases i;exact b;exact h.mem;exact k.mem
  have old : ∀ u ∈ ZFSet.prod X Y, ∃ x ∈ X, ∃ y ∈ Y, u = pair x y :=
    fun _ t => mem_prod.mp t
  obtain ⟨x,hx,y,hy,rfl⟩ := (code.transfer j.elem m.trans j.trans _ hv).mp old z hz
  obtain ⟨p,rfl⟩ := mem_range.mp (h.covers j hx)
  obtain ⟨q,rfl⟩ := mem_range.mp (k.covers j hy)
  exact seed_pair_mem m j h.mem k.mem p.property q.property

theorem Pointwise.positions (h : Pointwise W X) (m : ModelsZF W) :
    Pointwise W (Positions W X) := by
  have b := positions_in m h.mem
  refine ⟨b,?_⟩
  intro j z hz
  have code : Expressible (fun _ (v : Fin 3 → Z) =>
      ∀ p ∈ v 0, ∃ i ∈ v 1, IsFunc i (v 2) p) := by firstOrder
  have hv : InModel W ![Positions W X,omegaZ,X] :=
    by intro i;fin_cases i;exact b;exact m.omega_mem;exact h.mem
  have old : ∀ p ∈ Positions W X, ∃ i ∈ omegaZ, IsFunc i X p :=
    fun _ t => (mem_sep.mp t).2
  obtain ⟨i,hi,fn⟩ := (code.transfer j.elem m.trans j.trans _ hv).mp old z hz
  change i ∈ j.map omegaZ at hi
  rw [j.omega] at hi
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  obtain ⟨l,e⟩ := seed_pos m h.mem j (widen (h.covers j) fn)
  exact mem_range.mpr ⟨⟨_,position m h.mem l⟩,e⟩

theorem Pointwise.old_set (h : Pointwise W X) (m : ModelsZF W)
    (cnt : (W : Set Z).Countable) (high : Towers W) (d : ModelsZF D)
    (sub : D ⊆ W) (old : OldPlays D W) (hx : X ∈ D) (ha : a ∈ W) (inc : a ⊆ X) :
    a ∈ D := by
  have k := (h.subset m ha inc).small m cnt high
  have t : a ∈ CountableIn W X :=
    mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr inc,ha⟩,(mem_sep.mp k).2⟩
  rw [same_countable d sub old hx] at t
  exact (countable_parts t).1

theorem positions_eq (m : ModelsZF W) (d : ModelsZF D) (hx : X ∈ D) (hw : X ∈ W) :
    Positions W X = Positions D X := by
  ext p
  constructor
  · intro h
    obtain ⟨l,rfl⟩ := as_list h
    exact position d hx l
  intro h
  obtain ⟨l,rfl⟩ := as_list h
  exact position m hw l

end
end UniversalDet.Companion
