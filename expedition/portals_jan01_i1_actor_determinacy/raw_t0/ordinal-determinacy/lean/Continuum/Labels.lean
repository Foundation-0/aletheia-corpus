import Continuum.InternalOrder
namespace CanonicalContinuum.Tag
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M N V I R X S K J H G F T W B D Y E U A C p q r i j k x y z a b c : Z}

def mTag : Z := ∅
def aTag : Z := {mTag}
def eTag : Z := {aTag}
def mark (i : Z) := pair mTag i
def atom (x : Z) := pair aTag x
def tip (x i : Z) := pair eTag (pair x i)

theorem ma : mTag ≠ aTag := by
  intro h
  have v : mTag ∈ aTag := mem_singleton.mpr rfl
  rw [← h] at v
  exact mem_irrefl _ v

theorem me : mTag ≠ eTag := by
  intro h
  have v : aTag ∈ eTag := mem_singleton.mpr rfl
  rw [← h] at v
  exact notMem_empty _ v

theorem ae : aTag ≠ eTag := by
  intro h
  have v : aTag ∈ eTag := mem_singleton.mpr rfl
  rw [← h] at v
  exact mem_irrefl _ v

@[simp] theorem mark_eq : mark i = mark j ↔ i = j := pair_inj.trans (and_iff_right rfl)
@[simp] theorem atom_eq : atom x = atom y ↔ x = y := pair_inj.trans (and_iff_right rfl)
@[simp] theorem tip_eq : tip x i = tip y j ↔ x = y ∧ i = j :=
  pair_inj.trans ((and_iff_right rfl).trans pair_inj)
@[simp] theorem mark_atom : mark i ≠ atom x := fun h => ma (pair_inj.mp h).1
@[simp] theorem mark_tip : mark i ≠ tip x j := fun h => me (pair_inj.mp h).1
@[simp] theorem atom_tip : atom x ≠ tip y j := fun h => ae (pair_inj.mp h).1
@[simp] theorem atom_mark : atom x ≠ mark i := Ne.symm mark_atom
@[simp] theorem tip_mark : tip x j ≠ mark i := Ne.symm mark_tip
@[simp] theorem tip_atom : tip x j ≠ atom y := Ne.symm atom_tip

def incidences (D Y : Z) := filterPairs (prod Y D) fun x i => i ∈ x
def nodes (D Y : Z) :=
  (prod {mTag} D ∪ prod {aTag} Y) ∪ prod {eTag} (incidences D Y)

theorem mark_in (h : i ∈ D) : mark i ∈ nodes D Y :=
  mem_union.mpr (.inl (mem_union.mpr (.inl (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,h⟩))))

theorem atom_in (h : x ∈ Y) : atom x ∈ nodes D Y :=
  mem_union.mpr (.inl (mem_union.mpr (.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,h⟩))))

theorem tip_in (h : x ∈ Y) (v : i ∈ D) (l : i ∈ x) : tip x i ∈ nodes D Y :=
  mem_union.mpr (.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,v⟩,l⟩⟩))

theorem node_cases (h : p ∈ nodes D Y) :
    (∃ i ∈ D, p = mark i) ∨ (∃ x ∈ Y, p = atom x) ∨ (∃ x ∈ Y, ∃ i ∈ D, i ∈ x ∧ p = tip x i) := by
  rcases mem_union.mp h with g|g
  · rcases mem_union.mp g with v|v
    · obtain ⟨_,k,i,hi,rfl⟩ := mem_prod.mp v
      rw [mem_singleton.mp k]
      exact .inl ⟨i,hi,rfl⟩
    obtain ⟨_,k,x,hx,rfl⟩ := mem_prod.mp v
    rw [mem_singleton.mp k]
    exact .inr (.inl ⟨x,hx,rfl⟩)
  obtain ⟨_,k,z,hz,rfl⟩ := mem_prod.mp g
  rw [mem_singleton.mp k]
  have v : z ∈ prod Y D := (show incidences D Y ⊆ prod Y D by unfold incidences filterPairs; exact sep_subset) hz
  obtain ⟨x,hx,i,hi,rfl⟩ := mem_prod.mp v
  exact .inr (.inr ⟨x,hx,i,hi,(pair_filterPairs.mp hz).2,rfl⟩)

theorem incidence_mem (m : ModelsZF M) (h : D ∈ M) (k : Y ∈ M) : incidences D Y ∈ M :=
  m.filter (m.product k h) _ (fun _ : Fin 1 => D) (fun _ => h)
    (.mem none (some none)) (fun _ _ _ _ _ _ => Iff.rfl)

theorem nodes_mem (m : ModelsZF M) (h : D ∈ M) (k : Y ∈ M) : nodes D Y ∈ M := by
  have a : aTag ∈ M := m.sing m.empty
  have e : eTag ∈ M := m.sing a
  exact m.un (m.un (m.product a h) (m.product e k))
    (m.product (m.sing e) (incidence_mem m h k))

def strict (D Y p q : Z) :=
  (∃ i ∈ D, ∃ j ∈ D, p = mark i ∧ q = mark j ∧ i ∈ j) ∨
  (∃ i ∈ D, ∃ x ∈ Y, ∃ j ∈ D, p = mark i ∧ q = tip x j ∧ (i = j ∨ i ∈ j)) ∨
  (∃ x ∈ Y, ∃ j ∈ D, p = atom x ∧ q = tip x j)

def labels (D Y : Z) :=
  filterPairs (prod (nodes D Y) (nodes D Y)) fun p q => p = q ∨ strict D Y p q

theorem labels_iff : relates (labels D Y) p q ↔
    (p ∈ nodes D Y ∧ q ∈ nodes D Y) ∧ (p = q ∨ strict D Y p q) := by
  rw [relates,labels,pair_filterPairs,pair_mem_prod]

end
end CanonicalContinuum.Tag
