import UniversalDet.Express
import UniversalDet.Diagonal

/-! Coding finite histories by their set graphs. -/
namespace UniversalDet
noncomputable section
open ZFSet

variable {X W : Z}

theorem natZ_lt {i n : ℕ} : natZ i ∈ natZ n ↔ i < n :=
  Ordinal.toZFSet_mem_toZFSet_iff.trans Nat.cast_lt

theorem natZ_cases {n : ℕ} {i : Z} (hi : i ∈ natZ n) :
    ∃ k < n, natZ k = i := by
  obtain ⟨k,rfl⟩ := omegaZ_cases
    ((ZFSet.isOrdinal_toZFSet Ordinal.omega0).mem_trans hi (natZ_in_omega n))
  exact ⟨_,natZ_lt.mp hi,rfl⟩

theorem natZ_mem (m : ModelsZF W) (n : ℕ) : natZ n ∈ W := by
  induction n with
  | zero =>
    simpa [natZ] using m.empty
  | succ n ih =>
    have h : ({natZ n} : Z) ∈ W := by simpa only [pair_eq_singleton] using m.pair _ ih _ ih
    have eq : natZ (n+1) = ({natZ n} : Z) ∪ natZ n := by
      unfold natZ
      rw [Nat.cast_add,Nat.cast_one,Ordinal.toZFSet_add_one,ZFSet.insert_eq]
    rw [eq]
    exact m.un h ih

theorem posZ_mem_iff (l : List (Letter X)) (z : Z) :
    z ∈ posZ l ↔ ∃ (i : ℕ) (hi : i < l.length), z = pair (natZ i) l[i].val := by
  unfold posZ listZ
  rw [mem_range]
  constructor
  · rintro ⟨⟨i,hi⟩,e⟩
    have h : i < l.length := by simpa using hi
    exact ⟨i,h,by simpa only [List.get_eq_getElem, List.getElem_map] using e.symm⟩
  · rintro ⟨i,h,rfl⟩
    refine ⟨⟨i, by simpa using h⟩,?_⟩
    simp

theorem posZ_at (l : List (Letter X)) (i : ℕ) (hi : i < l.length) :
    pair (natZ i) l[i].val ∈ posZ l :=
  (posZ_mem_iff l _).mpr ⟨i,hi,rfl⟩

theorem posZ_iff (l : List (Letter X)) (i : ℕ) (y : Z) :
    pair (natZ i) y ∈ posZ l ↔ ∃ hi : i < l.length, y = l[i].val := by
  simp [posZ_mem_iff, natZ_inj]

theorem posZ_isFunc (l : List (Letter X)) : IsFunc (natZ l.length) X (posZ l) := by
  constructor
  · intro z h
    obtain ⟨i,hi,rfl⟩ := (posZ_mem_iff l z).mp h
    exact pair_mem_prod.mpr ⟨natZ_lt.mpr hi, l[i].property⟩
  · intro k hk
    obtain ⟨i,h,rfl⟩ := natZ_cases hk
    refine ⟨l[i].val,posZ_at _ _ h,?_⟩
    intro y hy
    obtain ⟨_,e⟩ := (posZ_iff _ _ _).mp hy
    exact e

theorem posZ_onto {n : ℕ} {p : Z} (h : IsFunc (natZ n) X p) :
    ∃ l : List (Letter X), l.length = n ∧ posZ l = p := by
  have pick (i : Fin n) : ∃ x : Letter X, pair (natZ i.val) x.val ∈ p := by
    obtain ⟨x,hx,_⟩ := h.2 _ (natZ_lt.mpr i.isLt)
    exact ⟨⟨x,(pair_mem_prod.mp (h.1 hx)).2⟩,hx⟩
  let f : Fin n → Letter X := fun i => (pick i).choose
  let l := List.ofFn f
  have len : l.length = n := List.length_ofFn
  have entry (i : ℕ) (hi : i < l.length) : pair (natZ i) l[i].val ∈ p := by
    have hn : i < n := hi.trans_eq len
    simpa only [l,List.getElem_ofFn] using
      (show pair (natZ i) (f ⟨i,hn⟩).val ∈ p from (pick ⟨i,hn⟩).choose_spec)
  refine ⟨l,len,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := (posZ_mem_iff l z).mp hz
    exact entry i hi
  · intro hz
    obtain ⟨k,hk,x,_,rfl⟩ := mem_prod.mp (h.1 hz)
    obtain ⟨i,hi,rfl⟩ := natZ_cases hk
    have hl := hi.trans_eq len.symm
    exact (posZ_iff l i x).mpr ⟨hl,(h.2 _ hk).unique hz (entry _ hl)⟩

theorem posZ_injective : Function.Injective (posZ (X := X)) := by
  intro l r he
  apply List.ext_getElem
  · have le (a b : List (Letter X)) (h : posZ a = posZ b) : a.length ≤ b.length := by
      by_contra! lt
      have atb := posZ_at a b.length lt
      rw [h,posZ_iff] at atb
      exact (lt_irrefl _) atb.choose
    exact le_antisymm (le l r he) (le r l he.symm)
  · intro i hi hj
    have e := posZ_at l i hi
    rw [he,posZ_iff] at e
    obtain ⟨_,h⟩ := e
    exact Subtype.ext h

theorem posZ_internal (m : ModelsZF W) (hX : X ∈ W) (s : List (Letter X)) :
    posZ s ∈ W := by
  induction s using List.reverseRecOn with
  | nil =>
    have eq : posZ ([] : List (Letter X)) = ∅ := by
      ext z
      simp [posZ_mem_iff]
    rw [eq]
    exact m.empty
  | append_singleton l a ih =>
    let b := pair (natZ l.length) a.val
    have hb : b ∈ W := m.ordered (natZ_mem m _) (m.trans _ hX a.property)
    have eq : posZ (l ++ [a]) = posZ l ∪ ({b} : Z) := by
      ext z
      rw [posZ_mem_iff,mem_union,mem_singleton,posZ_mem_iff]
      constructor
      · rintro ⟨i,hi,rfl⟩
        by_cases h : i < l.length
        · exact .inl ⟨i,h,by rw [List.getElem_append_left h]⟩
        · have hi' : i = l.length := by simp at hi; omega
          subst i
          right
          simp [b]
      · rintro (⟨i,hi,rfl⟩|rfl)
        · exact ⟨i,by simp; omega,by rw [List.getElem_append_left hi]⟩
        · exact ⟨l.length,by simp,by simp [b]⟩
    rw [eq]
    exact m.un ih (by simpa only [pair_eq_singleton] using m.pair _ hb _ hb)

theorem strategyZ_at (s : Strategy (Letter X)) (l : List (Letter X)) (a : Z) :
    pair (posZ l) a ∈ strategyZ s ↔ (s l).val = a := by
  simp [strategyZ, posZ_injective.eq_iff]

end
end UniversalDet
