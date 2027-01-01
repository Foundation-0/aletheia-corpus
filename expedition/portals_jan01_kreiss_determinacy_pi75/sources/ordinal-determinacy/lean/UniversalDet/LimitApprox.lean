import UniversalDet.LimitSeries

/-!
# First-order transfer of the earlier approximation tests

Both world arguments are set parameters in a higher transitive universe.
The smaller world need not have choice. Smallness uses exactly an internal
surjection from an internal rank, and no ambient smallness test.
-/
namespace UniversalDet.Limit.Test
noncomputable section
open ZFSet
variable {α : Type} {J W : Z} {d : Ord}

def Size (J d A : Z) : Prop :=
  ∃ i ∈ d, ∃ B ∈ J, Hierarchy.Value J i B ∧ ∃ t ∈ J, Approx.Surjects B A t

def Check (W J d : Z) : Prop :=
  ∀ A ∈ W, (∀ y ∈ A, y ∈ J) →
    (∀ σ ∈ J, Size J d σ → ∃ z ∈ J,
      (∀ y ∈ z, y ∈ A ∧ y ∈ σ) ∧ (∀ y ∈ A, y ∈ σ → y ∈ z)) → A ∈ J

theorem size_iff (m : ModelsZF J) (hd : d.toZFSet ∈ J) (A : Z) :
    Size J d.toZFSet A ↔ Approx.SmallIn J d A := by
  constructor
  · rintro ⟨i,hi,B,hB,hv,t,ht,onto⟩
    obtain ⟨β,hβ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    obtain rfl := Hierarchy.value_eq m.trans hB hv
    exact ⟨β,hβ,t,ht,onto⟩
  · rintro ⟨β,hβ,t,ht,onto⟩
    have hi := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ
    have h := Hierarchy.built m (m.trans _ hd hi)
    exact ⟨_,hi,_,h.1,h.2,t,ht,onto⟩

theorem check_iff (m : ModelsZF J) (hd : d.toZFSet ∈ J) :
    Check W J d.toZFSet ↔ Approx.Property W J d := by
  constructor
  · intro h A hA sub test
    apply h _ hA (fun _ hy => sub hy)
    intro σ hσ s
    exact ⟨_,test σ hσ ((size_iff m hd σ).mp s),fun _ hy => mem_inter.mp hy,
      fun _ hy hz => mem_inter.mpr ⟨hy,hz⟩⟩
  · intro h A hA sub test
    apply h _ hA (fun _ hy => sub _ hy)
    intro σ hσ s
    obtain ⟨z,hz,f,g⟩ := test σ hσ ((size_iff m hd σ).mpr s)
    have he : z = A ∩ σ := by
      ext y
      rw [mem_inter]
      exact ⟨f y,fun hy => g y hy.1 hy.2⟩
    exact he ▸ hz

theorem code_row (j g i x : α) :
    Expressible (fun _ v => Hierarchy.Row (v j) (v g) (v i) (v x)) := by
  unfold Hierarchy.Row
  firstOrder

theorem code_history (j g i : α) :
    Expressible (fun _ v => Hierarchy.History (v j) (v g) (v i)) := by
  unfold Hierarchy.History
  apply Expressible.boundedAll
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · apply code_row
  · firstOrder

theorem code_value (j i x : α) :
    Expressible (fun _ v => Hierarchy.Value (v j) (v i) (v x)) := by
  unfold Hierarchy.Value
  apply Expressible.bounded
  apply Expressible.conj
  · apply code_history
  · apply code_row

theorem code_size (j d a : α) :
    Expressible (fun _ v => Size (v j) (v d) (v a)) := by
  unfold Size Approx.Surjects
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj
  · apply code_value
  · firstOrder

theorem code_check (w j d : α) :
    Expressible (fun _ v => Check (v w) (v j) (v d)) := by
  unfold Check
  apply Expressible.boundedAll
  apply Expressible.impl
  · firstOrder
  apply Expressible.impl
  · apply Expressible.boundedAll
    apply Expressible.impl
    · apply code_size
    · firstOrder
  · firstOrder

theorem transfer {M N : Z} {S : Z → Prop} {π : Z → Z} {δ : Ord}
    (e : Elementary S M N π) (m : M.IsTransitive) (n : N.IsTransitive)
    (hw : W ∈ M) (hj : J ∈ M) (hd : d.toZFSet ∈ M) (eq : π d.toZFSet = δ.toZFSet)
    (jm : ModelsZF J) (jn : ModelsZF (π J))
    (jd : d.toZFSet ∈ J) :
    Approx.Property W J d ↔ Approx.Property (π W) (π J) δ := by
  have jδ : δ.toZFSet ∈ π J := eq ▸ (e.mem hd hj).mp jd
  let v : Fin 3 → Z := ![W,J,d.toZFSet]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact hw
    · exact hj
    · exact hd
  have he : Check W J d.toZFSet ↔ Check (π W) (π J) (π d.toZFSet) :=
    (code_check (0 : Fin 3) 1 2).transfer e m n v hv
  rw [eq,check_iff jm jd,check_iff jn jδ] at he
  exact he

end
end UniversalDet.Limit.Test
