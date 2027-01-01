import Expanded.Named.Definitions

/-! The sequence of tests cannot be an unrestricted additional parameter.
Intersect a definable family with the positive answer at a single index. -/
namespace UniversalDet.Expanded.Named
noncomputable section
open ZFSet Forcing Iteration TA Comparison.Hull MitchellChoice
variable {D M W I B U A i : Z} {κ : Ord}

theorem reparam {α : Type} [Fintype α] {v : α → Z} (hv : InModel D v)
    (W : Z) (φ : Form (Option α)) :
    ∃ n : ℕ, ∃ ψ : Form (Option (Fin n)), ∃ t : Fin n → Z, InModel D t ∧
      ∀ X, Holds W ψ (bindVar X t) ↔ Holds W φ (bindVar X v) := by
  let e := Fintype.equivFin α
  refine ⟨_,rename (Option.map e) φ,v ∘ e.symm,fun _ => hv _,?_⟩
  intro X
  unfold Holds
  rw [sat_rename,bind_comp,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]

def yes (A i B : Z) := B.sep fun U => ∃ X ∈ U, pair i X ∈ A

theorem yes_mem (m : ModelsZF W) (hb : B ∈ W) (ha : A ∈ W) (hi : i ∈ W) :
    yes A i B ∈ W := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ X ∈ v none, pair (v (some 0)) X ∈ v (some 1)) := by firstOrder
  exact e.sep m hb ![i,A] (by intro j; fin_cases j; exact hi; exact ha)

theorem yes_defined (m : ModelsZF W) (d : Defines D W B) (ha : A ∈ W)
    (hi : i ∈ D) (iw : i ∈ W) : Defines (insert A D) W (yes A i B) := by
  apply defined m (yes_mem m d.1 ha iw)
  obtain ⟨n,φ,v,hv,e⟩ := named d
  let w := bindVar A (bindVar i v)
  have hw : InModel (insert A D) w := by
    rintro (_|_|j)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ hi
    · exact mem_insert_of_mem _ (hv j)
  let ψ := rename (Option.map ((some ∘ some) : Fin n → Option (Option (Fin n)))) φ
  let θ : Form (Option (Option (Option (Fin n)))) :=
    .under none (.link (some (some (some none))) none (some (some none)))
  obtain ⟨k,p,t,h,r⟩ := reparam hw W (.conj ψ θ)
  refine ⟨k,p,t,h,?_⟩
  intro U hu
  rw [r,yes,mem_sep,e _ hu]
  unfold Holds ψ θ
  rw [Form.sat,sat_rename,bind_comp,Form.sat_under m.trans _ _ _ _ hu]
  apply and_congr Iff.rfl
  apply exists_congr
  intro x
  exact and_congr Iff.rfl (Form.sat_link m.trans (fun _ => False) (bindVar x (bindVar U w))
    (some (some (some none))) none (some (some none)) ha).symm

def Obstruction (D W I A : Z) : Prop :=
  ∀ B, B.Nonempty → Defines D W B → (∀ U ∈ B, Uniform W I U) →
    ∀ i ∈ I, ∃ C, C.Nonempty ∧ Defines (insert A D) W C ∧
      (∀ U, U ∈ C ↔ U ∈ B ∧ ∃ X ∈ U, pair i X ∈ A) ∧
      (∀ U ∈ C, Uniform W I U) ∧ ¬ AllVerdicts W I A C

def Consequences (D M W I A : Z) : Prop :=
  Applies M W I A ∧ Applies D W I A ∧
    (∀ B, B.Nonempty → OD W B → (∀ U ∈ B, Uniform W I U) → Patterns W I A B) ∧
    (∀ U, Uniform W I U → ¬ Defines M W U ∧ ¬ Defines D W U ∧ ¬ OD W U) ∧
    Obstruction D W I A

theorem obstruction (m : ModelsZF W) (hi : I ∈ W) (sub : I ⊆ D)
    (ha : A ∈ W) (a : Applies D W I A) : Obstruction D W I A := by
  intro B ne d u i h
  obtain ⟨U,hu,r⟩ := (a B ne d u).1 I (mem_powers.mpr ⟨hi,fun _ t => t⟩)
  refine ⟨yes A i B,⟨U,mem_sep.mpr ⟨hu,(r i h).mp h⟩⟩,yes_defined m d ha (sub h) (m.trans _ hi h),
    fun _ => mem_sep,fun _ t => u _ (mem_sep.mp t).1,?_⟩
  intro p
  obtain ⟨V,hv,v⟩ := p ∅ (mem_powers.mpr ⟨m.empty,fun _ g => (notMem_empty _ g).elim⟩)
  exact notMem_empty _ ((v i h).mpr (mem_sep.mp hv).2)

theorem consequences (m : ModelsZF W) (c : CardinalIn W κ)
    (big : Ordinal.omega0 < κ) (reg : RegularBound W κ)
    (sub : D ⊆ M) (ords : ∀ i ∈ W, i.IsOrdinal → i ∈ D)
    (ha : A ∈ W) (all : ∀ B ∈ W, B.Nonempty → NamedFamily M W B →
      TailFamily W κ.toZFSet B → Patterns W κ.toZFSet A B) :
    Consequences D M W κ.toZFSet A := by
  have app := patterns m c big reg all
  have small := applies_mono sub app
  have ne : κ.toZFSet.Nonempty :=
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr big⟩
  exact ⟨app,small,fun B n h => small B n (ordinal ords h),
    fun _ u => ⟨no_uniform m c.1 ne app u,no_uniform m c.1 ne small u,
      fun p => no_uniform m c.1 ne small u (ordinal ords p)⟩,
    obstruction m c.1 (fun {_} h => ords _ (m.trans _ c.1 h) ((isOrdinal_toZFSet κ).mem h)) ha small⟩

end
end UniversalDet.Expanded.Named
