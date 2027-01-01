import UniversalDet.IterationFiber

/-! A fixed first-order query for membership in a transformed fiber.
It uses only membership in three sets and equality of individual values. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing
noncomputable section

def SwapQuery (A B C z : Z) :=
  (∃ u ∈ A, ∃ v ∈ B, (u ∈ C ∧ z = v ∨ v ∈ C ∧ z = u)) ∨
    (z ∈ C ∧ ¬ ∃ u ∈ A, ∃ v ∈ B, z = u ∨ z = v)

theorem swapQuery_code :
    Expressible (fun _ (r : Fin 4 → Z) => SwapQuery (r 0) (r 1) (r 2) (r 3)) := by
  unfold SwapQuery
  firstOrder

def switchFormula := swapQuery_code.choose

def query (i b : Z) : Form (Fin 4) := by
  classical
  exact if i ∈ b then .mem 3 2 else switchFormula

theorem query_iff {W : Z} (m : ModelsZF W) (v : Fin 4 → Z) (hv : InModel W v)
    (i b : Ord) :
    Holds W (query i.toZFSet b.toZFSet) v ↔
      (if i < b then v 3 ∈ v 2 else SwapQuery (v 0) (v 1) (v 2) (v 3)) := by
  by_cases h : i < b
  · rw [query,ite_eq_left (Ordinal.toZFSet_mem_toZFSet_iff.mpr h),ite_eq_left h]
    rfl
  · rw [query,ite_eq_right (mt Ordinal.toZFSet_mem_toZFSet_iff.mp h),ite_eq_right h]
    exact swapQuery_code.choose_spec W m.trans _ v hv

def altered (back : Bool) (P Y : Z) : Z :=
  if back then transposeGraph P (Y ∩ prod P P) else Y ∩ prod P P

def inputs (back : Bool) (J A B C z : Z) : Fin 4 → Z :=
  ![if back then A else act J A,if back then act J B else B,act J C,z]

variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E Y : Z}
    {C : Coding D T} {p q s : P} {i b : Ord} {a : Alphabet C} {worlds : Tower C}
    {x z : Z} {g h : Set P} {L : Action P} {back : Bool}

def queryInputs (a : Alphabet C) (back : Bool) (Y : Z) (i : Ord) (p q s : P) (x z : Z) :=
  inputs back (altered back (a.earlier i) Y)
    (fiber a p i x) (fiber a q i x) (fiber a s i x) z

theorem altered_mem {W Q : Z} (m : ModelsZF W) (hp : Q ∈ W) (hy : Y ∈ W) (back : Bool) :
    altered back Q Y ∈ W := by
  have hi := m.intersection hy (m.product hp hp)
  cases back
  · exact hi
  · exact transpose_mem m hp hi

theorem queryInputs_mem (d : ModelsZF D) (a : Alphabet C) (hy : Y ∈ D)
    (hi : i < T.endPt) (hx : x ∈ D) (hz : z ∈ D) (back : Bool) (p q s : P) :
    InModel D (queryInputs a back Y i p q s x z) := by
  have hr := act_recursive d (altered_mem d (a.earlier_mem d hi) hy back)
  have mem (r) := fiber_mem d a hi r hx
  have changed (r) := (hr.total (mem r)).1
  intro j
  fin_cases j
  · change (if back then _ else _) ∈ D
    split
    · exact mem p
    · exact changed p
  · change (if back then _ else _) ∈ D
    split
    · exact changed q
    · exact mem q
  · exact changed s
  · exact hz

theorem query_values {H G U J A B K z : Z} (back : Bool)
    (a : Permutes U J ∅ (Y ∩ prod U U)) (sub : H ⊆ U)
    (eq : G = Iteration.pull U (Y ∩ prod U U) H) :
    val (if back then G else H) ∘ inputs back (altered back U Y) A B K z =
      ![val G A,val H B,val (if back then H else G) K,val (if back then G else H) z] := by
  have h : Iteration.pull U (transposeGraph U (Y ∩ prod U U)) G = H := by
    have hg : G ⊆ U := by
      rw [eq]
      exact fun _ x => (mem_sep.mp x).1
    rw [a.pull_transpose hg,eq,a.push_pull sub]
  have e₁ (x) := (val_act a.func.1 H x).trans (congrArg (fun g => val g x) eq.symm)
  have e₂ (x) := (val_act a.transposed.func.1 G x).trans (congrArg (fun g => val g x) h)
  funext j
  cases back
  · fin_cases j
    · exact e₁ _
    · rfl
    · exact e₁ _
    · rfl
  · fin_cases j
    · rfl
    · exact e₂ _
    · exact e₂ _
    · rfl

theorem swap_fibers {A B C : Graph Z Z} {U V X : Z}
    (a : ∀ y, y ∈ U ↔ (x,y) ∈ A) (b : ∀ y, y ∈ V ↔ (x,y) ∈ B)
    (c : ∀ y, y ∈ X ↔ (x,y) ∈ C) (ha : Single A) (hb : Single B) :
    SwapQuery U V X z ↔ (x,z) ∈ switches A B C := by
  rw [← swapped_iff ha hb]
  unfold SwapQuery Swapped
  simp only [a,b,c]
  constructor
  · rintro (⟨u,hu,v,hv,h⟩|⟨h,hn⟩)
    · exact Or.inl ⟨u,v,hu,hv,h⟩
    · exact Or.inr ⟨h,fun ⟨u,v,hu,hv,h⟩ => hn ⟨u,hu,v,hv,h⟩⟩
  · rintro (⟨u,v,hu,hv,h⟩|⟨h,hn⟩)
    · exact Or.inl ⟨u,hu,v,hv,h⟩
    · exact Or.inr ⟨h,fun ⟨u,hu,v,hv,h⟩ => hn ⟨u,v,hu,hv,h⟩⟩

end
end UniversalDet.Iteration.Frame
