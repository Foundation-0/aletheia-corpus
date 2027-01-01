import Comparison.Tables

/-! Structural induction for the relational language and the
Tarski–Vaught test. Only finite assignment graphs are used. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion OrdinalDefinition
namespace Language
variable {R S P n' k' j x y p q r l G K : Z} {α : Type} {n k : ℕ}


def push (n : ℕ) (g : α → ℕ) := fun i => Option.elim i n g

def Meaning (X : Z) (φ : Formula L α) (g : α → ℕ) (n : ℕ) (T : Z) :=
  ∀ p, IsFunc (natZ n) X p → ∀ v, Fits g v p → (p ∈ T ↔ sat X φ v)

theorem added_sat {φ : Formula L (Option α)} {g : α → ℕ}
    (m : ModelsZF D) (hx : X ∈ D) (h : Meaning X φ (push n g) (n+1) T)
    (fn : IsFunc (natZ n) X p) {v : α → Z} (fit : Fits g v p) (a : x ∈ X) :
    Added D omegaZ X T p x ↔ sat X φ (bindVar x v) := by
  rw [added_iff m hx fn a]
  apply h _ (extend fn a)
  rintro (_|i)
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (fit i)

variable (kit : Kit D X L H) (sub : H ⊆ D)
include kit sub

theorem interpretation (φ : Formula L α) (g : α → ℕ) (n : ℕ) :
    ∃ T ∈ Tables D X, T ∈ H ∧ Meaning X φ g n T := by
  have m := kit.zf
  have hx := kit.dom
  have table {P : Z → Prop} (a : (Positions D X).sep P ∈ H) :
      (Positions D X).sep P ∈ Tables D X := mem_powers.mpr ⟨sub a,sep_subset⟩
  induction φ generalizing n with
  | eq i j =>
    have h := kit.eq _ (natZ_in_omega (g i)) _ (natZ_in_omega (g j))
    refine ⟨_,table h,h,?_⟩
    intro p fn v fit
    rw [mem_sep,and_iff_right (Tuples.as_position m hx fn)]
    exact atom_iff fn fit i j Eq
  | mem i j =>
    have h := kit.mem _ (natZ_in_omega (g i)) _ (natZ_in_omega (g j))
    refine ⟨_,table h,h,?_⟩
    intro p fn v fit
    rw [mem_sep,and_iff_right (Tuples.as_position m hx fn)]
    exact atom_iff fn fit i j (· ∈ ·)
  | rel R f =>
    have slot : InModel omegaZ (fun i => natZ (g (f i))) := fun i => natZ_in_omega _
    have h := kit.rel _ R.property _ (tuple_in m m.omega_mem slot)
      (tuple_hull kit.slots (fun i => mem_inter.mpr ⟨kit.omega (slot i),slot i⟩))
    refine ⟨_,table h,h,?_⟩
    intro p fn v fit
    rw [mem_sep,and_iff_right (Tuples.as_position m hx fn)]
    exact arguments_iff fn fit f
  | neg φ ih =>
    obtain ⟨A,a,k,e⟩ := ih g n
    have h := kit.neg _ a k
    refine ⟨_,table h,h,?_⟩
    intro p fn v fit
    rw [mem_sep,and_iff_right (Tuples.as_position m hx fn)]
    exact not_congr (e _ fn v fit)
  | conj φ ψ u w =>
    obtain ⟨A,a,k,e⟩ := u g n
    obtain ⟨B,b,l,d⟩ := w g n
    have h := kit.conj _ a k _ b l
    refine ⟨_,table h,h,?_⟩
    intro p fn v fit
    rw [mem_sep,and_iff_right (Tuples.as_position m hx fn)]
    exact and_congr (e _ fn v fit) (d _ fn v fit)
  | ex φ ih =>
    obtain ⟨A,a,k,e⟩ := ih (push n g) (n+1)
    have h := kit.ex _ a k
    refine ⟨_,table h,h,?_⟩
    intro p fn v fit
    rw [mem_sep,and_iff_right (Tuples.as_position m hx fn)]
    exact exists_congr fun x => and_congr_right fun k => added_sat m hx e fn fit k

theorem witness [Fintype α] {v : α → Z} (hv : InModel (H ∩ X) v) (φ : Formula L (Option α))
    (e : ∃ x ∈ X, sat X φ (bindVar x v)) : ∃ x ∈ H ∩ X, sat X φ (bindVar x v) := by
  let n := Fintype.card α
  let r : α ≃ Fin n := Fintype.equivFin α
  let g : α → ℕ := fun i => (r i).val
  let w := v ∘ r.symm
  have a : InModel (H ∩ X) w := fun i => hv _
  have b : InModel X w := fun i => (mem_inter.mp (a i)).2
  have fit : Fits g v (tuple w) := by
    intro i
    simpa only [w,Function.comp_apply,Equiv.symm_apply_apply] using tuple_at w (r i)
  obtain ⟨T,ht,t,h⟩ := interpretation kit sub φ (push n g) (n+1)
  obtain ⟨x,hx,k⟩ := e
  have p := kit.solve _ ht t _ (tuple_in kit.zf kit.dom b) (tuple_hull kit.inputs a)
    ⟨_,hx,(added_sat kit.zf kit.dom h (tuple_fn b) fit hx).mpr k⟩
  obtain ⟨z,hz,j⟩ := p
  exact ⟨_,hz,(added_sat kit.zf kit.dom h (tuple_fn b) fit (mem_inter.mp hz).2).mp j⟩

theorem elementary : ElementaryIn X L (H ∩ X) := by
  have u : H ∩ X ⊆ X := fun _ h => (mem_inter.mp h).2
  refine ⟨u,?_⟩
  intro α inst φ
  revert inst
  induction φ with
  | eq | mem | rel => exact fun _ _ => Iff.rfl
  | neg φ ih => exact fun v h => not_congr (ih v h)
  | conj φ ψ h k => exact fun v a => and_congr (h v a) (k v a)
  | ex φ ih =>
    intro inst v h
    constructor
    · rintro ⟨x,hx,t⟩
      exact ⟨x,u hx,(ih _ (h.cons hx)).mp t⟩
    · intro e
      obtain ⟨x,hx,t⟩ := witness kit sub h φ e
      exact ⟨x,hx,(ih _ (h.cons hx)).mpr t⟩

omit kit sub in
theorem prepare_elementary (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (hl : L ∈ CountableIn D (Tables D X)) :
    Prepare D (fun _ H => ElementaryIn X L (H ∩ X)) := by
  apply (setup m dc hx hl).refine_of
  exact fun _ hy _ _ hh _ k => elementary k (fun _ e => m.trans _ hy ((countable_parts hh).2 e))
end Language

end
end UniversalDet.TA
