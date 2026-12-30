module

public import AbcConjecture.Foundations.HadamardValuedLattices.TermModel.Conservativity
public import AbcConjecture.Foundations.HadamardValuedLattices.TermModel.Quotient

@[expose] public section

noncomputable section
namespace AbcFoundations.Strict
open PP Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : PP.{u} R} {c : M.Congr} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_task_form_eq_pull {n : ℕ} (x : Fin n → Var M) (T : M.Sub (Fin n ⊕ ι)) : ∃ (g : Task M) (y : ι → Var M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.wit ∧ g.form = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (sel R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : Task M := ⟨n, Fintype.card ι, T.comap (sel R (Sum.map id e)), x⟩
  refine ⟨g, g.wit ∘ e, rfl, g.witness_injective.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · rw [Task.form, ← pull_comp, Sum.elim_comp_map]
    rfl
  · have h := map_comap_selection_of_injective (f := Sum.map (id : Fin n → Fin n) e) (injective_id.sumMap e.injective) T
    rw [← congrArg (Sub.map (sel R Sum.inl)) h, Sub.map_map, sel_mul_sel_eq_sel_comp]
    rfl

def interp (c : M.Congr) {α : Type} (S : M.Sub α) : Submodule R (α → Var M →₀ R) where
  carrier := {v | Holds c (sub v S)}
  zero_mem' := holds_top.mono fun ω _ => mem_sub.2 (by rw [ev_zero]; exact zero_mem _)
  add_mem' h h' := (Holds.inf h h').mono fun ω hω => mem_sub.2 (by rw [ev_add]; exact add_mem hω.1 hω.2)
  smul_mem' r _ h := Holds.mono h fun ω hω => mem_sub.2 (by rw [ev_smul]; exact S.1.smul_mem r hω)

theorem mem_interp {α : Type} {S : M.Sub α} {v : α → Var M →₀ R} : v ∈ interp c S ↔ Holds c (sub v S) := Iff.rfl

theorem interp_inf (A B : M.Sub ι) : interp c (A ⊓ B) = interp c A ⊓ interp c B :=
  Submodule.ext fun _ =>
    ⟨fun h => ⟨Holds.mono h fun _ hω => hω.1, Holds.mono h fun _ hω => hω.2⟩, fun h => Holds.inf h.1 h.2⟩

theorem interp_comap (t : Matrix κ ι R) (B : M.Sub κ) :
    interp c (B.comap t) = (interp c B).comap (act (Var M →₀ R) t) :=
  Submodule.ext fun v => by rw [Submodule.mem_comap, mem_interp, mem_interp, sub_act]

theorem interp_map (t : Matrix κ ι R) (A : M.Sub ι) :
    interp c (A.map t) ≤ (interp c A).map (act (Var M →₀ R) t) ⊔ interp c (⊥ : M.Sub κ) := by
  intro v hv
  obtain ⟨n, x, V, rfl⟩ := exists_matrix v
  let T : M.Sub (Fin n ⊕ ι) := A.comap (sel R Sum.inr) ⊓ (⊥ : M.Sub κ).comap (Matrix.fromCols V (-t))
  have hT : ∀ a, a ∈ T.1 ↔ a ∘ Sum.inr ∈ A.1 ∧ act M.W V (a ∘ Sum.inl) - act M.W t (a ∘ Sum.inr) = 0 := fun a => by
    refine and_congr Sub.mem_comap_selection_iff ?_
    rw [SetLike.mem_coe, Sub.mem_comap, act_fromCols, act_neg, sub_eq_add_neg]
    rfl
  obtain ⟨g, y, -, -, -, hform, hpre⟩ := exists_task_form_eq_pull x T
  have hg : Holds c g.pre := Holds.mono hv fun ω hω => by
    rw [mem_sub, ev_act, ev_vars] at hω
    obtain ⟨b, hb, e⟩ := Sub.mem_map.1 hω
    rw [hpre, mem_pull]
    exact Sub.mem_map_selection_iff.2 ⟨Sum.elim (ω ∘ x) b, (hT _).2 ⟨hb, sub_eq_zero.2 e.symm⟩, rfl⟩
  have hy := hform ▸ hg.form
  refine Submodule.mem_sup.2 ⟨_, ⟨vars R y, hy.mono fun ω hω => ?_, rfl⟩, _, hy.mono fun ω hω => ?_,
    add_sub_cancel _ _⟩
  · rw [sub_vars]
    exact ((hT _).1 hω).1
  · rw [mem_sub, ev_sub, ev_act, ev_act, ev_vars, ev_vars]
    exact ((hT _).1 hω).2

def termModel (c : M.Congr) : PreModel M (Var M →₀ R) where
  ψ := interp c
  ψ_inf := interp_inf
  ψ_comap := interp_comap
  ψ_map := interp_map

theorem interp_le_iff {A B : M.Sub ι} : interp c A ≤ interp c B ↔ c.le A B := by
  refine ⟨fun h => ?_, fun h v hv => Holds.of_Le hv (le_sub v h)⟩
  obtain ⟨g, y, hn, hy, hyg, hform, hpre⟩ := exists_task_form_eq_pull (M := M) Fin.elim0 (A.comap (sel R Sum.inr))
  have hform' : g.form = pull y A := by rw [hform, ← pull_comp, Sum.elim_comp_inr]
  have hg : Holds c g.pre := holds_top.mono fun ω _ => by
    rw [hpre, mem_pull, Subsingleton.elim (ω ∘ Fin.elim0) 0]
    exact zero_mem _
  have hA : vars R y ∈ interp c A := by rw [mem_interp, sub_vars, ← hform']; exact hg.form
  have hB : Holds c (pull y B) := sub_vars y B ▸ mem_interp.1 (h hA)
  exact (hform' ▸ hB.reflect hn (on_pull hyg B)).congr hy

theorem exists_strictification (M : PP.{u} R) (c : M.Congr) : ∃ (N : PP.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(termModel c).model, (termModel c).hom, fun _ _ => (termModel c).hom_surjective,
    fun _ _ _ _ => (termModel c).hom_le_iff.trans interp_le_iff⟩

end AbcFoundations.Strict
