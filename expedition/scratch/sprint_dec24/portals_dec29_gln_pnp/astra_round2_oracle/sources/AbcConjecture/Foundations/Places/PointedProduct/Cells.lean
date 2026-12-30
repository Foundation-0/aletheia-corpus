module

public import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u
open PP PP.Sub

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem length_pi_eq_sum {J : Type} [Fintype J] (X : J → M.Sub ι) :
    lg (M := M) (PP.Sub.pi X) = ∑ j, lg (X j) := by
  classical
  have key : ∀ s : Finset J, lg (M := M) (PP.Sub.pi fun j => if j ∈ s then X j else ⊥) = ∑ j ∈ s, lg (X j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [length_bot₂]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih, length_eq_map_add_ker (sel R fun i => (i, j))]
      congr 2
      · refine ext_mem fun y => ?_
        simp only [mem_map_selection_iff, mem_pi]
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [Function.comp_def] using hx j
        · refine fun hy => ⟨fun p => if p.2 = j then y p.1 else 0, fun k => ?_, by funext i; simp⟩
          by_cases hk : k = j
          · simpa [hk] using hy
          · simp only [hk, ite_false]
            exact Submodule.zero_mem _
      · refine ext_mem fun x => ?_
        simp only [mem_inf, mem_pi, mem_comap_selection_iff, mem_bot]
        constructor
        · rintro ⟨hx, h0⟩ k
          by_cases hk : k = j
          · subst hk
            rw [show (fun i => x (i, k)) = 0 from h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
        · intro hx
          have h0 : (fun i => x (i, j)) = 0 := by simpa [hj, mem_bot] using hx j
          refine ⟨fun k => ?_, h0⟩
          by_cases hk : k = j
          · subst hk
            rw [h0]
            exact Submodule.zero_mem _
          · simpa [hk] using hx k
  simpa using key Finset.univ

theorem length_comap_selection_equiv (e : κ ≃ ι) (X : M.Sub κ) : lg (M := M) (X.comap (sel R e)) = lg X := by
  rw [length_eq_map_add_ker (sel R e)]
  have h₁ : (X.comap (sel R e)).map (sel R e) = X := ext_mem fun y => by
    simp only [mem_map_selection_iff, mem_comap_selection_iff]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.comap (sel R e) ⊓ PP.Sub.comap (sel R e) ⊥ = ⊥ := bot_unique fun x hx => mem_bot.2 <| by
    have : x ∘ e = 0 := mem_bot.1 (mem_comap_selection_iff.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, length_bot₂, add_zero]

namespace FChain
variable (C : M.FChain)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := PP.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := PP.Sub.pow ι (C.c j.succ)
theorem low_le_up (j : Fin C.n) : C.low ι j ≤ C.up ι j := pow_mono (C.anti j.castSucc_lt_succ.le)

def cell (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem low_le_cell (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.cell j S := le_sup_right
theorem cell_le_up (j : Fin C.n) (S : M.Sub ι) : C.cell j S ≤ C.up ι j := sup_le inf_le_right (C.low_le_up j)
theorem cell_mono (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.cell j S ≤ C.cell j S' :=
  sup_le_sup_right (inf_le_inf_right _ h) _
theorem cell_of_between {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.cell j S = S := by
  rw [cell, inf_eq_left.2 h', sup_eq_left.2 h]
theorem cell_cell (j : Fin C.n) (S : M.Sub ι) : C.cell j (C.cell j S) = C.cell j S :=
  C.cell_of_between (C.low_le_cell j S) (C.cell_le_up j S)
theorem cell_of_up_le {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.cell j S = C.up ι j := by
  rw [cell, inf_eq_right.2 h, sup_eq_left.2 (C.low_le_up j)]
theorem cell_of_le_low {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.cell j S = C.low ι j :=
  sup_eq_right.2 (inf_le_left.trans h)
theorem length_cell_sub_length_low (j : Fin C.n) (S : M.Sub ι) :
    lg (C.cell j S) - lg (C.low ι j) = lg (S ⊓ C.up ι j) - lg (S ⊓ C.low ι j) := by
  have := length_modular₂ (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.low_le_up j)] at this
  rw [cell]; linarith

abbrev tot : Type u := (PP.Sub.pi fun j : Fin C.n => C.c j.castSucc).1
def cls (ι : Type) : (ι → C.tot) →ₗ[R] (ι → C.gr.W) :=
  LinearMap.compLeft ((PP.Sub.pi fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def blk (ι : Type) (j : Fin C.n) : (ι → C.tot) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem cls_surjective : Function.Surjective (C.cls ι) := fun z => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (z i)
  exact ⟨x, funext hx⟩
theorem blk_mem_up (x : ι → C.tot) (j : Fin C.n) : C.blk ι j x ∈ (C.up ι j).1 :=
  mem_pow.2 fun i => mem_pi.1 (x i).2 j
theorem exists_blk (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.blk ι j x = y j :=
  ⟨fun i => ⟨fun p => y p.2 i, mem_pi.2 fun j => mem_pow.1 (hy j) i⟩, fun _ => rfl⟩
theorem cls_eq_iff (x x' : ι → C.tot) :
    C.cls ι x = C.cls ι x' ↔ ∀ j, C.blk ι j x - C.blk ι j x' ∈ (C.low ι j).1 := by
  simp only [funext_iff, mem_pow]
  rw [forall_comm]
  refine forall_congr' fun i => (Submodule.Quotient.eq _).trans ?_
  exact mem_pi
omit [Fintype κ] in
theorem cls_act (t : Matrix κ ι R) (x : ι → C.tot) : C.cls κ (act C.tot t x) = act C.gr.W t (C.cls ι x) := by
  funext k
  simp only [act_apply]
  exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun i _ => map_smul (Submodule.mkQ _) _ _)
omit [Fintype κ] in
theorem blk_act (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.tot) :
    C.blk κ j (act C.tot t x) = act M.W t (C.blk ι j x) := by
  funext k
  simp [blk, act_apply]

def cellsMod (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.gr.W) :=
  (⨅ j, (C.cell j (S j)).1.comap (C.blk ι j)).map (C.cls ι)
theorem cls_mem_cellsMod (S : Fin C.n → M.Sub ι) (x : ι → C.tot) :
    C.cls ι x ∈ C.cellsMod S ↔ ∀ j, C.blk ι j x ∈ (C.cell j (S j)).1 := by
  simp only [cellsMod, Submodule.mem_map, Submodule.mem_iInf, Submodule.mem_comap]
  refine ⟨fun ⟨x', hx', e⟩ j => ?_, fun h => ⟨x, h, rfl⟩⟩
  simpa using Submodule.sub_mem _ (hx' j) (C.low_le_cell j (S j) ((C.cls_eq_iff x' x).1 e j))
def idx (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem liftSq_cellsMod (S : Fin C.n → M.Sub ι) : PP.liftSq _ _ (C.cellsMod S) =
    ((PP.Sub.pi fun j => C.cell j (S j)).comap (sel R (C.idx ι))).1 := by
  ext x
  rw [mem_comap_selection_iff, mem_pi]
  constructor
  · rintro ⟨h, hx⟩
    exact (C.cls_mem_cellsMod S fun i => ⟨_, h i⟩).1 hx
  · intro hx
    have h : ∀ i, (fun k => x (i, k)) ∈ (PP.Sub.pi fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      mem_pi.2 fun j => mem_pow.1 (C.cell_le_up j _ (hx j)) i
    exact ⟨h, (C.cls_mem_cellsMod S fun i => ⟨_, h i⟩).2 hx⟩
theorem cellsMod_mem (S : Fin C.n → M.Sub ι) : C.cellsMod S ∈ C.gr.D ι := by
  change PP.liftSq _ _ (C.cellsMod S) ∈ M.D _
  rw [liftSq_cellsMod]
  exact Subtype.property _
def cells (S : Fin C.n → M.Sub ι) : C.gr.Sub ι := ⟨C.cellsMod S, C.cellsMod_mem S⟩
theorem mem_cells {S : Fin C.n → M.Sub ι} {x : ι → C.tot} :
    C.cls ι x ∈ (C.cells S).1 ↔ ∀ j, C.blk ι j x ∈ (C.cell j (S j)).1 := C.cls_mem_cellsMod S x
theorem le_of_cls {A B : C.gr.Sub ι} (h : ∀ x, C.cls ι x ∈ A.1 → C.cls ι x ∈ B.1) : A ≤ B := fun z hz => by
  obtain ⟨x, rfl⟩ := C.cls_surjective z
  exact h x hz
theorem ext_cls {A B : C.gr.Sub ι} (h : ∀ x, C.cls ι x ∈ A.1 ↔ C.cls ι x ∈ B.1) : A = B :=
  le_antisymm (C.le_of_cls fun x => (h x).1) (C.le_of_cls fun x => (h x).2)

theorem cells_mono {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.cell j (S j) ≤ C.cell j (S' j)) :
    C.cells S ≤ C.cells S' := C.le_of_cls fun _ hx => C.mem_cells.2 fun j => h j (C.mem_cells.1 hx j)
theorem cells_congr {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.cell j (S j) = C.cell j (S' j)) :
    C.cells S = C.cells S' := le_antisymm (C.cells_mono fun j => (h j).le) (C.cells_mono fun j => (h j).ge)
theorem cells_cell (S : Fin C.n → M.Sub ι) : C.cells (fun j => C.cell j (S j)) = C.cells S :=
  C.cells_congr fun j => C.cell_cell j _
theorem cells_eq_top {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.cells S = ⊤ :=
  top_unique (C.le_of_cls fun x _ => C.mem_cells.2 fun j => C.cell_of_up_le (h j) ▸ C.blk_mem_up x j)
theorem cells_eq_bot {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.cells S = ⊥ :=
  bot_unique (C.le_of_cls fun x hx => mem_bot.2 <| by
    rw [← (C.cls ι).map_zero, cls_eq_iff]
    intro j
    simpa [C.cell_of_le_low (h j)] using C.mem_cells.1 hx j)

theorem grMap_eq (S : M.Sub ι) : C.grMap ι S = C.cells fun _ => S := C.ext_cls fun x => by
  have h := (C.exists_grMap ι).choose_spec.2.2 S fun p => (x p.1).1 p.2
  rw [mem_cells]
  refine Iff.trans ?_ h
  exact ⟨fun hx => ⟨fun i => (x i).2, hx⟩, fun ⟨_, hx⟩ => hx⟩

theorem length_cells_eq_sum (S : Fin C.n → M.Sub ι) :
    lg (M := C.gr) (C.cells S) = ∑ j, (lg (C.cell j (S j)) - lg (C.low ι j)) := by
  have e : ∀ T : Fin C.n → M.Sub ι, (⟨PP.liftSq _ _ (C.cells T).1, (C.cells T).2⟩ : M.Sub (ι × Unit × Fin C.n)) =
      (PP.Sub.pi fun j => C.cell j (T j)).comap (sel R (C.idx ι)) := fun T => Subtype.ext (C.liftSq_cellsMod T)
  rw [lg, ← C.cells_eq_bot (S := C.low ι) fun _ => le_rfl]
  change (M.rel ⟨PP.liftSq _ _ (C.cells S).1, (C.cells S).2⟩
    ⟨PP.liftSq _ _ (C.cells (C.low ι)).1, (C.cells (C.low ι)).2⟩).toReal = _
  simp only [e, C.cell_of_le_low le_rfl]
  rw [toReal_rel_of_le (comap_mono _ (pi_mono fun j => C.low_le_cell j _)), length_comap_selection_equiv, length_comap_selection_equiv,
    length_pi_eq_sum, length_pi_eq_sum, Finset.sum_sub_distrib]

theorem cells_inf (S S' : Fin C.n → M.Sub ι) :
    C.cells S ⊓ C.cells S' = C.cells fun j => C.cell j (S j) ⊓ C.cell j (S' j) := C.ext_cls fun x => by
  have e : ∀ j, C.cell j (C.cell j (S j) ⊓ C.cell j (S' j)) = C.cell j (S j) ⊓ C.cell j (S' j) := fun j =>
    C.cell_of_between (le_inf (C.low_le_cell _ _) (C.low_le_cell _ _)) (inf_le_left.trans (C.cell_le_up _ _))
  simp only [mem_inf, mem_cells, e, forall_and]

theorem cells_sup (S S' : Fin C.n → M.Sub ι) :
    C.cells S ⊔ C.cells S' = C.cells fun j => C.cell j (S j) ⊔ C.cell j (S' j) := by
  have e : ∀ j, C.cell j (C.cell j (S j) ⊔ C.cell j (S' j)) = C.cell j (S j) ⊔ C.cell j (S' j) := fun j =>
    C.cell_of_between ((C.low_le_cell _ _).trans le_sup_left) (sup_le (C.cell_le_up _ _) (C.cell_le_up _ _))
  refine le_antisymm (sup_le (C.cells_mono fun j => (e j).symm ▸ le_sup_left)
    (C.cells_mono fun j => (e j).symm ▸ le_sup_right)) (C.le_of_cls fun x hx => ?_)
  simp only [mem_cells, e, mem_sup] at hx
  choose y hy z hz h using hx
  obtain ⟨y', hy'⟩ := C.exists_blk y fun j => C.cell_le_up j _ (hy j)
  refine mem_sup.2 ⟨C.cls ι y', C.mem_cells.2 fun j => hy' j ▸ hy j, C.cls ι (x - y'), C.mem_cells.2 fun j => ?_,
    by rw [← map_add, add_sub_cancel]⟩
  rw [map_sub, hy', ← h, add_sub_cancel_left]
  exact hz j

theorem cells_map (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.cells S).map t = C.cells fun j => (S j ⊓ C.up ι j).map t := by
  have e : ∀ j, C.cell j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι j).map t ⊔ C.low κ j := fun j => by
    rw [cell, inf_eq_left.2 ((map_mono t inf_le_right).trans (map_pow_le t _))]
  refine le_antisymm (map_le_iff.2 (C.le_of_cls fun x hx => ?_)) (C.le_of_cls fun x hx => ?_)
  · rw [mem_comap, ← cls_act, mem_cells]
    intro j
    have : (C.cell j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [cell, PP.Sub.map_sup]
      exact sup_le_sup_left (map_pow_le t _) _
    rw [blk_act, e]
    exact this ⟨_, C.mem_cells.1 hx j, rfl⟩
  · simp only [mem_cells, e, mem_sup, mem_map] at hx
    choose y hy z hz h using hx
    choose w hw hy using hy
    obtain ⟨w', hw'⟩ := C.exists_blk w fun j => (hw j).2
    refine ⟨C.cls ι w', C.mem_cells.2 fun j => hw' j ▸ (le_sup_left : _ ≤ C.cell j (S j)) (hw j), ?_⟩
    rw [← cls_act, eq_comm, cls_eq_iff]
    intro j
    rw [blk_act, hw', hy, ← h, add_sub_cancel_left]
    exact hz j

theorem cells_comap (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.cells S).comap t = C.cells fun j => (C.cell j (S j)).comap t := C.ext_cls fun x => by
  rw [mem_comap, ← cls_act, mem_cells, mem_cells]
  refine forall_congr' fun j => ?_
  have low : C.low ι j ≤ (C.cell j (S j)).comap t := map_le_iff.1 ((map_pow_le t _).trans (C.low_le_cell j _))
  have e : C.cell j ((C.cell j (S j)).comap t) = (C.cell j (S j)).comap t ⊓ C.up ι j :=
    sup_eq_left.2 (le_inf low (C.low_le_up j))
  rw [blk_act, e]
  exact ⟨fun h => ⟨h, C.blk_mem_up x j⟩, fun h => h.1⟩

theorem cell_oplus (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.cell j (S.oplus T) = (C.cell j S).oplus (C.cell j T) := by
  simp only [cell, up, low, pow_sum, oplus_inf, oplus_sup]

def cellDegen : Degen M C.gr where
  gr ι _ := C.grMap ι
  lengthGr ι _ := (C.exists_grMap ι).choose_spec.1
  gr_top ι _ := (C.exists_grMap ι).choose_spec.2.1
  map_le t A := by
    rw [grMap_eq, grMap_eq, cells_map]
    exact C.cells_mono fun j => C.cell_mono j (map_mono t inf_le_left)
  le_comap t B := by
    rw [grMap_eq, grMap_eq, cells_comap]
    refine C.cells_mono fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (map_le_iff.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((map_mono t inf_le_left).trans (map_comap_le t B))
      ((map_mono t inf_le_right).trans (map_pow_le t _)))
  gr_oplus A B := C.ext_cls fun x => by
    rw [grMap_eq, grMap_eq, grMap_eq, mem_oplus, mem_cells]
    simp only [cell_oplus, mem_oplus, forall_and]
    exact and_congr (C.mem_cells (x := fun i => x (.inl i))).symm (C.mem_cells (x := fun i => x (.inr i))).symm

theorem length_grMap (S : M.Sub ι) : lg (M := C.gr) (C.grMap ι S) = lg S := (C.exists_grMap ι).choose_spec.1 S
theorem grMap_top : C.grMap ι ⊤ = ⊤ := (C.exists_grMap ι).choose_spec.2.1
theorem grMap_bot : C.grMap ι ⊥ = ⊥ := by rw [grMap_eq]; exact C.cells_eq_bot fun _ => bot_le
theorem mass_gr : C.gr.mass = M.mass := by rw [mass, ← grMap_top, length_grMap, mass]

end FChain
end FiniteLengthSystem
end AbcFoundations
