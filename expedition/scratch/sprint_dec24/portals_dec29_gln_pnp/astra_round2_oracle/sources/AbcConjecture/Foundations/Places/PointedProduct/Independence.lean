module

public import AbcConjecture.Foundations.Places.PointedProduct.Cells
public import AbcConjecture.Foundations.Places.Tensor

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u
open PP PP.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem PP.Sub.mem_tens_iff {M : PP.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.tens T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_pi (mem_comap.trans ?_)
  rw [act_pick Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_pi

namespace PP.Closed
variable {M : PP.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : PP.Closed 𝒲)
include c
theorem top_mem (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
theorem pow_mem {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [pow_eq]
  exact Finset.inf_induction (c.top_mem ι) c.inf fun _ _ => c.comap _ _ h
end PP.Closed

namespace FiniteLengthSystem
variable {M : FiniteLengthSystem.{u} R} {𝒲 𝒲' : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 𝒲') (c : PP.Closed 𝒲) (c' : PP.Closed 𝒲')
include h c c'
theorem sup_inf_pow {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ 𝒲' Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (eq_of_le_of_length_le₂ (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
  have h₁ := length_modular₂ (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [← inf_inf_distrib_right, h.length_inf_pow c c' hS hU, h.length_inf_pow c c' hS' hU,
    h.length_inf_pow c c' (c.inf _ hS _ hS') hU] at h₁
  rw [h.length_inf_pow c c' (c.sup _ hS _ hS') hU, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (length_modular₂ S S')]
  exact le_of_eq (by ring)
theorem map_inf_pow (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ 𝒲' Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (eq_of_le_of_length_le₂ (le_inf (map_mono t inf_le_left) ((map_mono t inf_le_right).trans (map_pow_le t U)))
    ?_).symm
  have h₁ := length_eq_map_add_ker t (S ⊓ U.pow ι)
  rw [inf_right_comm, h.length_inf_pow c c' hS hU,
    h.length_inf_pow c c' (c.inf _ hS _ (c.comap t _ (c.bot κ))) hU, length_eq_map_add_ker t S] at h₁
  rw [h.length_inf_pow c c' (c.map t _ hS) hU]
  linarith
end Indep

theorem length_comap_eq (t : Matrix κ ι R) (B : M.Sub κ) : lg (M := M) (B.comap t) =
    lg (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (lg (⊤ : M.Sub ι) - lg (M := M) ((⊤ : M.Sub ι).map t)) := by
  rw [length_eq_map_add_ker t (B.comap t), map_comap, inf_eq_right.2 (comap_mono t bot_le), length_eq_map_add_ker t ⊤, top_inf_eq]
  ring

namespace FChain
variable (C : M.FChain)

def cellsCl (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.gr.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.cells S}
def grCl (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.gr.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.grMap ι S}

variable {C}
theorem cell_mem (c : PP.Closed 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.cell j S ∈ 𝒲 ι := c.sup _ (c.inf _ hS _ (c.pow_mem (hC _))) _ (c.pow_mem (hC _))

theorem closed_cellsCl (c : PP.Closed 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : PP.Closed (C.cellsCl 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.cells_eq_bot fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (cell_mem c hC j (hS j)) _ (cell_mem c hC j (hS' j)), C.cells_inf S S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (cell_mem c hC j (hS j)) _ (cell_mem c hC j (hS' j)), C.cells_sup S S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.pow_mem (hC _))), C.cells_map t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (cell_mem c hC j (hS j)), C.cells_comap t S⟩

theorem cell_tens_cell (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.cell j S).tens (C.cell j T) = (C.cell j S).tens T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨h₁, h₂⟩ := mem_tens_iff.1 hx
    choose y hy z hz e using fun i => mem_sup.1 (h₂ i)
    refine mem_sup.2 ⟨fun p => y p.1 p.2, mem_tens_iff.2 ⟨fun k => ?_, fun i => (hy i).1⟩, fun p => z p.1 p.2,
      mem_pow.2 fun p => mem_pow.1 (hz p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have : (fun i => y i k) = (fun i => x (i, k)) - fun i => z i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    rw [this]
    exact Submodule.sub_mem _ (h₁ k) (C.low_le_cell j S (mem_pow.2 fun i => mem_pow.1 (hz i) k))
  · obtain ⟨h₁, h₂⟩ := mem_tens_iff.1 hx
    exact mem_tens_iff.2 ⟨h₁, fun i => (le_sup_left : _ ≤ C.cell j T)
      ⟨h₂ i, mem_pow.2 fun k => mem_pow.1 (C.cell_le_up j S (h₁ k)) i⟩⟩
  · exact mem_tens_iff.2 ⟨fun k => C.low_le_cell j S (mem_pow.2 fun i => mem_pow.1 hx (i, k)),
      fun i => C.low_le_cell j T (mem_pow.2 fun k => mem_pow.1 hx (i, k))⟩

theorem cell_tens_inf_low (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.cell j S).tens T ⊓ C.low (ι × κ) j = (C.low ι j).tens T := ext_mem fun x => by
  simp only [mem_inf, mem_tens_iff]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨fun k => mem_pow.2 fun i => mem_pow.1 h₂ (i, k), h₁.2⟩, fun ⟨h₁, h₂⟩ =>
    ⟨⟨fun k => C.low_le_cell j S (h₁ k), h₂⟩, mem_pow.2 fun p => mem_pow.1 (h₁ p.2) p.1⟩⟩

theorem cells_tens_grMap (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.cells S).tens (C.grMap κ T) = C.cells fun j => (C.cell j (S j)).tens T := C.ext_cls fun x => by
  have e : ∀ j, C.cell j ((C.cell j (S j)).tens T) = (C.cell j (S j)).tens (C.cell j T) := fun j => by
    rw [cell_tens_cell, cell, inf_eq_left.2]
    exact fun y hy => mem_pow.2 fun p => mem_pow.1 (C.cell_le_up j _ ((mem_tens_iff.1 hy).1 p.2)) p.1
  rw [grMap_eq, mem_tens_iff, mem_cells]
  simp only [e, mem_tens_iff, forall_and]
  refine and_congr ?_ ?_ <;> rw [forall_comm]
  · exact forall_congr' fun k => C.mem_cells (x := fun i => x (i, k))
  · exact forall_congr' fun i => C.mem_cells (x := fun k => x (i, k))

variable (h : M.Indep 𝒲 𝒲') (c : PP.Closed 𝒲) (c' : PP.Closed 𝒲') (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem indep_gr : C.gr.Indep (C.cellsCl 𝒲) (C.grCl 𝒲') := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [cells_tens_grMap, length_cells_eq_sum, length_cells_eq_sum, length_grMap, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [length_cell_sub_length_low, cell_tens_inf_low, inf_eq_left.2, h _ (cell_mem c hC j (hS j)) _ hT, h _ (c.pow_mem (hC _)) _ hT,
    sub_mul]
  exact fun y hy => mem_pow.2 fun p => mem_pow.1 (C.cell_le_up j _ ((mem_tens_iff.1 hy).1 p.2)) p.1

include c'
theorem grMap_sup {S S' : M.Sub ι} (hS : S ∈ 𝒲' ι) (hS' : S' ∈ 𝒲' ι) :
    C.grMap ι (S ⊔ S') = C.grMap ι S ⊔ C.grMap ι S' := by
  rw [grMap_eq, grMap_eq, grMap_eq, cells_sup, ← cells_cell]
  congr 1
  funext j
  rw [cell, cell, cell, Indep.sup_inf_pow h.symm c' c hS hS' (hC _), sup_sup_distrib_right]
theorem grMap_inf {S S' : M.Sub ι} (hS : S ∈ 𝒲' ι) (hS' : S' ∈ 𝒲' ι) :
    C.grMap ι (S ⊓ S') = C.grMap ι S ⊓ C.grMap ι S' := by
  refine eq_of_le_of_length_le₂ ((C.grMap ι).monotone.map_inf_le S S') ?_
  have h₁ := length_modular₂ (C.grMap ι S) (C.grMap ι S')
  rw [← grMap_sup h c c' hC hS hS', length_grMap, length_grMap, length_grMap, ← length_modular₂ S S'] at h₁
  rw [length_grMap]
  linarith
theorem grMap_map (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲' ι) :
    C.grMap κ (S.map t) = (C.grMap ι S).map t := by
  rw [grMap_eq, grMap_eq, cells_map]
  refine C.cells_congr fun j => ?_
  rw [← Indep.map_inf_pow h.symm c' c t hS (hC _), cell, cell, inf_assoc, inf_idem]
theorem grMap_comap (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ 𝒲' κ) :
    C.grMap ι (S.comap t) = (C.grMap κ S).comap t := by
  refine eq_of_le_of_length_le₂ (C.cellDegen.le_comap t S) ?_
  rw [length_comap_eq, length_grMap, length_comap_eq, ← grMap_top, ← grMap_map h c c' hC t (c'.top_mem ι),
    ← grMap_inf h c c' hC (c'.map t _ (c'.top_mem ι)) hS, length_grMap, length_grMap, length_grMap]

theorem closed_grCl : PP.Closed (C.grCl 𝒲') where
  bot ι _ := ⟨⊥, c'.bot ι, C.grMap_bot.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (grMap_inf h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (grMap_sup h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (grMap_map h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (grMap_comap h c c' hC t hS).symm⟩

theorem cell_inf_cell_le (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ 𝒲' Unit) :
    C.cell j U ⊓ C.cell j V ≤ C.cell j (U ⊓ V) := by
  have h₁ : C.cell j U ⊓ C.cell j V ≤ C.cell j U ⊓ V ⊔ C.low Unit j := by
    refine (inf_le_inf_left _ (sup_le_sup_right inf_le_left _ : C.cell j V ≤ V ⊔ C.low Unit j)).trans ?_
    rw [inf_sup_assoc_of_le _ (C.low_le_cell j U)]
  have h₂ := h.sup_inf_pow c c' (c.inf _ hU _ (c.pow_mem (ι := Unit) (hC j.castSucc)))
    (c.pow_mem (ι := Unit) (hC j.succ)) hV
  rw [pow_unit V] at h₂
  refine h₁.trans (sup_le ?_ le_sup_right)
  rw [cell, h₂]
  exact sup_le_sup (inf_right_comm _ _ _).le inf_le_left

end FChain
end FiniteLengthSystem
end AbcFoundations
