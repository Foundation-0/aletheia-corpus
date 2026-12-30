module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleGradedFiber.LeadingTerms

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberBundle
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : Subbundle₂ M}

theorem mem_cell {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.cell g z R j).el ↔ ∃ x ∈ (𝔟.jet g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (st z (R - i + if i < j then 1 else 0)).el) ∧
        w - x j ∈ (st z (R - j + 1)).el := by
  have e : ∀ i : Fin (2 * R + 1), z.step (R - i + if (i : ℕ) < j then 1 else 0) =
      st z (R - i + if i < j then 1 else 0) := fun i => step_eq_st z (by simp [apply_ite (Int.cast (R := ℝ))])
  rw [Subbundle₂.cell, step_eq_st z (m := R - j + 1) (by simp), mem_elements_sup_iff_sub]
  simp only [e, mem_elements_map, act_coord]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx.1, (mem_directSumSub _ x).1 hx.2, h⟩
  · rintro ⟨x, hx, hx', h⟩
    exact ⟨_, ⟨x, ⟨hx, (mem_directSumSub _ x).2 hx'⟩, rfl⟩, h⟩

theorem succ_le_cell (𝔟 : Subbundle₂ M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    st z (R - j + 1) ≤ 𝔟.cell g z R j := (step_eq_st z (by simp)).ge.trans le_sup_right

theorem cell_le (𝔟 : Subbundle₂ M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.cell g z R j ≤ st z (R - j) := le_of_elements_subset₂ fun w hw => by
  obtain ⟨x, -, hx, h⟩ := mem_cell.1 hw
  rw [← sub_add_cancel w (x j)]
  exact Submodule.add_mem _ (elements_mono₃ (st_anti z (by omega)) h) (by simpa using hx j)

theorem gradedFiber_eq_iSup (𝔟 : Subbundle₂ M) (g : Matrix (Fin 2) (Fin 2) K) (c : Cells M) :
    𝔟.subbundleGradedFiber g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.cell g c.z c.R j ⊓ st c.z' (-(c.R - j)) :=
  iSup_congr fun j => by rw [step_eq_st c.z' (m := -(c.R - j)) (by simp)]

variable {c : Cells M}

theorem mem_fibre {w : M.W} : w ∈ (fibre 𝔟 g c).el ↔ ∃ x ∈ (𝔟.jet g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (st c.z (c.R - i)).el) ∧ leadingElement c _ c.R x = w :=
  (mem_lead (sections_le_window _ _)).trans
    ⟨fun ⟨x, hx, e⟩ => ⟨x, hx.1, mem_jetWindow_iff.1 hx.2, e⟩, fun ⟨x, hx, hx', e⟩ => ⟨x, ⟨hx, mem_jetWindow_iff.2 hx'⟩, e⟩⟩

private theorem cell_le_grSub (j : Fin (2 * c.R + 1)) :
    𝔟.cell g c.z c.R j ⊓ st c.z' (-(c.R - j)) ≤ (swap c).grSub Unit (fibre 𝔟 g c) := by
  rw [grSub_unit]
  refine le_iSup_of_le (-(c.R - j)) (le_of_elements_subset₂ fun w hw => ?_)
  have hw₀ : w ∈ (st c.z (c.R - j)).el := elements_mono₃ (cell_le 𝔟 g c.z j) hw.1
  obtain ⟨x, hx, hx', h⟩ := mem_cell.1 hw.1
  have ht : leadingElement c _ c.R x ∈ (st c.z' (-(c.R - j))).el := mem_st'_iff.2 fun l hl => by
    rcases lt_or_ge (c.R : ℤ) l with hR | hR
    · exact cellProj_eq_zero_of_lt hR _
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * c.R + 1), l = c.R - i := ⟨⟨(c.R - l).toNat, by omega⟩, by simp; omega⟩
      rw [cellProj_leadingElement]
      exact mem_st_iff.1 (hx' i) _ (by rw [ite_eq_left (by omega)]; omega)
  have e : pr c (c.R - j) (leadingElement c _ c.R x) = w := by
    rw [cellProj_leadingElement, ← cellProjection_eq_self hw₀ hw.2, eq_comm, ← sub_eq_zero, ← map_sub]
    exact mem_st_iff.1 h _ (by omega)
  refine mem_elements_inf₂.2 ⟨mem_elements_sup_iff_sub.2 ⟨_, mem_elements_inf₂.2 ⟨mem_fibre.2 ⟨x, hx, fun i => ?_, rfl⟩, ht⟩, ?_⟩, ?_⟩
  · exact elements_mono₃ (st_anti _ (by split_ifs <;> omega)) (hx' i)
  · rw [← e, sub_mem_comm_iff, show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
    exact sub_cellProjection_mem_opposite ht
  · rwa [neg_neg]

private theorem grSub_le_gradedFiber : (swap c).grSub Unit (fibre 𝔟 g c) ≤ 𝔟.subbundleGradedFiber g c := by
  rw [grSub_unit, gradedFiber_eq_iSup]
  refine iSup_le fun m => le_of_elements_subset₂ fun w hw => ?_
  obtain ⟨m, rfl⟩ := neg_surjective m
  obtain ⟨t, ht, h⟩ := mem_elements_sup_iff_sub.1 hw.1
  have hw₀ : w ∈ (st c.z m).el := neg_neg m ▸ hw.2
  have ht₀ : t ∈ (st c.z' (-m)).el := ht.2
  replace h : w - t ∈ (st c.z' (-(m - 1))).el := by rwa [neg_sub, sub_eq_neg_add]
  have hw₁ : w ∈ (st c.z' (-m)).el := by
    rw [← sub_add_cancel w t]
    exact Submodule.add_mem _ (elements_mono₃ (st_anti _ (by omega)) h) ht₀
  by_cases hm : m < -c.R ∨ c.R < m
  · rw [← cellProjection_eq_self hw₀ hw₁, hm.elim (cellProj_eq_zero_of_gt · w) (cellProj_eq_zero_of_lt · w)]
    exact Submodule.zero_mem _
  obtain ⟨j, rfl⟩ : ∃ j : Fin (2 * c.R + 1), m = c.R - j := ⟨⟨(c.R - m).toNat, by omega⟩, by simp; omega⟩
  obtain ⟨x, hx, hx', rfl⟩ := mem_fibre.1 ht.1
  refine elements_mono₃ (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.cell g c.z c.R j ⊓ st c.z' (-(c.R - j))) j)
    (mem_elements_inf₂.2 ⟨mem_cell.2 ⟨x, hx, fun i => ?_, ?_⟩, hw₁⟩)
  · split_ifs with hi
    · have := sub_cellProjection_mem (hx' i)
      rwa [← cellProj_leadingElement, mem_st'_iff.1 ht₀ _ (by omega), sub_zero] at this
    · simpa using hx' i
  · have e : pr c (c.R - j) (x j) = w := by
      rw [← cellProj_leadingElement, ← cellProjection_eq_self hw₀ hw₁, eq_comm, ← sub_eq_zero, ← map_sub]
      exact mem_st'_iff.1 h _ (by omega)
    rw [← e, sub_mem_comm_iff]
    exact sub_cellProjection_mem (hx' j)

theorem gradedFiber_eq_grSub (𝔟 : Subbundle₂ M) (g : Matrix (Fin 2) (Fin 2) K) (c : Cells M) :
    𝔟.subbundleGradedFiber g c = (swap c).grSub Unit (fibre 𝔟 g c) :=
  le_antisymm ((gradedFiber_eq_iSup 𝔟 g c).trans_le (iSup_le cell_le_grSub)) grSub_le_gradedFiber

theorem length_gradedFiber (hg : g.det ≠ 0) (𝔟 : Subbundle₂ M) (c : Cells M) : FiniteLengthSystem.lg (𝔟.subbundleGradedFiber g c) = 𝔟.rk := by
  rw [gradedFiber_eq_grSub, Cells.length_grSub, length_fibre_cells_eq_rank 𝔟 hg]

theorem keeps_gradedFiber (𝔟 : Subbundle₂ M) (g : Matrix (Fin 2) (Fin 2) K) (c : Cells M) :
    Fil.KeepsSub c.z c.z' (𝔟.subbundleGradedFiber g c) := by
  rw [gradedFiber_eq_grSub]
  exact keepsSub_swap.1 ((swap c).keeps_grSub _)

theorem gradedFiber_inf_sup (𝔟 : Subbundle₂ M) (g : Matrix (Fin 2) (Fin 2) K) (c : Cells M) (j : Fin (2 * c.R + 1)) :
    (𝔟.subbundleGradedFiber g c ⊓ st c.z (c.R - j)) ⊔ st c.z (c.R - j + 1) = 𝔟.cell g c.z c.R j := by
  have part : 𝔟.subbundleGradedFiber g c ≤ (𝔟.cell g c.z c.R j).comapEnd (idem c (c.R - j)) := by
    rw [gradedFiber_eq_iSup]
    refine iSup_le fun i => le_of_elements_subset₂ fun w hw => mem_elements_comapEnd.2 ?_
    rw [idem_apply, ← cellProjection_eq_self (elements_mono₃ (cell_le 𝔟 g c.z i) hw.1) hw.2]
    rcases eq_or_ne j i with rfl | h
    · rw [cellProj_cellProj_self, cellProjection_eq_self (elements_mono₃ (cell_le 𝔟 g c.z j) hw.1) hw.2]
      exact hw.1
    · rw [cellProj_cellProj_of_ne c (by omega)]
      exact Submodule.zero_mem _
  refine le_antisymm (sup_le (le_of_elements_subset₂ fun w hw => ?_) (succ_le_cell 𝔟 g c.z c.R j)) (le_of_elements_subset₂ fun w hw => ?_)
  · rw [← sub_add_cancel w (pr c (c.R - j) w)]
    exact Submodule.add_mem _ (elements_mono₃ (succ_le_cell 𝔟 g c.z c.R j) (sub_cellProjection_mem hw.2)) (elements_mono₃ part hw.1)
  · have h := sub_cellProjection_mem (elements_mono₃ (cell_le 𝔟 g c.z j) hw)
    refine mem_elements_sup_iff_sub.2 ⟨_, mem_elements_inf₂.2 ⟨?_, proj_mem₂ c _ w⟩, h⟩
    rw [gradedFiber_eq_iSup]
    refine elements_mono₃ (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.cell g c.z c.R j ⊓ st c.z' (-(c.R - j))) j)
      (mem_elements_inf₂.2 ⟨?_, cellProj_mem_step_neg c _ w⟩)
    rw [← sub_sub_cancel w (pr c (c.R - j) w)]
    exact Submodule.sub_mem _ hw (elements_mono₃ (succ_le_cell 𝔟 g c.z c.R j) h)

end HarderNarasimhan.GradedFiberBundle
end AbcFoundations
