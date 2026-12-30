module

public import AbcConjecture.Foundations.Places.PointedProduct.Independence
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
public import AbcConjecture.Foundations.Places.JoinDegree.Graded

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u
open PP PP.Sub HCone

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι : Type} [Fintype ι]
namespace FChain
variable (C : M.FChain)

theorem length_cells_eq (S : Fin C.n → M.Sub ι) :
    lg (M := C.gr) (C.cells S) = ∑ j, (lg (S j ⊓ C.up ι j) - lg (S j ⊓ C.low ι j)) := by
  simp only [length_cells_eq_sum, length_cell_sub_length_low]

theorem length_cells_sub_le {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    lg (M := C.gr) (C.cells S) - lg (M := C.gr) (C.cells S') ≤ ∑ j, (lg (S j) - lg (S' j)) := by
  rw [length_cells_eq, length_cells_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h₁ := ValLat.val_inf_sub_le (C.up ι j) (h j)
  have h₂ := length_mono₂ (inf_le_inf_right (C.low ι j) (h j))
  simp only [val_eq_length, inf_comm (C.up ι j)] at h₁
  linarith

theorem isFil_sh (c : Fin C.n → ℝ) (y : M.F) :
    IsFil (L := C.gr.Sub Unit) fun a => C.cells fun j => y.step (a + c j) := by
  refine Fil.isFil_of_dominated (fun j => y.addConst (-c j))
    (fun a b h => C.cells_mono fun j => C.cell_mono j (y.anti (by linarith)))
    (fun a b h => ?_) (fun a => ?_) fun a => ?_
  · simpa [val_eq_length] using C.length_cells_sub_le fun j => y.anti (by linarith : a + c j ≤ b + c j)
  · simpa [val_eq_length, C.cells_eq_bot, length_bot₂] using
      C.length_cells_sub_le (S := fun j => y.step (a + c j)) (S' := fun _ => ⊥) fun j => bot_le
  · simpa [val_eq_length, C.cells_eq_top, AbcFoundations.mass] using
      C.length_cells_sub_le (S' := fun j => y.step (a + c j)) (S := fun _ => ⊤) fun j => le_top

def sh (c : Fin C.n → ℝ) (y : M.F) : C.gr.F := Fil.of _ (C.isFil_sh c y)
theorem sh_step (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.sh c y).step a = C.cells fun j => y.step (a + c j) := rfl
theorem grFil_step (y : M.F) (a : ℝ) : (C.grFil y).step a = C.grMap Unit (y.step a) := rfl
theorem sh_zero (y : M.F) : C.sh 0 y = C.grFil y := by
  ext1
  funext a
  simp [sh_step, grFil_step, grMap_eq]
theorem grFil_smul (t : ℝ≥0) (y : M.F) : C.grFil (t • y) = t • C.grFil y := Fil.mapVal_smul _ _ _ t y
theorem mean_grFil (y : M.F) : (C.grFil y).mean = y.mean := Fil.mean_mapVal _ _ _ y
theorem law_grFil (y : M.F) : (C.grFil y).law = y.law := Fil.law_mapVal _ _ _ y
theorem nrm_grFil (y : M.F) : nrm (C.grFil y) = nrm y := (Fil.inner_le_mapVal _ _ _ y y).2
theorem dist_grFil_le (y y' : M.F) : dist (C.grFil y) (C.grFil y') ≤ dist y y' := by
  simpa [grFil] using (Fil.mapVal_lip _ _ _).dist_le_mul y y'

def level (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (lg (C.up Unit j) - lg (C.low Unit j))

private theorem mean_sh_eq (c : Fin C.n → ℝ) (y : M.F) : (C.sh c y).mean =
    ∑ j, (ip (Fil.ind (C.up Unit j)) y - ip (Fil.ind (C.low Unit j)) y) - C.level c := by
  have hm : AbcFoundations.mass (C.gr.Sub Unit) = ∑ j, (lg (C.up Unit j) - lg (C.low Unit j)) := by
    rw [AbcFoundations.mass, ← C.cells_eq_top (S := fun _ => ⊤) fun _ => le_top, val_eq_length, length_cells_eq]
    simp only [top_inf_eq]
  have int := fun (S : M.Sub Unit) j => Fil.integrable_val_inf_step S (y.addConst (-c j))
  have e : ∀ a, val ((C.sh c y).step a) - (if a ≤ 0 then AbcFoundations.mass (C.gr.Sub Unit) else 0) =
      ∑ j, ((val (C.up Unit j ⊓ (y.addConst (-c j)).step a) - if a ≤ 0 then val (C.up Unit j) else 0) -
        (val (C.low Unit j ⊓ (y.addConst (-c j)).step a) - if a ≤ 0 then val (C.low Unit j) else 0)) := fun a => by
    rw [sh_step, val_eq_length, length_cells_eq, hm]
    simp only [val_eq_length, Fil.addConst_step, sub_neg_eq_add, inf_comm (y.step _)]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [sub_zero]
  rw [Fil.mean_eq_integral_step]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => by exact (int _ j).sub (int _ j), level, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (int _ j) (int _ j), ← Fil.inner_ind_eq_integral₂, ← Fil.inner_ind_eq_integral₂, Fil.inner_addConst_right,
    Fil.inner_addConst_right, Fil.mean_ind, Fil.mean_ind, val_eq_length, val_eq_length]
  ring

theorem mean_sh (c : Fin C.n → ℝ) (y : M.F) : (C.sh c y).mean = y.mean - C.level c := by
  have h := C.mean_sh_eq 0 y
  rw [sh_zero, mean_grFil] at h
  rw [mean_sh_eq, h]
  simp [level]

theorem sh_box (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.cell j (y.step a) ⊓ C.cell j (z.step b) ≤ C.cell j (y.step a ⊓ z.step b)) :
    C.sh c y ⊞₂ C.sh c' z = C.sh (c + c') (y ⊞₂ z) := by
  refine Fil.box_eq_of_levels (fun a b => ?_) (le_of_eq ?_)
  · rw [sh_step, sh_step, sh_step, cells_inf, ← C.cells_cell fun j => (y ⊞₂ z).step _]
    refine C.cells_mono fun j => C.cell_mono j ((h j _ _).trans (C.cell_mono j ?_))
    rw [show a + b + (c + c') j = a + c j + (b + c' j) by rw [Pi.add_apply]; ring]
    exact Fil.inf_le_box_step y z _ _
  · simp only [mean_sh, Fil.mean_box, level, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem sh_zero_box (c c' : Fin C.n → ℝ) (y : M.F) : C.sh c 0 ⊞₂ C.sh c' y = C.sh (c + c') y := by
  rw [C.sh_box c c', zero_box]
  intro j a b
  rw [Fil.zero_step]
  split_ifs
  · rw [top_inf_eq]; exact inf_le_right
  · rw [bot_inf_eq]; exact inf_le_left

theorem dist_sh_le (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.sh c y) (C.sh c y') ≤ dist y y' := by
  have e : ∀ y, C.sh c y = C.sh c 0 ⊞₂ C.grFil y := fun y => by rw [← sh_zero, sh_zero_box, add_zero]
  rw [e y, e y']
  exact (dist_box _ _ _ _).trans (by simpa using C.dist_grFil_le y y')

theorem sh_eq_zero {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.sh c z = 0 := by
  ext1
  funext a
  rw [sh_step, Fil.zero_step]
  split_ifs with ha
  · exact C.cells_eq_top fun j => (pow_unit _).trans_le (h j _ (by linarith))
  · exact C.cells_eq_bot fun j => (h' j _ (by linarith [not_le.1 ha])).trans_eq (pow_unit _).symm

end FChain

theorem exists_chain_near (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.FChain) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ nrm (C.sh c V) ≤ η := by
  obtain ⟨n, hn⟩ := ((Fil.tendsto_dist_clip V).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(AbcFoundations.mass (M.Sub Unit)) + 1 := by positivity
  set δ := η / 2 / (√(AbcFoundations.mass (M.Sub Unit)) + 1) with hδ'
  have hδ : 0 < δ := by positivity
  set Z := (V.clip n).round δ 0 hδ with hZ
  have near : dist V Z ≤ η := by
    have h₁ := dist_triangle V (V.clip n) Z
    have h₂ := Fil.dist_round (θ := 0) hδ (V.clip n)
    have h₃ : δ * √(AbcFoundations.mass (M.Sub Unit)) ≤ η / 2 := by
      rw [hδ', div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
    linarith
  have step : ∀ a, Z.step a = (V.clip n).step (δ * ⌈a / δ⌉) := fun a => by simp [hZ]
  have grid : ∀ k : ℤ, Z.step (δ * k) = (V.clip n).step (δ * k) := fun k => by
    rw [step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  obtain ⟨r, hr⟩ := exists_nat_ge ((n : ℝ) / δ)
  rw [div_le_iff₀ hδ] at hr
  let C : M.FChain :=
    { n := 2 * r + 1
      c j := Z.step (δ * ((j : ℤ) - r : ℤ))
      anti i j h := Z.anti (by have : (i : ℕ) ≤ j := h; gcongr)
      first := by
        rw [grid]
        exact (Fil.within_clip_self V n).low _ (by simp; linarith)
      last := by
        rw [grid]
        exact (Fil.within_clip_self V n).high _ (by simp; linarith) }
  refine ⟨C, fun j => δ * ((j : ℤ) - r : ℤ), fun j => ?_, ?_⟩
  · change Z.step _ = ⊤ ∨ Z.step _ = ⊥ ∨ ∃ a, Z.step _ = V.step a
    rw [grid, Fil.step_clip_eq_ite]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  · rw [nrm, ← C.sh_eq_zero (z := Z) (fun j a ha => Z.anti ha) fun j a ha => ?_]
    · exact (C.dist_sh_le _ _ _).trans near
    · change Z.step a ≤ Z.step (δ * (((j : ℕ) + 1 : ℕ) - r : ℤ))
      rw [grid, step]
      refine (V.clip n).anti (mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) hδ.le)
      have : ((j : ℤ) - r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rwa [lt_div_iff₀' hδ])
      push_cast
      omega

end FiniteLengthSystem
end AbcFoundations
