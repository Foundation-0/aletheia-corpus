module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleGradedFiber.PoleOrderKey

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberBundle
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem gradedFiber_mono {𝔟 𝔟' : Subbundle₂ M} (h : 𝔟 ≤ 𝔟') (g : Matrix (Fin 2) (Fin 2) K) (c : Cells M) :
    𝔟.subbundleGradedFiber g c ≤ 𝔟'.subbundleGradedFiber g c :=
  iSup_mono fun _ => inf_le_inf_right _
    (sup_le_sup_right (map_mono _ (inf_le_inf_right _ (Subbundle₂.jet_mono h g _))) _)

theorem gradedFiber_const₃ (hg : g.det ≠ 0) (c : Cells M) (S : M.Sub Unit) : (Subbundle₂.const S).subbundleGradedFiber g c = c.grSub Unit S := by
  refine FiniteLengthSystem.eq_of_le_of_length_le₂ ?_ (by rw [length_gradedFiber hg, Subbundle₂.const_rk, c.length_grSub])
  rw [gradedFiber_eq_iSup, grSub_unit]
  refine iSup_le fun j => le_iSup_of_le (c.R - j) (inf_le_inf_right _ (le_of_elements_subset₂ fun w hw => ?_))
  obtain ⟨x, hx, hx', h⟩ := mem_cell.1 hw
  rw [Subbundle₂.const_jet S hg, mem_directSumSub] at hx
  exact mem_elements_sup_iff_sub.2 ⟨x j, mem_elements_inf₂.2 ⟨hx j, by simpa using hx' j⟩, h⟩

section Cells
variable {c c' : Cells M} {m : ℤ} (hz : c'.z = c.z.addConst m) (hz' : c'.z' = c.z'.addConst (-m))
include hz hz'

omit hz' in
private theorem st_shift (k : ℤ) : st c'.z k = st c.z (k - m) := by
  rw [hz, st, Fil.addConst_step, step_eq_st _ (Int.cast_sub k m).symm]

omit hz in
private theorem st_shift' (k : ℤ) : st c'.z' k = st c.z' (k + m) := by
  rw [hz', st, Fil.addConst_step, step_eq_st _ (m := k + m) (by simp)]

theorem fibre_shift (hg : g.det ≠ 0) (𝔟 : Subbundle₂ M) : fibre 𝔟 g c' = fibre 𝔟 g c := by
  have e : ∀ n N, win (st c'.z) n (N + m) = win (st c.z) n N := fun n N =>
    congrArg directSumSub (funext fun i => by rw [st_shift hz]; congr 1; ring)
  have e' : ∀ n N, diag c' n (N + m) = diag c n N := fun n N =>
    congrArg directSumSub (funext fun i => by simp only [st_shift hz, st_shift' hz']; congr 2 <;> ring)
  obtain ⟨N, n, h⟩ : ∃ (N : ℤ) (n : ℕ), (c.R ≤ N ∧ N + c.R < n) ∧ c'.R ≤ N + m ∧ N + m + c'.R < n :=
    ⟨c.R + c'.R + m.natAbs, 2 * (c.R + c'.R + m.natAbs) + 1, by omega⟩
  rw [← lead_sec 𝔟 hg h.1.1 h.1.2, ← lead_sec 𝔟 hg h.2.1 h.2.2, lead, lead, sec, sec, add_right_comm, e, e, e']

theorem grSub_swap_shift (S : M.Sub Unit) : (swap c').grSub Unit S = (swap c).grSub Unit S := by
  rw [grSub_unit, grSub_unit, ← (Equiv.addRight m).iSup_comp
    (g := fun k => ((S ⊓ st (swap c).z k) ⊔ st (swap c).z (k + 1)) ⊓ st (swap c).z' (-k))]
  refine iSup_congr fun k => ?_
  simp only [swap, st_shift hz, st_shift' hz', Equiv.coe_addRight, add_right_comm k 1 m, neg_add, sub_eq_add_neg]

theorem gradedFiber_shift (hg : g.det ≠ 0) (𝔟 : Subbundle₂ M) : 𝔟.subbundleGradedFiber g c' = 𝔟.subbundleGradedFiber g c := by
  rw [gradedFiber_eq_grSub, gradedFiber_eq_grSub, fibre_shift hz hz' hg, grSub_swap_shift hz hz']
end Cells

theorem gradedFiber_congr_range (hg : g.det ≠ 0) (𝔟 : Subbundle₂ M) {c c' : Cells M} (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    𝔟.subbundleGradedFiber g c' = 𝔟.subbundleGradedFiber g c :=
  gradedFiber_shift (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem gradedFiber_zero (hg : g.det ≠ 0) (𝔟 : Subbundle₂ M) {c : Cells M} (hz : c.z = 0) : 𝔟.subbundleGradedFiber g c = 𝔟.fib (zeroPt g) := by
  have hp : zeroPt g ≠ 0 := fun h => hg (by
    have h₀ : g 0 0 = 0 := congrArg Prod.snd h
    have h₁ : g 0 1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    simp [Matrix.det_fin_two, h₀, h₁])
  refine FiniteLengthSystem.eq_of_le_of_length_le₂ ?_ (by rw [length_gradedFiber hg, 𝔟.length_fiber_eq_rank hp])
  let c₀ : Cells M := ⟨c.z, c.z', 0, c.opp, hz ▸ IsIntegerLabel.zero⟩
  rw [← gradedFiber_congr_range hg 𝔟 (c := c) (c' := c₀) rfl rfl, gradedFiber_eq_iSup, ← 𝔟.jet_one hg]
  refine iSup_le fun j => inf_le_left.trans (le_of_elements_subset₂ fun w hw => ?_)
  obtain ⟨x, hx, -, h⟩ := mem_cell.1 hw
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [st_eq_bot c₀.int (by simp), mem_elements_bot₂, sub_eq_zero] at h
  exact mem_elements_map.2 ⟨x, hx, (act_coord (0 : Fin 1) x).trans h.symm⟩

section Triangular
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem act_tri_sub (h : ∀ k < i, y k ∈ U) : act M.W T y i - T i i • y i ∈ U := by
  rw [act_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => (lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)).elim (fun hi => U.smul_mem _ (h k hi)) ?_
  exact fun hi => by rw [hT i k hi, zero_smul]; exact U.zero_mem

private theorem act_tri_mem (h : ∀ k ≤ i, y k ∈ U) : act M.W T y i ∈ U := by
  rw [← sub_add_cancel (act M.W T y i) (T i i • y i)]
  exact U.add_mem (act_tri_sub hT fun k hk => h k hk.le) (U.smul_mem _ (h i le_rfl))
end Triangular

private theorem formMat_tri {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    formMat τ e i k = if (k : ℕ) ≤ i then τ 0 0 ^ (k : ℕ) * (rowLinearForm τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  rw [formMat, rowLinearForm, h, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp

private theorem cell_le_cell {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0) (hg : g.det ≠ 0)
    (𝔟 : Subbundle₂ M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.cell (τ * g) z R j ≤ 𝔟.cell g z R j := by
  have mono := 𝔟.jet_seq_mono (g := τ * g) (by simp [hτ, hg]) (2 * R + 1)
  refine sup_le (map_le_iff.2 ?_) le_sup_right
  rw [inf_comm, Subbundle₂.jet, RkLat.inf_iSup_of_directed mono.directed_le]
  refine iSup_le fun e₀ x' hx' => ?_
  obtain ⟨e, he, he₀⟩ : ∃ e, 2 * R + 1 ≤ e ∧ e₀ ≤ e := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨y, hy, rfl⟩ := mono he₀ hx'.2
  have hT : ∀ i k, i < k → formMat τ e i k = 0 := fun i k hi => by
    rw [formMat_tri h, ite_eq_right (by omega)]
  have hjj : formMat τ e (j.castLE he) (j.castLE he) ≠ 0 := by
    rw [Matrix.det_fin_two, h, zero_mul, sub_zero, mul_ne_zero_iff] at hτ
    simp [formMat_tri h, rowLinearForm, coeff_zero_eq_eval_zero, hτ]
  have hy' : ∀ k : Fin e, ∀ i : Fin (2 * R + 1), (k : ℕ) = i →
      y k ∈ (st z (R - i + if i < j then 1 else 0)).el := fun k i hk => by
    have := (mem_directSumSub _ _).1 hx'.1 i
    rw [act_trunc he, step_eq_st z (m := R - i + if i < j then 1 else 0)
      (by simp [apply_ite (Int.cast (R := ℝ))])] at this
    exact (Fin.ext hk : k = i.castLE he) ▸ this
  have jet : act M.W (trunc K (2 * R + 1) e) (act M.W (formMat τ e) y) ∈ (𝔟.jet g (2 * R + 1)).1 :=
    le_iSup (fun e => ((𝔟.b e).comap (formMat g e)).map (trunc K (2 * R + 1) e)) e
      ⟨_, by rwa [SetLike.mem_coe, mem_comap, act_act, ← formMat_mul], rfl⟩
  rw [mem_comap, mem_iff_mem_elements, act_coord, act_trunc he]
  rw [act_trunc he] at jet
  refine mem_cell.2 ⟨_, Submodule.smul_mem _ (formMat τ e (j.castLE he) (j.castLE he))⁻¹ jet, fun i => ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (act_tri_mem hT fun k hk => ?_)
    have hk' : (k : ℕ) ≤ i := hk
    refine elements_mono₃ (st_anti z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs <;> omega
  · beta_reduce
    rw [sub_mem_comm_iff, ← inv_smul_smul₀ hjj (y (j.castLE he)), Pi.smul_apply, ← smul_sub]
    refine Submodule.smul_mem _ _ (act_tri_sub hT fun k hk => ?_)
    have hk' : (k : ℕ) < j := hk
    refine elements_mono₃ (st_anti z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs
    omega

theorem gradedFiber_congr_row (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : Subbundle₂ M) (c : Cells M) : 𝔟.subbundleGradedFiber g' c = 𝔟.subbundleGradedFiber g c := by
  refine FiniteLengthSystem.eq_of_le_of_length_le₂ ?_ (by rw [length_gradedFiber hg, length_gradedFiber hg'])
  have e : g' * g⁻¹ * g = g' := Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit
  have tri : (g' * g⁻¹) 0 1 = 0 := by
    have one : (g * g⁻¹) 0 1 = 0 := by rw [Matrix.mul_nonsing_inv g hg.isUnit]; simp
    rw [Matrix.mul_apply] at one ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, one, mul_zero]
  rw [← e]
  refine iSup_mono fun j => inf_le_inf_right _ (cell_le_cell tri (fun h₀ => hg' ?_) hg 𝔟 c.z j)
  rw [← e, Matrix.det_mul, h₀, zero_mul]

end HarderNarasimhan.GradedFiberBundle
end AbcFoundations
