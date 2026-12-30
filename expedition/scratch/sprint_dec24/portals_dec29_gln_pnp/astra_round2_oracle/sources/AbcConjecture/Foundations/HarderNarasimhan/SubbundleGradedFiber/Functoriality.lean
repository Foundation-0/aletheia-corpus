module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleGradedFiber.Laws

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberBundle
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)

private theorem hom_app_directSumSub {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (directSumSub A) = directSumSub (M := N) fun j => φ.app Unit (A j) := by
  rw [directSumSub, directSumSub, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact (φ.app_finsetInf _ _).trans (congrArg _ (funext fun _ => φ.app_comap _ _))

private theorem app_iSup {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.app_finsetSup _ _

theorem gradedFiber_hom (hg : g.det ≠ 0) (𝔟 : Subbundle₂ M) (c : Cells M)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) (c' : Cells N)
    (hz : c'.z = FiniteLengthSystem.mapFiltration₂ φ hφ c.z) (hz' : c'.z' = FiniteLengthSystem.mapFiltration₂ φ hφ c.z') :
    (𝔟.hom φ).subbundleGradedFiber g c' = φ.app Unit (𝔟.subbundleGradedFiber g c) := by
  have step : ∀ a, c'.z.step a = φ.app Unit (c.z.step a) := fun a => by rw [hz]; rfl
  have step' : ∀ a, c'.z'.step a = φ.app Unit (c.z'.step a) := fun a => by rw [hz']; rfl
  have int : IsIntegerLabel c'.z c.R :=
    ⟨c'.int.1, by rw [step, c.int.2.1, φ.app_top], by rw [step, c.int.2.2, φ.app_bot]⟩
  rw [← gradedFiber_congr_range hg _ (c := c') (c' := ⟨c'.z, c'.z', c.R, c'.opp, int⟩) rfl rfl, Subbundle₂.subbundleGradedFiber, Subbundle₂.subbundleGradedFiber, app_iSup]
  simp only [Subbundle₂.cell, step, step', φ.app_inf, φ.app_sup, φ.app_map, hom_app_directSumSub, 𝔟.hom_jet φ hφ]
end Hom

private theorem st_smul_le {z : M.F} {R : ℕ} (hz : IsIntegerLabel z R) {q : ℕ} (hq : 0 < q) {k a : ℤ}
    (h : q * (a - 1) < k) : st ((q : ℝ≥0) • z) k ≤ st z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [st, Fil.smul_step (Nat.cast_ne_zero.2 hq.ne'), hz.1]
  refine st_anti z (Int.lt_add_one_iff.1 (sub_lt_iff_lt_add.1 (Int.lt_ceil.2 ?_)))
  rw [NNReal.coe_natCast, lt_div_iff₀ hq', mul_comm]
  exact_mod_cast h

private theorem act_pick_apply {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : act M.W (pick K q r e) x j = x k := by
  rw [act_apply, Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), pick, ite_eq_left h, one_smul]
  rw [pick, ite_eq_right fun e => hi (Fin.ext (e.trans h.symm)), zero_smul]

private theorem mem_jet_of_pull (hg : g.det ≠ 0) (𝔟 : Subbundle₂ M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (Fam.pull q (𝔟.jet g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.jet g (2 * R + 1)).1 := by
  have le : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    exact le_of_eq (by simp only [add_mul, Nat.sub_zero, Nat.add_right_comm _ 1 q, Nat.add_sub_cancel]; ring)
  rw [← 𝔟.jet_trunc hg le]
  refine ⟨_, iInf_le (fun r : Fin q => (𝔟.jet g _).comap (pick K q r (2 * (q * R) + 1))) ⟨0, hq⟩ hx, ?_⟩
  rw [act_trunc le]
  exact funext fun i => act_pick_apply x _ _ (hf i)

theorem gradedFiber_pull (𝔟 : Subbundle₂ M) (c : Cells M) (Λ : Lev K) (s : OnePoint K) :
    (𝔟.pull Λ).subbundleGradedFiber (nodeMat s) (c.smul Λ.q) = 𝔟.subbundleGradedFiber (nodeMat (Λ.up 1 s)) c := by
  have hg : ∀ s : OnePoint K, (nodeMat s).det ≠ 0 := fun s => by rw [det_nodeMat]; exact one_ne_zero
  refine FiniteLengthSystem.eq_of_le_of_length_le₂ ?_ (by rw [length_gradedFiber (hg _), length_gradedFiber (hg _), (𝔟.pull_rank_degree Λ).1])
  have hq : (0 : ℤ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hR : ((c.smul Λ.q).R : ℤ) = Λ.q * c.R := Nat.cast_mul _ _
  rw [gradedFiber_eq_iSup, gradedFiber_eq_iSup]
  refine iSup_le fun j' => le_of_elements_subset₂ fun w hw => ?_
  by_cases hj : Λ.q ∣ j'
  · have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * i < 2 * (Λ.q * c.R) + 1 := fun i => by
      have := Nat.mul_le_mul_left Λ.q (Nat.lt_succ_iff.1 i.2)
      linarith
    obtain ⟨j, hj⟩ := hj
    have hjR : j < 2 * c.R + 1 := by
      have : Λ.q * j ≤ Λ.q * (2 * c.R) := by
        linarith [Nat.lt_succ_iff.1 (show (j' : ℕ) < 2 * (Λ.q * c.R) + 1 from j'.2)]
      exact Nat.lt_succ_iff.2 (Nat.le_of_mul_le_mul_left this Λ.q_pos)
    obtain rfl : j' = ⟨Λ.q * j, hf ⟨j, hjR⟩⟩ := Fin.ext hj
    obtain ⟨x, hx, hx', h⟩ := mem_cell.1 hw.1
    rw [𝔟.pull_jet] at hx
    refine elements_mono₃ (le_iSup (fun j : Fin (2 * c.R + 1) =>
      𝔟.cell (nodeMat (Λ.up 1 s)) c.z c.R j ⊓ st c.z' (-(c.R - j))) ⟨j, hjR⟩) (mem_elements_inf₂.2 ⟨mem_cell.2
        ⟨_, mem_jet_of_pull (hg _) 𝔟 Λ.q_pos hx (fun i => ⟨_, hf i⟩) fun _ => rfl, fun i => ?_, ?_⟩, ?_⟩)
    · refine elements_mono₃ (st_smul_le c.int Λ.q_pos ?_) (hx' ⟨_, hf i⟩)
      simp only [hR, Fin.lt_def, Nat.mul_lt_mul_left Λ.q_pos, Nat.cast_mul]
      split_ifs <;> linarith
    · refine elements_mono₃ (st_smul_le c.int Λ.q_pos ?_) h
      simp only [hR, Nat.cast_mul]
      linarith
    · refine elements_mono₃ (st_smul_le c.int' Λ.q_pos ?_) hw.2
      simp only [hR, Nat.cast_mul]
      linarith
  · have h₀ : (Λ.q : ℤ) * (j' / Λ.q : ℕ) + (j' % Λ.q : ℕ) = j' := by exact_mod_cast Nat.div_add_mod j' Λ.q
    have h₁ : (0 : ℤ) < (j' % Λ.q : ℕ) := Nat.cast_pos.2 (Nat.emod_pos_of_not_dvd hj)
    have h₂ : ((j' % Λ.q : ℕ) : ℤ) < Λ.q := Nat.cast_lt.2 (Nat.mod_lt _ Λ.q_pos)
    rw [eq_zero_of_mem (c := c) (m := c.R - (j' / Λ.q : ℕ) - 1)
      (elements_mono₃ (st_smul_le c.int Λ.q_pos (by linarith)) (elements_mono₃ (cell_le _ _ _ j') hw.1))
      (elements_mono₃ (st_smul_le c.int' Λ.q_pos (by linarith)) hw.2)]
    exact Submodule.zero_mem _

end HarderNarasimhan.GradedFiberBundle
end AbcFoundations
