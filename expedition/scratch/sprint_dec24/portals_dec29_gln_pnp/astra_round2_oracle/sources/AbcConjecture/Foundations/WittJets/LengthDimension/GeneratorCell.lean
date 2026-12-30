module

public import AbcConjecture.Foundations.WittJets.LengthDimension.Kernel
import AbcConjecture.Foundations.WittJets.LengthDimension.GeneratorCell.BoxLengths
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem BlockActionData.cell_le (S : BlockActionData dep) (t : WittPolynomials.Var dep → ℕ) {a : WittPolynomials.Mon dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.DegreeCeiling) :
    lg (S.cell t) - lg (S.cell t ⊓ S.ker) ≤ lg (S.cell (t + a)) := by
  have rank := length_eq_mapEnd_add_inf_ker (S.h.μ (MvPolynomial.monomial a 1)) (S.cell t)
  have image := length_mono₂ ((S.moves_μ a).cell t)
  have kernel := length_mono₂ (inf_le_inf_left (S.cell t) (S.ker_μ_le h))
  linarith

namespace GeneratorCell
variable (S : BlockActionData dep)

private theorem cell_le_of_mem {t t' : WittPolynomials.Var dep → ℕ} (ht : t ∈ cells (mesh S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ cells (mesh S) (3 * S.P.Δ) S.P.Δ) : lg (S.cell t) - lg (S.cell t ⊓ S.ker) ≤ lg (S.cell t') := by
  rw [mem_cells (one_le_mesh S)] at ht ht'
  have pos : ∀ β, 0 < mesh S β := fun β => one_pos.trans_le (one_le_mesh S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.cell_le t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.DegreeCeiling * mesh S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, Δ_le_N S, S.Δ_ge, show S.P.N ≤ S.DegreeCeiling from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.DegreeCeiling := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

private theorem sum_mass (a : ℝ) :
    ∑ t ∈ cells (mesh S) a S.P.Δ, lg (S.cell t) = lg (S.m.a.G.sub (boxSet S a)) := by
  simpa only [top_inf_eq] using (length_inf_boxSet_eq_sum_cells (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem sum_ker : ∑ t ∈ cells (mesh S) (2 * S.P.Δ) S.P.Δ, lg (S.cell t ⊓ S.ker) ≤
    5 * Fintype.card (WittPolynomials.Var dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep)) := by
  simp only [inf_comm _ S.ker]
  rw [← length_inf_boxSet_eq_sum_cells S.graded_ker]
  refine le_trans (length_mono₂ (inf_le_inf_left _ (S.m.a.G.sub_mono ?_))) S.kernel
  intro d hd _ β
  linarith [(degree_bounds_of_mem_boxSet hd β).2, Δ_le_N S, S.Δ_ge, show S.P.N ≤ S.DegreeCeiling from Nat.le_ceil _]

private theorem card_le {a : ℝ} (ha : 0 ≤ a) : (cells (mesh S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WittPolynomials.Var dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) * S.BlockPowerProduct := by
  refine (card_cells_le (one_le_mesh S) ha (by linarith [S.Δ_ge])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (add_pow_le (by linarith [S.Δ_ge]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.big]) (by linarith [card_mul_le S, card_mul_nonneg S, S.ok.ε_pos])) S.blockPowerProduct_pos.le

private theorem le_card {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WittPolynomials.Var dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) * S.BlockPowerProduct ≤
      (cells (mesh S) a S.P.Δ).card := by
  refine le_trans ?_ (le_card_cells (one_le_mesh S) ha (by linarith [S.Δ_ge]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_sub_pow _ (by linarith [S.Δ_ge]) (by linarith [ε_le S])
    (by linarith [S.ok.big])) S.blockPowerProduct_pos.le

private theorem exists_cell {η : ℝ} (hη : η = (13 * Fintype.card (WittPolynomials.Var dep) + 1) * S.P.ε) :
    ∃ t ∈ cells (mesh S) (2 * S.P.Δ) S.P.Δ, |lg (S.cell t) - S.P.r / S.BlockPowerProduct| ≤ 5 * η * (S.P.r / S.BlockPowerProduct) ∧
      lg (S.cell t ⊓ S.ker) ≤ 5 * η * (S.P.r / S.BlockPowerProduct) := by
  have hΔ := S.Δ_ge
  have hN := Δ_le_N S
  have hb := card_mul_le S
  have hb₀ := card_mul_nonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) * S.BlockPowerProduct := mul_pos (pow_pos (by linarith) _) S.blockPowerProduct_pos
  have total : S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) * S.BlockPowerProduct * (S.P.r / S.BlockPowerProduct) =
      S.P.r * S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) := by field_simp [S.blockPowerProduct_pos.ne']
  have up : 1 + 2 * Fintype.card (WittPolynomials.Var dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WittPolynomials.Var dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WittPolynomials.Var dep) * S.BlockPowerProduct) ≤ (cells (mesh S) a S.P.Δ).card :=
    fun a ha => by linarith [le_card S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine exists_good (T₂ := cells (mesh S) (3 * S.P.Δ) S.P.Δ) (m := fun t => lg (S.cell t))
    (k := fun t => lg (S.cell t ⊓ S.ker)) hV (div_pos S.ok.r_pos S.blockPowerProduct_pos) (by linarith) (by linarith) hε
    (by linarith) (fun _ => length_nonneg₃ _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => cell_le_of_mem S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [card_le S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, sum_mass, hη]
    exact le_length_box le_rfl (by linarith)
  · rw [total, sum_mass, hη]
    exact length_boxSet_le (by linarith) (by linarith)
  · rw [total]
    refine (sum_ker S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end GeneratorCell

theorem exists_gen (dep : ι → ℕ) : HoldsUniformly dep fun S C => ∃ t, S.Gen t C := by
  refine ⟨5 * (13 * Fintype.card (WittPolynomials.Var dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := GeneratorCell.exists_cell S rfl
  rw [GeneratorCell.mem_cells (GeneratorCell.one_le_mesh S)] at ht
  have back : S.BlockPowerProduct * (S.P.r / S.BlockPowerProduct) = S.P.r := mul_div_cancel₀ _ S.blockPowerProduct_pos.ne'
  have bound : S.BlockPowerProduct * (5 * ((13 * Fintype.card (WittPolynomials.Var dep) + 1) * S.P.ε) * (S.P.r / S.BlockPowerProduct)) =
      5 * (13 * Fintype.card (WittPolynomials.Var dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.blockPowerProduct_pos, back]
    exact mul_le_mul_of_nonneg_left mass S.blockPowerProduct_pos.le
  · exact (mul_le_mul_of_nonneg_left ker S.blockPowerProduct_pos.le).trans_eq bound

end AbcFoundations.WittJets.AutomorphicFormDictionary
