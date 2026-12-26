/- Reading edition
Develops stabilizer subalgebras and leading coefficient subspaces for integer gradings by
idempotents. Characterizes inclusions by vanishing graded blocks and shows lower
unitriangular elements multiply and stabilize upper tails.
-/

module
public import P.PrimeCoordinates.I.IntegerGradingFiltrations

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open SubmoduleModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem endo_range_smul_le (c : K) (f : M.toSubmoduleModel.endomorphismAlgebra) : endoRange (c • f) ≤ endoRange f := SubmoduleModel.Sub.endoMap_smul_le c f ⊤
theorem endo_range_zero : endoRange (0 : M.toSubmoduleModel.endomorphismAlgebra) = ⊥ := endoRange_eq_bot_iff.2 rfl

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.toSubmoduleModel.endomorphismAlgebra) : Stab f ⊤ := le_top
theorem map_const_bot (f : M.toSubmoduleModel.endomorphismAlgebra) : Stab f ⊥ := (SubmoduleModel.Sub.endoMap_bot f).le

theorem endo_map_eq_of_unit {u : M.toSubmoduleModel.endomorphismAlgebraˣ} (h : Stab u.1 S) : S.mapEnd u.1 = S :=
  FiniteRankModel.eq_of_le_of_dim_le h (dim_endoMap_unit u S).ge

theorem inv2 {u : M.toSubmoduleModel.endomorphismAlgebraˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S :=
  ((congrArg (fun T => T.mapEnd (u⁻¹).1) (endo_map_eq_of_unit h)).symm.trans (SubmoduleModel.Sub.endoMap_unit_then_inv u S)).le
end Stab

def stabilizerAlgebra (S : M.Sub Unit) : Subalgebra K M.toSubmoduleModel.endomorphismAlgebra where
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul
  add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.one2 S).smul c

namespace IntegerGrading
variable (G : IntegerGrading M) {f g : M.toSubmoduleModel.endomorphismAlgebra}

theorem ext_blocks (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.ext_proj_mul fun a => G.ext_mul_proj fun b => h a b

theorem block_diagonal_mul (φ : ℤ → K) (f : M.toSubmoduleModel.endomorphismAlgebra) (a b : ℤ) :
    G.π a * (G.subst_computed_inputs φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.proj_mul_diagonal, smul_mul_assoc, smul_mul_assoc]

theorem block_mul_diagonal (φ : ℤ → K) (f : M.toSubmoduleModel.endomorphismAlgebra) (a b : ℤ) :
    G.π a * (f * G.subst_computed_inputs φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [← mul_assoc, mul_assoc _ (G.subst_computed_inputs φ), G.diagonal_mul_proj, mul_smul_comm]

theorem mul_eq_sum_proj_mul (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  have zero : ∀ m ∉ s, f * G.π m * g = 0 := fun m hm =>
    (h m hm).elim (fun h => by rw [h, zero_mul]) fun h => by rw [mul_assoc, h, mul_zero]
  rw [← sub_eq_zero]
  refine eq_zero_of_rank_bound_tendsto_zero G.rank_one_sub_sum_proj_tendsto_zero ((Filter.eventually_ge_atTop s).mono fun t ht => ?_)
  have : f * g - ∑ m ∈ s, f * G.π m * g = f * (1 - ∑ i ∈ t, G.π i) * g := by
    rw [Finset.sum_subset ht fun m _ hm => zero m hm, mul_sub, sub_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact this ▸ (FiniteRankModel.rank_mul_le_both _ _).1.trans (FiniteRankModel.rank_mul_le_both _ _).2

theorem mul_proj_eq_of_block_support {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := G.ext_proj_mul fun a => by
  rw [← mul_assoc, ← mul_assoc, G.proj_mul_proj]
  split_ifs with ha
  · subst ha
    refine G.ext_mul_proj fun c => ?_
    by_cases hc : c = b
    · rw [hc, mul_assoc _ (G.π b), G.idem]
    · rw [mul_assoc _ (G.π b), G.trace_zero_on_real_span b c (Ne.symm hc), mul_zero, h (σ b) c fun e => hc (hσ e).symm]
  · rw [zero_mul]
    exact h a b ha

def leadingCoefficientSpace (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, endoRange (G.π l)
theorem upper_tail_eq_graded_span (i : ℤ) : G.upperTail i = G.leadingCoefficientSpace (Set.Ici i) := rfl
theorem lower_tail_eq_graded_span (i : ℤ) : G.lowerTail i = G.leadingCoefficientSpace (Set.Iio i) := rfl
theorem endo_map_graded_span (f : M.toSubmoduleModel.endomorphismAlgebra) (s : Set ℤ) : (G.leadingCoefficientSpace s).mapEnd f = ⨆ l ∈ s, endoRange (f * G.π l) := by
  rw [leadingCoefficientSpace, ← G.endoRange_setProj, G.endoMap_range_setProj]

theorem proj_range_le_graded_span {s : Set ℤ} {l : ℤ} (h : l ∈ s) : endoRange (G.π l) ≤ G.leadingCoefficientSpace s := le_iSup₂_of_le l h le_rfl
theorem range_le_graded_span_iff {s : Set ℤ} : endoRange f ≤ G.leadingCoefficientSpace s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  refine ⟨fun h a ha => ?_, fun h => ?_⟩
  · rw [← endoRange_eq_bot_iff, endoRange_mul, ← le_bot_iff]
    refine (SubmoduleModel.Sub.map_end_mono _ h).trans ?_
    rw [G.endo_map_graded_span]
    exact iSup₂_le fun l hl => le_of_eq (by rw [G.trace_zero_on_real_span a l (ne_of_mem_of_not_mem hl ha).symm, endo_range_zero])
  · rw [leadingCoefficientSpace, ← G.endoRange_setProj, endoRange_le_iff_mul_eq (G.setProj_idempotent s)]
    refine G.ext_proj_mul fun a => ?_
    rw [← mul_assoc, prob, proj_mul_diagonal]
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha, Pi.one_apply, one_smul]
    · rw [Set.indicator_of_notMem ha, zero_smul, zero_mul, h a ha]

theorem map_graded_span_le_iff {s t : Set ℤ} :
    (G.leadingCoefficientSpace s).mapEnd f ≤ G.leadingCoefficientSpace t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  rw [G.endo_map_graded_span, iSup₂_le_iff]
  simp only [G.range_le_graded_span_iff, ← mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem map_upper_tail_le_iff {i j : ℤ} :
    (G.upperTail i).mapEnd f ≤ G.upperTail j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  rw [G.upper_tail_eq_graded_span i, G.upper_tail_eq_graded_span j, map_graded_span_le_iff]
  simp only [Set.mem_Ici, not_le, ge_iff_le]

theorem map_lower_tail_le_iff {i j : ℤ} :
    (G.lowerTail i).mapEnd f ≤ G.lowerTail j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  rw [G.lower_tail_eq_graded_span i, G.lower_tail_eq_graded_span j, map_graded_span_le_iff]
  simp only [Set.mem_Iio, not_lt, ge_iff_le]

theorem diagonal_stab_graded_span (φ : ℤ → K) (s : Set ℤ) : Stab (G.subst_computed_inputs φ) (G.leadingCoefficientSpace s) := by
  refine G.stab_diagonal (fun i => ?_) φ
  rw [Stab, G.endo_map_graded_span]
  refine iSup₂_le fun l hl => ?_
  rw [G.proj_mul_proj]
  split_ifs with h
  · exact G.proj_range_le_graded_span (by rwa [h])
  · rw [endo_range_zero]
    exact bot_le

def IsLowerUnitriangular (g : M.toSubmoduleModel.endomorphismAlgebra) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem unitriangular_iff_raises_tail : G.IsLowerUnitriangular g ↔ ∀ i, (G.upperTail i).mapEnd (g - 1) ≤ G.upperTail (i + 1) := by
  simp only [IsLowerUnitriangular, map_upper_tail_le_iff, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem IsLowerUnitriangular.diagonal_equalizer_stable (h : G.IsLowerUnitriangular g) (i : ℤ) : Stab g (G.upperTail i) :=
  G.map_upper_tail_le_iff.2 fun a ha b hb => by rw [h a b (by omega), G.trace_zero_on_real_span a b (by omega)]

theorem IsLowerUnitriangular.mul (hf : G.IsLowerUnitriangular f) (hg : G.IsLowerUnitriangular g) : G.IsLowerUnitriangular (f * g) := by
  intro a b hab
  have key : G.π a * (f * g) * G.π b = ∑ m ∈ Finset.Icc b a, G.π a * f * G.π m * (g * G.π b) := by
    rw [← mul_assoc, mul_assoc _ g]
    refine G.mul_eq_sum_proj_mul _ fun m hm => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm
    · exact .inr (by rw [← mul_assoc, hg m b (by omega), G.trace_zero_on_real_span m b (by omega)])
    · exact .inl (by rw [hf a m (by omega), G.trace_zero_on_real_span a m (by omega)])
  rw [key]
  rcases hab.lt_or_eq with hab | rfl
  · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty, G.trace_zero_on_real_span a b hab.ne]
  · rw [Finset.Icc_self, Finset.sum_singleton, hf a a le_rfl, G.idem, ← mul_assoc, hg a a le_rfl, G.idem]

theorem IsLowerUnitriangular.eq_one_of_stabilizes_grading (h : G.IsLowerUnitriangular g) (h' : ∀ i, Stab g (G.lowerTail i)) : g = 1 := G.ext_blocks fun a b => by
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.map_lower_tail_le_iff.1 (h' a) a le_rfl b hab, G.trace_zero_on_real_span a b hab.ne']
end IntegerGrading
end AuxiliaryTheory.PrimeCoordinates
