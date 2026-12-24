/- Reading edition
Constructs shifted integer filtrations from an affine weighted system and bounds the
relative dimension of a binomial shift by a generic fiber norm difference and an error
dimension.
-/

module
public import P.PrimeCoordinates.T.ThreeBranchSectionDefectEstimates
public import P.PrimeCoordinates.G.GradedProjectionErrorSubspacePart2
public import P.PrimeCoordinates.P.PrimePowerBinomialReduction
public import P.Auxiliary.C.ComplementaryFiltrationSteps
public import P.PrimeCoordinates.G.GradedSL2ModelData

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
open LocalModels FiniteRankModel MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem choose_prime_power_block_eq {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = binomialSequence K (-1) (-1) n H := by
  have hQ : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have hDivPowEq : (i : ℤ) / (p ^ q : ℕ) = -H - 1 + (p ^ J * k : ℕ) :=
    le_antisymm (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hQ).2 (by linarith)))
      ((Int.le_ediv_iff_mul_le hQ).2 (by linarith))
  rw [← Int.cast_natCast, ← Ring.choose_natCast, cast_int_choose_prime_pow_mul K p, hDivPowEq, cast_choose_add_prime_pow_mul K p _ hn]
  simp only [binomialSequence]
  ring_nf

variable (T : ThreePointData M) (G : IntegerGrading M) {Lower : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem map_val_le_shift_sup_error (h₁ : ∀ i, G.lowerTail i ≤ Lower i) (h₂ : ∀ i, Lower i ≤ G.lowerTail (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (hSumLe23 : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.upperTail (H + 1))
    (hStepLe12 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ Lower H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ errorSubspace G Lower N := by
  rw [SubmoduleModel.Sub.endoMap_le_iff]
  intro x hx
  rw [mem_iff_apply_mem_to_submodule] at hx ⊢
  obtain ⟨f, hf, hs⟩ := mem_val_iff.1 hx
  rw [mem_coefficientSpace_iff] at hf
  have hR' : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by simp [hR]
  have key := weighted_subst_error_mem G h₁ h₂ (f := f) (c := binomialSequence K (-1) (-1) n) (T := N)
    (b := fun j : Fin (2 * T.R + d) => (((j : ℕ).choose (p ^ q * n) : ℕ) : K)) fun H hH j => by
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1)) with h | h
      · refine .inl (toSubmodule_mono ((T.x₀.anti ?_).trans (hSumLe23 H hH)) (hf.1 j).1)
        exact_mod_cast (by linarith : ((p ^ q : ℕ) * (H + 1) : ℤ) ≤ T.R - ((j : ℕ) : ℤ))
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) with h' | h'
      · exact .inr (.inr (choose_prime_power_block_eq p hn h h'))
      refine .inr (.inl (toSubmodule_mono ((T.x'.anti ?_).trans (hStepLe12 H hH)) (hf.1 j).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) := by
        have e : ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) = 2 * T.R + d - 1 - (j : ℕ) := by have := j.isLt; omega
        linarith
      exact_mod_cast this
  rw [← hs, ← add_sub_cancel (co (p ^ q * n) f) ((G.subst_computed_inputs _).1 _)]
  exact add_mem (toSubmodule_mono le_sup_left (hf.2 _)) (toSubmodule_mono le_sup_right key)
end Integer

theorem rel_map_le_dim_sub_add (f : M.toSubmoduleModel.endomorphismAlgebra) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.mapEnd f ≤ P' ⊔ B) :
    ValuedLattice.rel (P.mapEnd f : M.Sub Unit) P' ≤ size2 P - size2 Y + size2 B := by
  have hYLeP : Y.mapEnd f ≤ P.mapEnd f := (SubmoduleModel.Sub.gc_mapEnd_comapEnd f).monotone_l hY
  have h₁ : ValuedLattice.rel (P.mapEnd f : M.Sub Unit) (Y.mapEnd f) = size2 (P.mapEnd f) - size2 (Y.mapEnd f) := by
    rw [ValuedLattice.rel, inf_eq_right.2 hYLeP]; rfl
  have h₂ : ValuedLattice.rel (Y.mapEnd f : M.Sub Unit) P' ≤ size2 B := by
    refine (ValuedLattice.rel_mono_left h P').trans ?_
    rw [ValuedLattice.rel_eq_val_sup_sub, sup_right_comm, sup_idem, val_eq_dim, val_eq_dim]
    linarith [dim_sup_le_add P' B]
  linarith [ValuedLattice.rel_triangle (P.mapEnd f : M.Sub Unit) (Y.mapEnd f) P', dim_endoMap_sub_le f hY]

theorem normalize_trunc_step (R : ℕ) (z : M.F) (m : ℤ) :
    (normalizeTrunc R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  simp [normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  norm_cast

theorem normalizeTrunc_step_le {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (normalizeTrunc R z).step m ≤ z.step m := by
  rw [normalize_trunc_step]
  split_ifs <;> simp_all; omega

theorem step_le_normalizeTrunc {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (normalizeTrunc R z).step m := by
  rw [normalize_trunc_step]
  split_ifs <;> simp

structure AffineWeightedSystem (M : FiniteRankModel.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : IntegerGrading M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.upperTail i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.lowerTail i = L'.step (-(i * h))

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem M)

theorem shifted_steps_isCompl {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((normalizeTrunc R (Λ • S.L₀)).step m) ((normalizeTrunc R ((Λ • S.L').translate2 1)).step (1 - m)) := by
  try rw [show (1 : ℝ) - m = ((1 - m : ℤ) : ℝ) by push_cast; ring]
  rw [normalize_trunc_step, normalize_trunc_step]
  split_ifs <;> first | exact isCompl_top_bot | exact isCompl_bot_top | omega | skip
  rw [Filtration2.smul_step_of_ne_zero hΛ, Filtration2.step_translate, Filtration2.smul_step_of_ne_zero hΛ]
  convert S.compl ((m : ℝ) / Λ) using 3
  push_cast; ring

def component2 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : ThreePointData M :=
  ⟨normalizeTrunc R (Λ • S.L₀), normalizeTrunc R ((Λ • S.L').translate2 1), normalizeTrunc R (Λ • S.L₁), R, boundedBy_rounded_truncation _ _,
    boundedBy_rounded_truncation _ _, boundedBy_rounded_truncation _ _, S.shifted_steps_isCompl hΛ R⟩

def Lower (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

theorem rel_binomial_map_le_norm_defect {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (hMonic10 : 0 < W) (hWLe8 : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (hWitness : v ≠ 0) :
    ValuedLattice.rel ((S.L₁.step β).mapEnd (S.G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) : M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (norm2 (S.component2 hΛ R).x₁ ^ 2 - norm2 ((S.component2 hΛ R).exists_geometric_base_change.supportFiltration.eval2 v) ^ 2) / 2 / W ^ 2 + size2 (errorSubspace S.G (S.Lower θ) N) := by
  set T := S.component2 hΛ R
  have hLambdaPos : (0 : ℝ) < Λ := by positivity
  have hθ : 0 < θ := pos_of_mul_pos_right (by rw [← hW]; exact_mod_cast hMonic10) hLambdaPos.le
  have hThetaLeH : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast hWLe8) hLambdaPos
  have hWCastLe : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast hWLe8
  have h₁ : ∀ i, S.G.lowerTail i ≤ S.Lower θ i := fun i => (S.lt i).le.trans (S.L'.anti (by linarith))
  have h₂ : ∀ i, S.Lower θ i ≤ S.G.lowerTail (i + 1) := fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge
  have hSumLe23 : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ S.G.upperTail (H + 1) := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Finset.mem_Ico.1 hH).1 (Int.natCast_nonneg (p ^ q))
    refine (normalizeTrunc_step_le (R := R) (Λ • S.L₀) (by linarith)).trans_eq ?_
    rw [Filtration2.smul_step_of_ne_zero hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  have hStepLe12 : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ S.Lower θ H := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt (Finset.mem_Ico.1 hH).2) (Int.natCast_nonneg (p ^ q))
    refine (normalizeTrunc_step_le (R := R) ((Λ • S.L').translate2 1) (by linarith)).trans_eq ?_
    rw [Filtration2.step_translate, Filtration2.smul_step_of_ne_zero hΛ, AffineWeightedSystem.Lower]
    congr 1
    push_cast
    rw [← Nat.cast_pow, hQ, hW]
    field_simp
    ring
  set F := ⌊(Λ : ℝ) * β⌋
  have hFLeLambdaBeta : (F : ℝ) ≤ Λ * β := Int.floor_le _
  have hLambdaBetaLtFAddOne : (Λ : ℝ) * β < F + 1 := Int.lt_floor_add_one _
  have := abs_le.1 (le_refl |F|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - F := ⟨_, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨a, ha, u, hu, hc⟩ := T.exists_window_entry_le_norm_gap hWitness (s₀ := s₀) hMonic10 (show s₀ + 2 * W ≤ 4 * R by omega)
  have hl : (T.R : ℤ) - ((s₀ + a : ℕ) : ℤ) = F - a := by show (R : ℤ) - _ = _; push_cast; omega
  rw [ThreePointData.mapVector, hl] at hc
  have hStepLeP : S.L₁.step β ≤ T.P (F - a) := by
    refine (S.L₁.anti ?_).trans ((Filtration2.smul_step_of_ne_zero hΛ S.L₁ _).symm.le.trans (step_le_normalizeTrunc _ (by omega)))
    rw [div_le_iff₀ hLambdaPos]
    push_cast
    linarith [a.cast_nonneg (α := ℝ)]
  have hPLeShiftedStep : T.P (F - a - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
    refine (normalizeTrunc_step_le (R := R) (Λ • S.L₁) (by omega)).trans ?_
    rw [Filtration2.smul_step_of_ne_zero hΛ]
    refine S.L₁.anti ?_
    rw [le_div_iff₀ hLambdaPos, show (β - n * S.h - θ) * Λ = Λ * β - n * (Λ * S.h) - Λ * θ by ring, ← hQ, ← hW]
    have : (a : ℝ) + 1 ≤ W := by exact_mod_cast ha
    push_cast
    linarith
  have hY := map_val_le_shift_sup_error p T S.G h₁ h₂ hn hR hSumLe23 hStepLe12 (d := u + 1) (by omega) (F - a)
  have key := rel_map_le_dim_sub_add _ (val_le_step _ _) (hY.trans (sup_le_sup_right hPLeShiftedStep _))
  have mono := ValuedLattice.rel_mono_left ((SubmoduleModel.Sub.gc_mapEnd_comapEnd (S.G.subst_computed_inputs (binomialSequence K (-1) (-1) n))).monotone_l hStepLeP)
    (S.L₁.step (β - n * S.h - θ))
  have hcol := (le_div_iff₀' (by positivity)).2 hc
  linarith

end AffineWeightedSystem
end AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
