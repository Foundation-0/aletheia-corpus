/- Reading edition
Defines unipotent flags compatible with an integer grading and binomial conjugates,
computing their graded blocks via binomial coefficients and constructing additive
one-parameter unipotent families from a complementary filtration.
-/

module
public import P.PrimeCoordinates.G.GradedSL2ModelData
public import P.Auxiliary.G.GradedJetSpaceOfSaturatedFamilies
public import P.PrimeCoordinates.G.GradingProjectionCalculus

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.GradedSystem
open LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

structure UnipotentFlag (G : IntegerGrading M) (P : ℤ → M.Sub Unit) (u w : M.toSubmoduleModel.endomorphismAlgebra) : Prop where
  anti : Antitone P
  localPairScore : ∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.upperTail i).mapEnd u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  lower_block_zero : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def binomialConjugate (G : IntegerGrading M) (u : M.toSubmoduleModel.endomorphismAlgebra) (n : ℕ) : M.toSubmoduleModel.endomorphismAlgebra :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.subst_computed_inputs (binomialSequence K (-1) 0 p.1) * u * G.subst_computed_inputs (binomialSequence K 1 0 p.2)

variable {G : IntegerGrading M} {P : ℤ → M.Sub Unit} {u w : M.toSubmoduleModel.endomorphismAlgebra}

theorem block_binomialConjugate (n : ℕ) (a b : ℤ) :
    G.π a * binomialConjugate G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have hChooseSubExpansion : Ring.choose (b - a) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      Ring.choose (-a) p.1 * Ring.choose b p.2 := by
    rw [sub_eq_neg_add]; exact Ring.add_choose_eq n (Commute.all _ _)
  simp only [binomialConjugate, Finset.mul_sum, Finset.sum_mul, block_diag_mul_diag, hChooseSubExpansion, Int.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [binomialSequence]

namespace UnipotentFlag
variable (h : UnipotentFlag G P u w)
include h

theorem block_binomialConjugate_eq_zero (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * binomialConjugate G u n * G.π b = 0 := by
  rw [block_binomialConjugate]
  rcases lt_or_ge b a with hba | hba
  · rw [h.up a b hba, smul_zero]
  · lift b - a to ℕ using sub_nonneg.2 hba with m hm
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem upperTail_map_binomialConjugate_le (n : ℕ) (j : ℤ) : (G.upperTail j).mapEnd (w * binomialConjugate G u n) ≤ G.upperTail (j - n) := by
  rw [SubmoduleModel.Sub.mapEnd_mul, ← SubmoduleModel.Sub.mapEnd_one (G.upperTail (j - n)), ← h.inv_mul, SubmoduleModel.Sub.mapEnd_mul, h.flag]
  refine SubmoduleModel.Sub.map_end_mono w (SubmoduleModel.Sub.endoMap_sum_le fun p hp => ?_)
  calc _ = (((G.upperTail j).mapEnd (G.subst_computed_inputs (binomialSequence K 1 0 p.2))).mapEnd u).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) 0 p.1)) := by
          simp only [SubmoduleModel.Sub.mapEnd_mul]
    _ ≤ (P j).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) 0 p.1)) :=
          h.flag j ▸ SubmoduleModel.Sub.map_end_mono _ (SubmoduleModel.Sub.map_end_mono _ (stab_diagonal_upperTail G _ j))
    _ ≤ P (j - p.1) := h.localPairScore _ _
    _ ≤ P (j - n) := h.anti (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)

theorem block_inv_mul_binomialConjugate_eq_zero (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * binomialConjugate G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine proj_mul_eq_zero_of_upperTail G ?_ hlt
    rw [endoRange_mul]
    exact (SubmoduleModel.Sub.map_end_mono _ (G.range_proj_le_upperTail le_rfl)).trans (h.upperTail_map_binomialConjugate_le n b)
  · rw [mul_assoc w, ← mul_assoc]
    refine mul_eq_zero_of_proj G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.lower_block_zero a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.block_binomialConjugate_eq_zero n (by omega), mul_zero]

private theorem proj_mul_inv_mul_eq_of_upper_vanish {c : ℤ} {X : M.toSubmoduleModel.endomorphismAlgebra} (hX : ∀ d, c < d → G.π d * X = 0) :
    G.π c * w * X = G.π c * w * G.π c * X :=
  mul_eq_proj_mul_of_single G c fun d hd => by
    rcases lt_or_gt_of_ne hd with hd | hd
    · rw [h.lower_block_zero c d hd, zero_mul]
    · rw [mul_assoc, hX d hd, mul_zero]

private theorem proj_mul_inv_mul_proj_eq_proj (c : ℤ) : G.π c * w * G.π c = G.π c := by
  have e := h.proj_mul_inv_mul_eq_of_upper_vanish (X := u * G.π c) fun d hd => by rw [← mul_assoc, h.up d c hd]
  simp only [mul_assoc] at e
  rw [← mul_assoc (G.π c) u, h.diag, ← mul_assoc w, h.inv_mul, one_mul, G.idem] at e
  rw [mul_assoc, ← e]

theorem block_u_proj_u (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have top : G.π (b - n) * (w * binomialConjugate G u n * G.π b) = G.π (b - n) * u * G.π b := by
    simp only [← mul_assoc]
    rw [mul_assoc (G.π (b - n) * w), h.proj_mul_inv_mul_eq_of_upper_vanish (X := binomialConjugate G u n * G.π b) fun d hd => by
        rw [← mul_assoc, h.block_binomialConjugate_eq_zero n (by omega)],
      h.proj_mul_inv_mul_proj_eq_proj, ← mul_assoc, block_binomialConjugate, sub_sub_cancel]
    simp [Ring.choose_natCast]
  calc _ = G.π a * u * G.π (b - n) * (w * binomialConjugate G u n * G.π b) := by
        simp only [mul_assoc] at top ⊢
        rw [top]
    _ = G.π a * (u * w) * binomialConjugate G u n * G.π b := by
        rw [← mul_eq_proj_mul_of_single G (b - n) fun d hd => by rw [mul_assoc, h.block_inv_mul_binomialConjugate_eq_zero n hd, mul_zero]]
        simp only [mul_assoc]
    _ = _ := by rw [h.mul_inv, mul_one, block_binomialConjugate]

theorem exists_edge_slope_lower_bound (α : K) : ∃ f : M.toSubmoduleModel.endomorphismAlgebra,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  by_cases hα : α = 0
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [G.trace_zero_on_real_span a b hab.ne, hα, show (b - a).toNat ≠ 0 by omega]
    · simp [G.idem, h.diag]
    · simp [G.trace_zero_on_real_span a b hab.ne', h.up a b hab]
  · refine ⟨G.subst_computed_inputs (fun i => α ^ (-i)) * u * G.subst_computed_inputs (fun i => α ^ i), fun a b => ?_⟩
    rw [block_diag_mul_diag]
    rcases lt_or_ge b a with hab | hab
    · rw [h.up a b hab, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hab), neg_add_eq_sub]

theorem map_add_eq_mul_of_graded_blocks {f : K → M.toSubmoduleModel.endomorphismAlgebra}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  have hProductEq : ∀ a c b, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun a c b => by
    have := congrArg₂ (· * ·) (hf α a c) (hf β c b)
    simpa only [smul_mul_smul_comm, mul_assoc, ← mul_assoc (G.π c) (G.π c), G.idem] using this
  have out : ∀ a c b, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun a c b hc => by
    rw [hProductEq]
    rcases hc with hc | hc
    · simp [h.up a c hc]
    · simp only [mul_assoc]
      simp [← mul_assoc (G.π c), h.up c b hc]
  refine ext_blocks G fun a b => ?_
  rw [hf, show G.π a * (f α * f β) * G.π b = G.π a * f α * (f β * G.π b) by simp only [mul_assoc]]
  rcases lt_or_ge b a with hab | hab
  · rw [h.up a b hab, smul_zero, eq_comm]
    exact mul_eq_zero_of_proj G fun c => out a c b (by omega)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  have hs := mul_eq_sum_proj_mul G (f := G.π a * f α) (g := f β * G.π (a + N))
    ((Finset.range (N + 1)).image fun m : ℕ => a + m) fun c hc => out a c _ <| by
      by_contra hn
      exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
  rw [hs, Finset.sum_image (by simp),
    show (a + N - a).toNat = N by omega, add_pow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m ≤ N := Finset.mem_range_succ_iff.1 hm
  have hb := h.block_u_proj_u (N - m) a (a + N)
  rw [show a + (N : ℤ) - ((N - m : ℕ) : ℤ) = a + m by omega] at hb
  rw [hProductEq, hb, smul_smul, show (a + m - a).toNat = m by omega, show (a + N - (a + m)).toNat = N - m by omega,
    add_sub_cancel_left]
  simp [Ring.choose_natCast, Nat.choose_symm hm]
end UnipotentFlag

structure VectorFiltrationSystem (G : IntegerGrading M) (P : ℤ → M.Sub Unit) (U : ℕ → M.toSubmoduleModel.endomorphismAlgebra) (u : K → M.toSubmoduleModel.endomorphismAlgebra) : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.upperTail i).mapEnd (u 1) = P i
  diagonal_equalizer_stable : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, IsSplitAlong (P i) (G.lowerTail i) T) → ∀ l, Stab (U l) T

theorem exists_rounded_family (G : IntegerGrading M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.lowerTail i))
    (k : ∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, VectorFiltrationSystem G P U u := by
  obtain ⟨G', hGroupRelation, hlt⟩ := exists_grading_with_upperTails G anti c
  obtain ⟨u₀, hu⟩ := G.exists_combined G'.π
  obtain ⟨w₀, hw⟩ := G'.exists_combined G.π
  have h : UnipotentFlag G P u₀ w₀ :=
    { anti, localPairScore := k
      flag := fun i => (upperTail_map_eq hlt hu i).trans (hGroupRelation i)
      mul_inv := mul_eq_one_of_proj (fun i => (hlt i).symm) hw hu
      inv_mul := mul_eq_one_of_proj hlt hu hw
      up := fun _ _ hab => block_u_eq_zero_of_lt hlt hu hab
      lower_block_zero := fun _ _ hab => block_w_eq_zero_of_lt hlt hw hab
      diag := block_u_diag hlt hu }
  choose U hU using fun l : ℕ => G.exists_combined fun j => G.π (j - l) * u₀
  choose f hf using h.exists_edge_slope_lower_bound
  refine ⟨U, f, G.ext_mul_proj fun i => by simp [hU, h.diag],
    fun i l => G.ext_mul_proj fun j => ?_, fun α i l => ?_, fun α i j hij => by rw [hf, h.up i j hij, smul_zero],
    h.map_add_eq_mul_of_graded_blocks hf, fun i => ?_, fun T hT hS l => ?_⟩
  · rw [mul_assoc (G.π i), hU, mul_assoc (U l), G.proj_mul_proj]
    split_ifs with hj
    · rw [← hj, hU, add_sub_cancel_right, ← mul_assoc, ← mul_assoc, G.idem]
    · rw [mul_zero, ← mul_assoc, ← mul_assoc, G.trace_zero_on_real_span _ _ (by omega), zero_mul, zero_mul]
  · rw [hf, hU, add_sub_cancel_right, add_sub_cancel_left]; simp
  · rw [show f 1 = u₀ from ext_blocks G fun a b => by simp [hf]]
    exact h.flag i
  · have hT' : ∀ i, Stab (G'.π i) T := (G'.stab_proj_iff_split_tails T).2 fun i => by rw [hGroupRelation, hlt]; exact hS i
    refine G.stab_of_stab_blocks fun a b => ?_
    rw [mul_assoc, hU, mul_assoc _ u₀, hu]
    exact (hT a).mul ((hT _).mul ((hT' b).mul (hT b)))

end AuxiliaryTheory.PrimeCoordinates.GradedSystem
