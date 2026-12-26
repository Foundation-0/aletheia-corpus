/- Reading edition
Constructs integer jet-truncation matrices and lattice subspaces from bounded 2×2 integer
matrices, comparing casts with truncated inverse symmetric powers and bounding polynomial
coefficients and matrix entries by powers of 2H.
-/

module
public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
import P.Auxiliary.D.DimensionUnderSelectionComap

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace SupportReduction
open LocalModels SubmoduleModel.Sub
variable {k : ℕ}

abbrev JetIndex (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem card_jetIndex (R : Fin k → ℕ) : Fintype.card (JetIndex R) = 2 * ∑ v, R v := by
  simp [JetIndex, Fintype.card_sigma, Finset.mul_sum]

def co (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (JetIndex R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * symPowMatrix (mappedLift i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (JetIndex R) := productSub fun i => (z i.1).step (R i.1 - i.2)

private theorem intMatrixCast_eq_map {ι κ : Type} (t : Matrix κ ι ℤ) : intMatrixCast K t = t.map (Int.castRingHom K) := rfl

theorem cast_trunc_symPow_adjugate {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    intMatrixCast K (trunc ℤ q e * symPowMatrix g.adjugate e) = truncInvSymPow (intMatrixCast K g) q e := by
  have hinv : (symPowMatrix (intMatrixCast K g) e)⁻¹ = intMatrixCast K (symPowMatrix g.adjugate e) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [intMatrixCast_eq_map, intMatrixCast_eq_map, ← map_symPowMatrix, ← Matrix.map_mul, ← symPowMatrix_mul,
      Matrix.adjugate_mul, hg, one_smul, symPowMatrix_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hTruncEq : intMatrixCast K (trunc ℤ q e) = trunc K q e := by
    ext
    simp [intMatrixCast, trunc]
  rw [truncInvSymPow, hinv, intMatrixCast_eq_map, Matrix.map_mul, ← intMatrixCast_eq_map, ← intMatrixCast_eq_map, hTruncEq]

variable (D : Data2 M k) {mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem intMatrixCast_co (hg : ∀ v, D.g v = intMatrixCast K (mappedLift v)) (one : ∀ v, (mappedLift v).det = 1) (e : ℕ) :
    intMatrixCast K (co mappedLift D.R e) = Matrix.of fun i j => truncInvSymPow (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext ⟨v, j⟩ i
  rw [Matrix.of_apply, hg v, ← cast_trunc_symPow_adjugate (one v)]
  rfl

theorem sections_eq_iInf_branchSpace (hg : ∀ v, D.g v = intMatrixCast K (mappedLift v)) (one : ∀ v, (mappedLift v).det = 1) (e : ℕ) :
    D.sectionSubmodule e = (lam D.z D.R).comap2 (intMatrixCast K (co mappedLift D.R e)) := by
  have key : ∀ x : Fin e → M.W, x ∈ ((lam D.z D.R).comap2 (intMatrixCast K (co mappedLift D.R e))).1 ↔
      ∀ v, x ∈ ((jetStepSpace (D.z v) (D.R v)).comap2 (truncInvSymPow (D.g v) (2 * D.R v) e)).1 := fun x => by
    simp only [SubmoduleModel.Sub.mem_comap2, lam, jetStepSpace, LocalModels.mem_sigmaTensor_iff, Sigma.forall, act2, LinearMap.coe_mk,
      AddHom.coe_mk, intMatrixCast_co D hg one, Matrix.of_apply]
  rw [Data2.sections_eq_iInf_jet_comap]
  exact le_antisymm (fun x hx => (key x).2 fun v => iInf_le (fun w =>
    (jetStepSpace (D.z w) (D.R w)).comap2 (truncInvSymPow (D.g w) (2 * D.R w) e)) v hx)
    (le_iInf fun v x hx => (key x).1 hx v)

theorem map_co_top_eq_top (hg : ∀ v, D.g v = intMatrixCast K (mappedLift v)) (one : ∀ v, (mappedLift v).det = 1) {e : ℕ} (he : 2 * D.degree2 ≤ e) :
    (⊤ : M.Sub (Fin e)).map (intMatrixCast K (co mappedLift D.R e)) = ⊤ := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' (show ∑ v, 2 * D.R v ≤ e by
    rwa [← Finset.mul_sum])
  convert (distinct_chart_jet_matrix (M := M) D.g D.det D.pairwise_first_rows_independent (fun v => 2 * D.R v) e').1 using 2
  exact congrArg (SubmoduleModel.Sub.map · ⊤) (intMatrixCast_co D hg one _)
end Field

theorem abs_coeff_mul_linear_le {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have hm : ∀ j {c : ℤ}, |c| ≤ H → |p.coeff j * c| ≤ B * H := fun j c hc => by
    rw [abs_mul]; exact mul_le_mul (hp j) hc (abs_nonneg _) hB
  rcases i with _ | i <;>
    simp only [mul_add, ← mul_assoc, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_X_zero, zero_add]
  · linarith [hm 0 hb, abs_nonneg (p.coeff 0 * b)]
  · linarith [abs_add_le (p.coeff i * a) (p.coeff (i + 1) * b), hm i ha, hm (i + 1) hb]

theorem abs_coeff_mul_linear_pow_le {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ (C a * X + C b), ← mul_assoc, pow_succ (2 * H), ← mul_assoc B]
    exact abs_coeff_mul_linear_le ih ha hb i

theorem abs_symPowMatrix_entry_le {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |symPowMatrix g e i j| ≤ (2 * H) ^ (e - 1) := by
  have h := abs_coeff_mul_linear_pow_le (p := 1 * linearForm g 0 ^ (j : ℕ))
    (abs_coeff_mul_linear_pow_le (B := 1) (fun n => by rw [Polynomial.coeff_one]; split_ifs <;> simp)
      (hg 0 0) (hg 0 1) _) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)] at h

open ArithmeticModel hiding X
variable {A : ArithmeticModel} (E : IntegralSupportData A k)
theorem abs_matrix_entry_le_height (v : Fin k) (i j : Fin 2) : |E.mappedLift v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.mappedLift v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

theorem one_le_height_of_totalRadius_pos (hR : 1 ≤ E.degree2) : 1 ≤ E.H := by
  rcases k with _ | k
  · simp [LocalModels.Data2.degree2] at hR
  by_contra! hH
  have hz : E.mappedLift 0 = 0 := by
    ext i j
    simpa [show E.H = 0 by omega] using abs_matrix_entry_le_height E 0 i j
  simpa [hz] using E.one 0

theorem co_entries_bounded (e : ℕ) : entriesBoundedBy (intMatrixCast ℚ (co E.mappedLift E.R e)) ((2 * E.H) ^ (e - 1)) := by
  intro r j
  have hf := abs_symPowMatrix_entry_le (g := (E.mappedLift r.1).adjugate) (H := E.H) (fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [abs_matrix_entry_le_height E r.1]) e
  have hint : |co E.mappedLift E.R e r j| ≤ (2 * (E.H : ℤ)) ^ (e - 1) := by
    simp only [co, Matrix.mul_apply, trunc, ite_mul, one_mul, zero_mul]
    by_cases hr : (r.2 : ℕ) < e
    · rw [Finset.sum_eq_single_of_mem ⟨r.2, hr⟩ (Finset.mem_univ _)
        fun a _ ha => ite_eq_right fun h => ha (Fin.ext h.symm), ite_eq_left rfl]
      exact hf _ j
    · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hr (by omega), abs_zero]
      positivity
  simpa [intMatrixCast] using (by exact_mod_cast hint : |((co E.mappedLift E.R e r j : ℤ) : ℝ)| ≤ _)

theorem generated_lam : A.Generated (lam E.z E.R) := generated_sigma_tensor2 fun i => (E.fin i.1).2 _

theorem reduce_lam (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.restrictValue P (E.z v)) E.R := by
  rw [lam, lam, red_sigmaTensor]
  rfl

theorem sum_Ioc_eq_sum_fin (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢ <;> try omega
  · have h : ((((R : ℤ) - x).toNat : ℕ) : ℝ) = (R : ℝ) - x := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ R - x)
    rw [h, sub_sub_cancel]

theorem adjustedDegree_lam (d : DegreeTheory A) (ν : LocalPointData A) : d.adjustedDegree2 ν (lam E.z E.R) = ∑ v, -d.adjustedD ν (E.z v) := by
  rw [lam, d.adjustedDegree_sigmaTensor ν (U := fun i : JetIndex E.R => (E.z i.1).step ((E.R i.1 : ℝ) - ((i.2 : ℕ) : ℝ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.adjustedD_eq_neg_sum ν (E.fin v) (E.int v), neg_neg, sum_Ioc_eq_sum_fin (E.R v) fun a => d.adjustedDegree2 ν ((E.z v).step a),
    ← Fin.sum_univ_eq_sum_range (fun j => d.adjustedDegree2 ν ((E.z v).step ((E.R v : ℝ) - j)))]

end SupportReduction
end AuxiliaryTheory
