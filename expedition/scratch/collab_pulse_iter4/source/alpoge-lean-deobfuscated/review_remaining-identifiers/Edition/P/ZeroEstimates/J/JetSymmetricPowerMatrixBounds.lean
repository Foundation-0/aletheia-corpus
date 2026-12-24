/- Reading edition
Constructs the integral jet symmetric-power transition matrix from determinant-one
matrices, expresses section submodules as its pullback, and bounds its complex embeddings
and number-field house by powers of twice the entry bound.
-/

module
public import P.Auxiliary.I.IntegralLatticeJetMatrices
public import P.Auxiliary.S.SectionFiltrationFromData
public import Mathlib.NumberTheory.NumberField.House

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory LocalModels SupportReduction

variable {O : Type} [CommRing O] {k : ℕ}

def jetSymPowMatrix (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) O) (R : Fin k → ℕ) (e : ℕ) : Matrix (JetIndex R) (Fin e) O :=
  fun i j => (trunc O (2 * R i.1) e * symPowMatrix (mappedLift i.1).adjugate e) i.2 j

theorem trunc_mul_apply2 {A : Type} [CommRing A] {q e n : ℕ} (N : Matrix (Fin e) (Fin n) A) (a : Fin q)
    (j : Fin n) : (trunc A q e * N) a j = if h : (a : ℕ) < e then N ⟨a, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp [trunc]
    · intro b _ hb
      have hab : (a : ℕ) ≠ b := fun hab => hb (Fin.ext hab.symm)
      simp [trunc, hab]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hab : (a : ℕ) ≠ b := fun hab => h (hab ▸ b.2)
    simp [trunc, hab]

theorem trunc_map2 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (q e : ℕ) :
    (trunc A q e).map φ = trunc B q e := by
  ext a j
  simp only [Matrix.map_apply, trunc]
  split_ifs <;> simp

theorem map_trunc_mul_apply {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {q e n : ℕ}
    (N : Matrix (Fin e) (Fin n) A) (a : Fin q) (j : Fin n) :
    φ ((trunc A q e * N) a j) = (trunc B q e * N.map φ) a j := by
  rw [← trunc_map2 φ, ← Matrix.map_mul]
  rfl

theorem norm_coeff_mul_linear_le {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n : ℕ) : ‖(p * (C a * X + C b)).coeff n‖ ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hp 0)
  have hH : 0 ≤ H := (norm_nonneg _).trans ha
  have hm : ∀ m (c : ℂ), ‖c‖ ≤ H → ‖p.coeff m * c‖ ≤ B * H := fun m c hc => by
    rw [norm_mul]
    exact mul_le_mul (hp m) hc (norm_nonneg _) hB
  have e1 : p * (C a * X + C b) = p * C a * X + p * C b := by ring
  rw [e1, coeff_add, coeff_mul_C]
  rcases n with _ | n
  · rw [coeff_mul_X_zero, zero_add]
    nlinarith [hm 0 b hb]
  · rw [coeff_mul_X, coeff_mul_C]
    calc ‖p.coeff n * a + p.coeff (n + 1) * b‖ ≤ ‖p.coeff n * a‖ + ‖p.coeff (n + 1) * b‖ := norm_add_le _ _
      _ ≤ B * H + B * H := add_le_add (hm n a ha) (hm (n + 1) b hb)
      _ = B * (2 * H) := by ring

theorem norm_coeff_mul_linear_pow_le {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n m : ℕ) : ‖(p * (C a * X + C b) ^ n).coeff m‖ ≤ B * (2 * H) ^ n := by
  induction n generalizing m with
  | zero => simpa using hp m
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact norm_coeff_mul_linear_le ih ha hb m

theorem norm_symPowMatrix_le {g : Matrix (Fin 2) (Fin 2) ℂ} {H : ℝ} (hg : ∀ i j, ‖g i j‖ ≤ H) (e : ℕ)
    (i j : Fin e) : ‖symPowMatrix g e i j‖ ≤ (2 * H) ^ (e - 1) := by
  have h1 : ∀ n, ‖(1 : ℂ[X]).coeff n‖ ≤ 1 := by
    intro n
    rw [coeff_one]
    split_ifs <;> simp
  have h := norm_coeff_mul_linear_pow_le (norm_coeff_mul_linear_pow_le h1 (hg 0 0) (hg 0 1) j)
    (hg 1 0) (hg 1 1) (e - 1 - j) i
  have hj : (j : ℕ) + (e - 1 - j) = e - 1 := by
    have := j.2
    omega
  rw [one_mul, one_mul, ← pow_add, hj] at h
  exact h

theorem jetSymPowMatrix_map {K : Type} [Field K] (φ : O →+* K) (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) O)
    (one : ∀ v, (mappedLift v).det = 1) (R : Fin k → ℕ) (e : ℕ) :
    (jetSymPowMatrix mappedLift R e).map φ = Matrix.of fun i j => truncInvSymPow ((mappedLift i.1).map φ) (2 * R i.1) e i.2 j := by
  ext i j
  have hK : ((mappedLift i.1).map φ).det = 1 := by
    rw [show ((mappedLift i.1).map φ).det = φ (mappedLift i.1).det from (φ.map_det _).symm, one, map_one]
  have hadj : (mappedLift i.1).adjugate.map φ = ((mappedLift i.1).map φ).adjugate := φ.map_adjugate _
  have hinv : symPowMatrix ((mappedLift i.1).map φ).adjugate e = (symPowMatrix ((mappedLift i.1).map φ) e)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← symPowMatrix_mul, Matrix.mul_adjugate, hK, one_smul, symPowMatrix_one]
  simp only [Matrix.map_apply, Matrix.of_apply, jetSymPowMatrix, truncInvSymPow]
  rw [map_trunc_mul_apply, map_symPowMatrix, hadj, hinv]

theorem product_le_sections_eq_comap {K : Type} [Field K] {M : FiniteRankModel.{0} K} (φ : O →+* K) (D : Data2 M k)
    (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) O) (hg : ∀ v, D.g v = (mappedLift v).map φ) (one : ∀ v, (mappedLift v).det = 1)
    (e : ℕ) : D.sectionSubmodule e = (lam D.z D.R).comap2 ((jetSymPowMatrix mappedLift D.R e).map φ) := by
  have hMatrixMapEq : (jetSymPowMatrix mappedLift D.R e).map φ = Matrix.of fun i j => truncInvSymPow (D.g i.1) (2 * D.R i.1) e i.2 j := by
    rw [jetSymPowMatrix_map φ mappedLift one]
    ext i j
    simp only [Matrix.of_apply, hg]
  rw [hMatrixMapEq, D.sections_eq_iInf_jet_comap]
  simp only [jetStepSpace, lam, productSub, FiniteRankModel.comap_iInf2, SubmoduleModel.Sub.comap_comap2]
  rw [iInf_sigma]
  refine iInf_congr fun v => iInf_congr fun j => ?_
  refine (SubmoduleModel.Sub.comap_comap2 _ _ _).trans ((congrArg (fun t => SubmoduleModel.Sub.comap2 t _) ?_).trans
    (SubmoduleModel.Sub.comap_comap2 _ _ _).symm)
  refine Matrix.ext fun x c => ?_
  erw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Fintype.sum_eq_single j (fun b hb => by simp [hb]),
    Fintype.sum_eq_single (⟨v, j⟩ : JetIndex D.R) (fun b hb => by simp [hb])]
  simp

theorem norm_map_jetSymPowMatrix_le (σ : O →+* ℂ) (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) O) {H : ℝ}
    (hg : ∀ v i j, ‖σ (mappedLift v i j)‖ ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : JetIndex R) (j : Fin e) :
    ‖σ (jetSymPowMatrix mappedLift R e i j)‖ ≤ (2 * H) ^ (e - 1) := by
  have hH : 0 ≤ H := (norm_nonneg _).trans (hg i.1 0 0)
  simp only [jetSymPowMatrix]
  rw [map_trunc_mul_apply, map_symPowMatrix, trunc_mul_apply2]
  split_ifs with hi
  · refine norm_symPowMatrix_le (fun a b => ?_) e _ j
    rw [Matrix.map_apply, Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [hg]
  · rw [norm_zero]
    exact pow_nonneg (by linarith) _

theorem house_jetSymPowMatrix_le {L : Type} [Field L] [NumberField L] (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((mappedLift v i j : 𝓞 L) : L) ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : JetIndex R)
    (j : Fin e) : NumberField.house ((jetSymPowMatrix mappedLift R e i j : 𝓞 L) : L) ≤ (2 * H) ^ (e - 1) := by
  rw [NumberField.house, NumberField.canonicalEmbedding.norm_le_iff]
  intro τ
  exact norm_map_jetSymPowMatrix_le (τ.comp (algebraMap (𝓞 L) L)) mappedLift
    (fun v a b => (NumberField.norm_embedding_le_house _ τ).trans (hg v a b)) R e i j

end ZeroEstimates.Field
