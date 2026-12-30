module

public import AbcConjecture.Foundations.Places.FiltrationHeights
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace SectionHeight
open HarderNarasimhan PP.Sub
variable {k : ℕ}

abbrev Rows (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem card_Rows (R : Fin k → ℕ) : Fintype.card (Rows R) = 2 * ∑ v, R v := by
  simp [Finset.mul_sum]

def co (gz : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (Rows R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * formMat (gz i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (Rows R) := directSumSub fun i => (z i.1).step (R i.1 - i.2)

theorem intCastMatrix_jet {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    intCastMatrix₂ K (trunc ℤ q e * formMat g.adjugate e) = jetMat (intCastMatrix₂ K g) q e := by
  have inv : formMat g.adjugate e * formMat g e = 1 := by
    rw [← formMat_mul, Matrix.mul_adjugate, hg, one_smul, formMat_one]
  have invK := congrArg (fun t => t.map (Int.castRingHom K)) inv
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), formMat_map _ g] at invK
  have cut : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  rw [jetMat, ← cut]
  exact (Matrix.map_mul (f := Int.castRingHom K)).trans (congrArg _ (Matrix.inv_eq_left_inv invK).symm)

variable (D : Data M k) {gz : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem intCastMatrix_co (hg : ∀ v, D.g v = intCastMatrix₂ K (gz v)) (one : ∀ v, (gz v).det = 1) (e : ℕ) :
    intCastMatrix₂ K (co gz D.R e) = Matrix.of fun i j => jetMat (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext i j
  rw [Matrix.of_apply, hg, ← intCastMatrix_jet (one i.1)]
  rfl

theorem Gam_eq (hg : ∀ v, D.g v = intCastMatrix₂ K (gz v)) (one : ∀ v, (gz v).det = 1) (e : ℕ) :
    D.Gam e = (lam D.z D.R).comap (intCastMatrix₂ K (co gz D.R e)) := by
  refine ext_mem fun x => ?_
  simp only [D.Gam_eq_jets, intCastMatrix_co D hg one, FiniteLengthSystem.mem_iInf_of_finite, mem_comap, filtrationLattice, lam, mem_directSumSub, Sigma.forall]
  rfl

theorem map_co_top (hg : ∀ v, D.g v = intCastMatrix₂ K (gz v)) (one : ∀ v, (gz v).det = 1) {e : ℕ} (he : 2 * D.RR ≤ e) :
    (⊤ : M.Sub (Fin e)).map (intCastMatrix₂ K (co gz D.R e)) = ⊤ := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + ∑ v, 2 * D.R v :=
    ⟨e - 2 * D.RR, by rw [← Finset.mul_sum]; exact (Nat.sub_add_cancel he).symm⟩
  rw [intCastMatrix_co D hg one]
  exact (hermite D.g D.det D.apart (fun v => 2 * D.R v) e).1
end Field

theorem abs_coeff_mul_lin {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have term : ∀ {c : ℤ} (_ : |c| ≤ H) j, |p.coeff j * c| ≤ B * H := fun hc j =>
    (abs_mul _ _).trans_le (mul_le_mul (hp j) hc (abs_nonneg _) hB)
  have shifted : |(p * C a * X).coeff i| ≤ B * H := by
    cases i with
    | zero => simpa using mul_nonneg hB ((abs_nonneg _).trans ha)
    | succ i => simpa only [coeff_mul_X, coeff_mul_C] using term ha i
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
  linarith [abs_add_le ((p * C a * X).coeff i) (p.coeff i * b), term hb i]

theorem abs_coeff_mul_lin_pow {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact abs_coeff_mul_lin ih ha hb i

theorem abs_formMat_le {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |formMat g e i j| ≤ (2 * H) ^ (e - 1) := by
  have one : ∀ i, |(1 : ℤ[X]).coeff i| ≤ 1 := fun i => by
    rw [coeff_one]
    split_ifs <;> simp
  have h := abs_coeff_mul_lin_pow (abs_coeff_mul_lin_pow one (hg 0 0) (hg 0 1) j) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt j.2)] at h

open Arith hiding X
variable {A : Arith} (E : IntegerNodeData A k)

theorem abs_intMatrix_le_height (v : Fin k) (i j : Fin 2) : |E.gz v i j| ≤ E.H := by
  have le : (E.gz v i j).natAbs ≤ supNorm (E.gz v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.gz v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

theorem one_le_H (hR : 1 ≤ E.RR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.gz v = 0 := by
    ext i j
    simpa [h] using abs_intMatrix_le_height E v i j
  simpa [zero] using E.one v

theorem normLe_co (e : ℕ) : NormLe (intCastMatrix₂ ℚ (co E.gz E.R e)) ((2 * E.H) ^ (e - 1)) := by
  rintro ⟨v, i⟩ j
  have adj : ∀ a b, |(E.gz v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using abs_intMatrix_le_height E v _ _
  have int : |co E.gz E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using abs_formMat_le adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

theorem word_lam : A.Word (lam E.z E.R) := word_tensorDirectSum fun i => (E.fin i.1).2 _

theorem red_lam (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.reduceFiltration P (E.z v)) E.R := red_tensorDirectSum P _

theorem sum_levels (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem degTw_lam (d : Degree A) (ν : Twist A) : d.degTw ν (lam E.z E.R) = ∑ v, -d.Dnu ν (E.z v) := by
  rw [lam, d.degTw_familyDirectSum ν fun i : Rows E.R => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.Dnu_eq_sum ν (E.fin v) (E.int v), neg_neg, sum_levels _ fun a => d.degTw ν ((E.z v).step a),
    Finset.sum_range]

end SectionHeight
end AbcFoundations
