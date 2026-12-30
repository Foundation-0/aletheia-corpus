module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneLowerBound.TernaryForms
public import AbcConjecture.Foundations.HarderNarasimhan.PlaneLowerBound.Cokernels
public import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.OperatorMatrices

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
namespace PlaneLowerBound
open HCone Hadamard HarderNarasimhan PP.Sub FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {n : ℕ}

def jet (H : Matrix (Fin 3) (Fin 3) K) : TernaryPolynomial K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem jet_lin (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : jet H (lin l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [jet, lin, Matrix.vecMul, dotProduct, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem natDegree_jet_coeff (H : Matrix (Fin 3) (Fin 3) K) (F : TernaryPolynomial K) (d : ℕ) :
    ((jet H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [jet, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  | add F G hF hG =>
    rw [map_add, coeff_add]
    exact natDegree_add_le_of_degree_le (hF d) (hG d)
  | mul_X F r hF =>
    rw [map_mul, jet, MvPolynomial.aeval_X, ← jet, mul_add, coeff_add, coeff_mul_C, mul_left_comm]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans (hF d)) ?_
    cases d with
    | zero => simp
    | succ d =>
      rw [coeff_X_mul, coeff_mul_C]
      exact natDegree_mul_le.trans (add_le_add (hF d) natDegree_linear_le)

abbrev Jet (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def jetCols {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → TernaryPolynomial K) : Matrix (Jet q) ι K := fun a j =>
  ((jet H (f j)).coeff a.1).coeff a.2
def ternaryJetMatrix (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (Jet q) (Mon n) K := jetCols H q fun m => mon K m.1

theorem ternaryJetMatrix_mul {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → TernaryPolynomial K}
    (hf : ∀ j, (f j).IsHomogeneous n) : ternaryJetMatrix H q n * ternaryCoeffMatrix f n = jetCols H q f := by
  ext a j
  exact sum_mon_mul_coeff (lcoeff K a.2 ∘ₗ (lcoeff K[X] a.1).restrictScalars K ∘ₗ (jet H).toLinearMap) (hf j)

def graded (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (Jet q) :=
  BundleJets.blockSum (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : Jet q)) fun d => A (d + 1)

theorem mem_graded {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (graded q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 := BundleJets.mem_blockSum _

theorem colength_graded (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    colength₂ (graded q A) = ∑ d ∈ Finset.range q, colength₂ (A (d + 1)) := by
  rw [graded, colength_blockSum Function.bijective_id, Finset.sum_range fun d => colength₂ (A (d + 1))]

theorem iInf_graded {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, graded q (A v) = graded q fun e => ⨅ v, A v e :=
  ext_mem fun _ => by simp only [BundleJets.mem_iInf, mem_graded]; exact forall_comm

theorem jet_pow_mul {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : TernaryPolynomial K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (jet H (lin l ^ j * F)).coeff d = rowLinearForm g 0 ^ j * f := by
  have e : jet H (lin l) = C (rowLinearForm g 0) * C (C c) * X := by
    simp only [jet_lin, hl, rowLinearForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul,
      map_zero]
    ring
  rw [map_mul, _root_.map_pow, e, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul,
    coeff_C_mul, coeff_X_pow_mul']
  refine ⟨_, ?_, rfl⟩
  split_ifs with h
  · have := (natDegree_C_mul_le (c ^ j) _).trans (natDegree_jet_coeff H F (d - j))
    exact FrobeniusContact.low_of_lt (by omega)
  · rw [mul_zero]
    exact WithBot.bot_lt_coe _

theorem map_lineCond_le {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (lineCond g z R n).map (ternaryJetMatrix H q n) ≤ graded q (FrobeniusContact.flag g' fun j => z.step (R - j)) := by
  rw [lineCond, PP.Sub.map_map, ternarySymPowerMatrix_eq, ternaryJetMatrix_mul H q (isHomogeneous_linMon g)]
  rintro _ ⟨x, hx, rfl⟩
  refine mem_graded.2 fun d => ?_
  have e : (fun i => act M.W (jetCols H q fun m : Mon n => linMon g m.1) x ⟨d, i⟩) =
      ∑ m : Mon n, FrobeniusContact.vec (d + 1) ((jet H (linMon g m.1)).coeff d) (x m) := by
    funext i
    rw [act_apply, Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun m _ => ?_
  obtain ⟨f, hf, e⟩ := jet_pow_mul hl (m.1 0) (lin (g 1) ^ m.1 1 * lin (g 2) ^ m.1 2) d
  rw [linMon, Fin.prod_univ_three, mul_assoc, e]
  refine FrobeniusContact.vec_mem_flag hg' _ (fun r hr => z.anti ?_ ((mem_directSumSub _ _).1 hx m)) hf
  exact sub_le_sub_left (Nat.cast_le.2 hr) _

end PlaneLowerBound
end AbcFoundations.JetTheory
