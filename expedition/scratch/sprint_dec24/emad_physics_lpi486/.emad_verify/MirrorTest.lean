module
public import Physics.Frame.Configuration
public import Mathlib.LinearAlgebra.Matrix.PosDef
@[expose] public section
namespace Physics.Alike
noncomputable section
open Dynamics.OneStructure FieldTheory.Foundation
open scoped Matrix
variable {d : ℕ}

/-- Reflection in the zero-sum hyperplane along the metric normal G⁻¹1.
For symmetric G, this normal pairs with x to give the sum of x. -/
def metricMirror (G : M d) (x : Index d → ℝ) : Index d → ℝ :=
  let v := G⁻¹ *ᵥ (1 : Index d → ℝ)
  fun i => x i - (2 * (∑ j, x j) / (∑ j, v j)) * v i

/-- Only the normal line matters. The algebraic criterion works even without symmetry. -/
theorem metricMirror_iff (G : M d) (unit : IsUnit G.det)
    (nz : (∑ i, (G⁻¹ *ᵥ (1 : Index d → ℝ)) i) ≠ 0) :
    metricMirror G = theta ↔ ∃ l : ℝ, G *ᵥ (1 : Index d → ℝ) = l • (1 : Index d → ℝ) := by
  let v := G⁻¹ *ᵥ (1 : Index d → ℝ)
  let n : ℝ := (d+3 : ℕ)
  have hn : n ≠ 0 := by unfold n; positivity
  have sum : (∑ _i : Index d, (1:ℝ)) = n := by simp [Index,n]
  have gv : G *ᵥ v = 1 := by
    unfold v
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv G unit,Matrix.one_mulVec]
  constructor
  · intro h
    have line : (1 : Index d → ℝ) = (n / ∑ j, v j) • v := by
      funext i
      have e := congrFun (congrFun h 1) i
      simp only [metricMirror,theta,mean,Pi.one_apply,sum] at e
      change 1 - 2*n/(∑ j, v j)*v i = 1 - 2*(n/n) at e
      rw [div_self hn] at e
      change (1 : ℝ) = n / (∑ j, v j) * v i
      linear_combination e/2
    exact ⟨_,(congrArg (G *ᵥ ·) line).trans (by rw [Matrix.mulVec_smul,gv])⟩
  · rintro ⟨l,hl⟩
    have line : l • v = 1 := by
      unfold v
      rw [← Matrix.mulVec_smul,← hl,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul G unit,
        Matrix.one_mulVec]
    have coord (i) : l * v i = 1 := congrFun line i
    have total : l * ∑ i, v i = n := by rw [Finset.mul_sum]; simp_rw [coord]; exact sum
    funext x i
    change x i - 2*(∑ j, x j)/(∑ j, v j)*v i = x i - 2*((∑ j, x j)/n)
    change (∑ j, v j) ≠ 0 at nz
    field_simp
    linear_combination 2*(∑ j, x j)*(v i*total - (∑ j, v j)*coord i)

/-- An anisotropic positive definite diagonal metric changes the mirror. -/
theorem anisotropic :
    let G : M 2 := Matrix.diagonal ![2,1,1,1,1]
    G.PosDef ∧ (∑ i, (G⁻¹ *ᵥ (1 : Index 2 → ℝ)) i) = 9/2 ∧ metricMirror G ≠ theta := by
  intro G
  have pd : G.PosDef := Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
  have unit := (Matrix.isUnit_iff_isUnit_det G).mp pd.isUnit
  have solve : G *ᵥ ![1/2,1,1,1,1] = 1 := by
    funext i
    fin_cases i <;> norm_num [G,Matrix.mulVec_diagonal]
  have inv : G⁻¹ *ᵥ (1 : Index 2 → ℝ) = ![1/2,1,1,1,1] := by
    rw [← solve,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul G unit,Matrix.one_mulVec]
  have total : (∑ i, (G⁻¹ *ᵥ (1 : Index 2 → ℝ)) i) = 9/2 := by
    rw [inv]
    norm_num [Index,Fin.sum_univ_succ]
  refine ⟨pd,total,?_⟩
  rw [Ne,metricMirror_iff G unit (by rw [total]; norm_num)]
  rintro ⟨l,e⟩
  have a := congrFun e 0
  have b := congrFun e 1
  norm_num [G,Matrix.mulVec_diagonal] at a b
  linarith

/-- The unsigned edge incidence of the five-cycle gives G = 3I + adjacency.
Two different off-diagonal entries exclude every equicorrelated matrix. -/
theorem cycle_five :
    let A : M 2 := !![1,1,0,0,0; 0,1,1,0,0; 0,0,1,1,0; 0,0,0,1,1; 1,0,0,0,1]
    let G := 1 + Aᴴ * A
    G.PosDef ∧ G 0 1 ≠ G 0 2 ∧ metricMirror G = theta := by
  intro A G
  have pd : G.PosDef := Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self A)
  have unit := (Matrix.isUnit_iff_isUnit_det G).mp pd.isUnit
  have row : G *ᵥ (1 : Index 2 → ℝ) = (5:ℝ) • (1 : Index 2 → ℝ) := by
    unfold G
    rw [Matrix.add_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec]
    funext i
    fin_cases i <;> norm_num [A,Matrix.mulVec,dotProduct,Index,Fin.sum_univ_succ]
  have inv : (5:ℝ) • (G⁻¹ *ᵥ (1 : Index 2 → ℝ)) = 1 := by
    rw [← Matrix.mulVec_smul,← row,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul G unit,
      Matrix.one_mulVec]
  have nz : (∑ i, (G⁻¹ *ᵥ (1 : Index 2 → ℝ)) i) ≠ 0 := by
    intro h
    have e := congrArg (fun x : Index 2 → ℝ => ∑ i, x i) inv
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,h] at e
    norm_num [Index] at e
  refine ⟨pd,?_,(metricMirror_iff G unit nz).mpr ⟨5,row⟩⟩
  norm_num [G,A,Matrix.mul_apply,Matrix.one_apply,Index,Fin.sum_univ_succ]

#print axioms metricMirror
#print axioms metricMirror_iff
#print axioms anisotropic
#print axioms cycle_five
