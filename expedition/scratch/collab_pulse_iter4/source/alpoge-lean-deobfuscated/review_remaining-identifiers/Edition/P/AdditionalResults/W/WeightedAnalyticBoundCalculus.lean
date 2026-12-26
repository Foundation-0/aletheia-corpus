/- Reading edition
Develops closure rules for weighted bounds on analytic functions and their derivatives
over the reduced domain. These cover transposition, monotonicity, sums, products and
weight shifts for matrix families.
-/

import P.AdditionalResults.R.ReducedDomainElementaryBounds

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.P
open Siegel2 Matrix Complex
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
variable {g M : ℕ} {w w' : Point3 g → ℝ} {f f' : Point3 g → ℂ} {n n' a b c : ℤ} {F F' : Point3 g → CoordinateFamily g} {v : Point3 g}

namespace EuclideanPlane

def EntrywiseScaledBound (n a b : ℤ) (F : Point3 g → CoordinateFamily g) : Prop :=
  ∀ i j, AdmissibleSubspaceSequence (fun v => (levelBoundConstant g : ℝ) ^ n * ((coordFunction v i i ^ 2) ^ a * (coordFunction v j j ^ 2) ^ b)) fun v => F v i j

theorem EntrywiseScaledBound.T (h : EntrywiseScaledBound n a b F) : EntrywiseScaledBound n b a fun v => (F v)ᵀ := fun i j => by
  simpa only [transpose_apply, mul_comm (_ ^ a)] using h j i

variable (tm : TM)
include tm

theorem mono (h : AdmissibleSubspaceSequence w f) (l : ∀ v ∈ LevelFunction g, w v ≤ w' v) : AdmissibleSubspaceSequence w' f := ((tm g w w' f f).2.2.1 h).1 l
theorem congr (h : AdmissibleSubspaceSequence w f) (e : ∀ v ∈ LevelFunction g, f v = f' v) : AdmissibleSubspaceSequence w f' := ((tm g w w f f').2.2.1 h).2.1 e
theorem add (h : AdmissibleSubspaceSequence w f) (h' : AdmissibleSubspaceSequence w' f') : AdmissibleSubspaceSequence (fun v => w v + w' v) fun v => f v + f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').1
theorem mul (h : AdmissibleSubspaceSequence w f) (h' : AdmissibleSubspaceSequence w' f') : AdmissibleSubspaceSequence (fun v => 2 * (w v * w' v)) fun v => f v * f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').2
theorem const (z : ℂ) : AdmissibleSubspaceSequence (fun _ : Point3 g => ‖z‖) fun _ => z := (tm g 0 0 0 0).1 z
omit tm in
theorem neg2 (h : AdmissibleSubspaceSequence w f) : AdmissibleSubspaceSequence w fun v => -f v := fun v hWitness =>
  ⟨(h v hWitness).1.neg, (norm_neg _).trans_le (h v hWitness).2.1, fun Δ => by simpa [fderiv_fun_neg] using (h v hWitness).2.2 Δ⟩
theorem sum2 {ι : Type} (s : Finset ι) {G : ι → Point3 g → ℂ} (h : ∀ i, AdmissibleSubspaceSequence w (G i)) :
    AdmissibleSubspaceSequence (fun v => s.card * w v) fun v => ∑ i ∈ s, G i v := by
  induction s using Finset.cons_induction_on with
  | empty => simpa using const (g := g) tm 0
  | cons i s hi ih => exact congr tm (mono tm (add tm (h i) ih) fun v _ => by
      rw [Finset.card_cons]; push_cast; linarith) fun v _ => by rw [Finset.sum_cons]

theorem EntrywiseScaledBound.of_const_mul_le {κ : ℝ} (hκ : κ ≤ levelBoundConstant g) (h : ∀ i j, AdmissibleSubspaceSequence (fun v => κ * ((levelBoundConstant g : ℝ) ^ n * ((coordFunction v i i ^ 2) ^ a *
    (coordFunction v j j ^ 2) ^ b))) fun v => F v i j) (l : n + 1 ≤ n' := by norm_num) : EntrywiseScaledBound n' a b F := fun i j =>
  mono tm (h i j) fun v _ => by
    have := (bound_constants g).2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (zpow_le_zpow_right₀ (by linarith) l)) (by positivity)
    rw [zpow_add_one₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
theorem EntrywiseScaledBound.le (h : EntrywiseScaledBound n a b F) (l : n + 1 ≤ n' := by norm_num) : EntrywiseScaledBound n' a b F :=
  .of_const_mul_le tm (κ := 1) (by linarith [(bound_constants g).2]) (fun i j => by simpa only [one_mul] using h i j) l
theorem EntrywiseScaledBound.add (h : EntrywiseScaledBound n a b F) (h' : EntrywiseScaledBound n a b F') (l : n + 1 ≤ n' := by norm_num) : EntrywiseScaledBound n' a b fun v => F v + F' v :=
  .of_const_mul_le tm (κ := 2) (by linarith [(bound_constants g).2]) (fun i j => mono tm (EuclideanPlane.add tm (h i j) (h' i j)) fun _ _ =>
    (two_mul _).ge) l
theorem EntrywiseScaledBound.sub2 (h : EntrywiseScaledBound n a b F) (h' : EntrywiseScaledBound n a b F') (l : n + 1 ≤ n' := by norm_num) : EntrywiseScaledBound n' a b fun v => F v - F' v := by
  simpa only [sub_eq_add_neg] using h.add tm (F' := fun v => -F' v) (fun i j => neg2 (h' i j)) l
theorem EntrywiseScaledBound.mul {b' m : ℤ} (h : EntrywiseScaledBound n a b F) (h' : EntrywiseScaledBound n' b' c F') (l : n + n' + 1 ≤ m := by norm_num)
    (e : b + b' = 0 := by norm_num) : EntrywiseScaledBound m a c fun v => F v * F' v :=
  .of_const_mul_le tm (bound_constants g).1 (fun i j => mono tm (sum2 tm Finset.univ fun k => mono tm (EuclideanPlane.mul tm (h i k) (h' k j))
    (w' := fun v => 2 * ((levelBoundConstant g : ℝ) ^ (n + n') * ((coordFunction v i i ^ 2) ^ a * (coordFunction v j j ^ 2) ^ c))) fun v hWitness => by
      have := (bound_constants g).2
      rw [mul_mul_mul_comm, ← zpow_add₀ (by positivity), mul_assoc, ← mul_assoc (_ ^ b),
        ← zpow_add₀ (pow_pos (diag_im_pos_and_scaled_ge_one hWitness k).1 2).ne', e, zpow_zero, one_mul]) fun v _ => by
      rw [Finset.card_fin, ← mul_assoc, mul_comm _ (2 : ℝ)]) l
theorem EntrywiseScaledBound.up (h : EntrywiseScaledBound n a b F) : EntrywiseScaledBound (n + 2) a (b + 1) F := fun i j => mono tm (h i j) fun v hWitness => by
  have := (bound_constants g).2
  rw [zpow_add₀ (by positivity), zpow_add_one₀ (pow_pos (diag_im_pos_and_scaled_ge_one hWitness j).1 2).ne', ← mul_assoc (_ ^ a), mul_mul_mul_comm]
  exact le_mul_of_one_le_right (by positivity) (diag_im_pos_and_scaled_ge_one hWitness j).2
theorem EntrywiseScaledBound.up' (h : EntrywiseScaledBound n a b F) : EntrywiseScaledBound (n + 2) (a + 1) b F := (h.T.up tm).T

end EuclideanPlane
end GrowthBounds.P
