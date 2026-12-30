import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.TaylorStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm (frameOrd)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (lowSum twist levelWeight)

theorem lowDiv (hF : FrameSubstDiv) : LowDiv := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (cop p (constDepth 2 (m + 1)) K P).support.filter (fun I => deg p 1 I < 1),
      ∃ R : O K (depOne r m), ev K (constDepth 2 (m + 1))
        ![L, WittVector.map C θ * L + uni p (depOne r m) K y ^ e * U] (D p K I P) = barVar p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ deg p 1 I := deg_nonneg (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * deg p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (cop p (constDepth 2 (m + 1)) K P).support.filter (fun I => deg p 1 I < 1),
    (if hI : I ∈ (cop p (constDepth 2 (m + 1)) K P).support.filter (fun I => deg p 1 I < 1) then R I hI else 0) *
      ev K (constDepth 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [lowSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
