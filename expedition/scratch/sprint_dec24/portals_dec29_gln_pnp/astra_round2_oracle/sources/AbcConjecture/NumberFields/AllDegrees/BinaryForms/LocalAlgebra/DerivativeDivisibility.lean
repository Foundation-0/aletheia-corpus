import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.TaylorStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm (framePoint frameOrd)

namespace FrameSubstDiv

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem ev_framePoint (θ : WittVector p K) (e : ℕ) (y : Letter r) (L U : WittVector p (O K (depOne r m)))
    (Q : O K (constDepth 2 (m + 1))) :
    ev K (constDepth 3 (m + 1)) ![L, uni p (depOne r m) K y, U] (ev K (constDepth 2 (m + 1)) (framePoint p K m θ e) Q) =
      ev K (constDepth 2 (m + 1)) ![L, WittVector.map C θ * L + uni p (depOne r m) K y ^ e * U] Q := by
  set φ := ev K (constDepth 3 (m + 1)) ![L, uni p (depOne r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : O K (constDepth 3 (m + 1)) →+* O K (depOne r m))
      (uni p (constDepth 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, uni p (depOne r m) K y, U] l) :=
    fun l => truncate_map_uni (dep := constDepth 3 (m + 1)) _ l
  have hC : WittVector.map (φ : O K (constDepth 3 (m + 1)) →+* O K (depOne r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [map_ev]
  refine DFunLike.congr_fun (ev_congr fun l => ?_) Q
  fin_cases l
  · simpa [framePoint, Pt.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : O K (constDepth 3 (m + 1)) →+* O K (depOne r m))
        (uni p (constDepth 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : O K (constDepth 3 (m + 1)) →+* O K (depOne r m))
        (uni p (constDepth 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (uni p (depOne r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : O K (constDepth 3 (m + 1)) →+* O K (depOne r m))
        (uni p (constDepth 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : O K (constDepth 3 (m + 1)) →+* O K (depOne r m))
        (WittVector.map C θ * uni p (constDepth 3 (m + 1)) K 0 +
          uni p (constDepth 3 (m + 1)) K 1 ^ e * uni p (constDepth 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + uni p (depOne r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem barVar_pow_dvd (y : Letter r) (L U : WittVector p (O K (depOne r m))) {N : ℕ} {s : ℝ}
    {Q : O K (constDepth 3 (m + 1))} (hQ : Q ∈ ordGe p K m s) (hs : (N : ℝ) ≤ s) :
    barVar p K r m y ^ N ∣ ev K (constDepth 3 (m + 1)) ![L, uni p (depOne r m) K y, U] Q := by
  have hb : barVar p K r m y ^ N = (uni p (depOne r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [barVar, bar, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (u0 m) := by
    have h : s ≤ (a (u0 m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (u0 m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (u0 m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, uni p (depOne r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end FrameSubstDiv

theorem frameSubstDiv : FrameSubstDiv := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (framePoint p K m θ e) (D p K I P) ∈ ordGe p K m (g - (e + m + 1) * deg p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := FrameSubstDiv.barVar_pow_dvd y L U hQ hN
  exact ⟨R, by rw [← FrameSubstDiv.ev_framePoint, hR]⟩

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
