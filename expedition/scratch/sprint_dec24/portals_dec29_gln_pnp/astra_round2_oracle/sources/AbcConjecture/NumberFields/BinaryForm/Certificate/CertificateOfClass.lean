module
public import AbcConjecture.NumberFields.BinaryForm.Certificate.ClassStatement

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.Cert
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace CertificateOfClassNonzero

theorem order_le {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end CertificateOfClassNonzero

theorem certOfClass : ∀ (_ : ClassDeriv) (_ : ClassIsobaric), CertificateOfClassNonzero := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have hγN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_dLe.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [mem_dEq.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, hh0, hh, hδ, hIh⟩ := hκ p hp K P₁ γ h0 hγ hγN
  refine ⟨h, δ, hh0, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (mem_span_cofactor_degree_le_of_mem_DI hγ (bar_mem_dEq (fun _ => Nat.succ_pos m) hh) hIh)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have hDI := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact CertificateOfClassNonzero.order_le hIc)
  simpa using hDI

end AbcNumberFields.BinaryForm.Cert
