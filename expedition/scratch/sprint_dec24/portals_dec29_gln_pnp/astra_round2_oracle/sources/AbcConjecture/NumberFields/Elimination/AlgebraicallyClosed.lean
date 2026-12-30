import AbcConjecture.NumberFields.Elimination.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.GradedIdeal

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials

private theorem card_var (r n : ℕ) : Fintype.card (Var (constDepth r n)) = r * n := by
  let e : Var (constDepth r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem weight_eq_deg (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : Mon (constDepth r (m + 1))) :
    (weight (fun v : Var (constDepth r (m + 1)) => p ^ v.1.2) a : ℝ) = deg p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, dv, Pi.one_apply, one_mul, constDepth]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem elimClosedOf : ElimClosedOf := by
  intro zer fro low p _ K _ _ _ r m N Q γ hN hp hQ hγ hγN
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hkey : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold elimBound
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) := (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hQle : Q ∈ weightedDegreeLE p _ K 1 (N : ℕ) := mem_dLe.2 fun a ha => (mem_dEq.1 hγ a ha).le.trans hγN
  obtain ⟨ρ, R, hρ, hR0, hRs, hRJ, hRle⟩ :=
    zer p K r m Q N 1 (N + 1) hQ hQle Nat.one_pos hN (by rw [mul_one]) hkey
  set w : Var (constDepth r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have hRw : WeightLe w R (c * ρ) := by
    intro a ha
    have h1 := mem_dLe.1 hRle a ha
    have h2 := weight_eq_deg p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, hG0, hGs, hGJ, hGw⟩ := fro p (Var (constDepth r (m + 1))) K w _ _ R ρ c hρ hR0 hRs hRJ hRw
  have hGdeg : ∀ a ∈ G.support, deg p 1 a ≤ elimBound r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (Var (constDepth r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (hGw a ha)
    rw [weight_eq_deg p a, card_var, hc] at h1
    unfold elimBound
    push_cast at h1 ⊢
    have h2 : deg p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 hG0
  set G' := Elimination.comp p _ K (deg p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if deg p 1 a = deg p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', Elimination.comp, coeff_weightedHomogeneousComponent]
    rfl
  have hG'0 : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have hG'eq : G' ∈ dEq p _ K 1 (deg p 1 a₀) := by
    refine mem_dEq.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have hG's : G' ∈ supported K {v : Var (constDepth r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at hGs ⊢
    intro v hv
    obtain ⟨d, hd, hvd⟩ := (mem_vars_iff_mem_support v).1 hv
    exact hGs ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, hvd⟩)
  have hG'J : G' ∈ DerivativeIdeal₂ p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := Elimination.comp_mem_span (δ := deg p 1 a₀) hγ hGJ 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (DerivativeIdeal₂ p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (Elimination.D_mem hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, hbar⟩ := low p K r m G' (deg p 1 a₀) hG'0 hG's hG'eq
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (hGdeg a₀ ha₀)
  · rw [hbar]
    refine Elimination.DI_le_DI_of_le ?_ Q (Elimination.D_mem_of_mem hG'J I)
    push_cast
    linarith

end AbcNumberFields.Elimination
