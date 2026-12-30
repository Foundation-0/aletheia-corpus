import AbcConjecture.NumberFields.Elimination.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.GradedIdeal

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials

private theorem mem_supported_diff {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem mul_coordDegree_le {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : Var (constDepth r n)} (hv : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * dv p v ≤ dv p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [dv, constDepth, hv, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem varDegree_le_deg_monomial {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : Var (constDepth r n)} {a : Mon (constDepth r n)}
    (ha : a y ≠ 0) : dv p y ≤ deg p 1 a := by
  have h := deg_add (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, Elimination.deg_single] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := Elimination.deg_one_nonneg (p := p) (a.erase y)
  have h3 := varDegree_pos (p := p) y
  nlinarith

theorem dropCoordinateOf : DropCoordinateOf := by
  intro der dvd two ext pow ipw ifa nk p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ hδγ he hp hmeet
  classical
  by_contra hnot
  let M : Submonoid (O K (constDepth r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (DerivativeIdeal₂ p (c + 2 * δ) Q : Set (O K (constDepth r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx hxM => hnot ⟨x, hx, hxM.2, hxM.1⟩
  obtain ⟨q, hq, hJq, hqM⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 hqM hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, hR0, hRS, hRpow, hRdeg⟩ := pow p K r m S Q c γ δ e hS hQ hδ hδγ he hmeet
  have hRind : IndexGt p q (ρ * δ) R := by
    refine ipw p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ hRpow
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact hJq
  have hRle : R ∈ weightedDegreeLE p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have key' : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have key'' : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast key'
    exact mem_dLe.2 fun a ha => (mem_dLe.1 hRdeg a ha).trans key''
  obtain ⟨F, hFirr, hFR, hFind⟩ := ifa p K r (m + 1) q R (ρ * δ) hq hR0 hRle hRind
  have hF0 : F ≠ 0 := hFirr.ne_zero
  have hFS : F ∈ supported K S := dvd _ K S F R hR0 hRS hFR
  have hne : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hFq : F ∈ q := by
    obtain ⟨a, ha⟩ := hne
    have h := hFind a ha 0 (by
      rw [Elimination.deg_zero]
      exact div_nonneg (Elimination.deg_one_nonneg a) hp0.le)
    rwa [D_zero, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F hFq (mem_supported_diff hFS h))
  obtain ⟨v, hv0, hG0⟩ := nk p K r (m + 1) F hFirr
  set G := D p K (Finsupp.single v 1) F with hG
  have hdv : deg p 1 (Finsupp.single v 1) = dv p v := by
    rw [Elimination.deg_single, Nat.cast_one, one_mul]
  have hGq : G ∈ q := by
    refine hFind a ha _ ?_
    rw [hdv, le_div_iff₀ hp0, mul_comm]
    exact (mul_coordDegree_le hv0 hy).trans (varDegree_le_deg_monomial hay)
  have hGS : G ∈ supported K S := der p K r (m + 1) S hS _ F hFS
  have hGF : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' hne (deg p 1)
    have hFle : F ∈ weightedDegreeLE p _ K 1 (F.support.sup' hne (deg p 1)) :=
      mem_dLe.2 fun b hb => Finset.le_sup' (deg p 1) hb
    have hGle := D_dLe (Finsupp.single v 1) hFle
    have hH0 : H ≠ 0 := by
      rintro rfl
      exact hG0 (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hH0)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * dv p u) F H a₁ ha₁ b hb).2
    change deg p 1 a₁ + deg p 1 b ≤ deg p 1 d at hle
    rw [← hH] at hd
    have hdle := mem_dLe.1 hGle d hd
    rw [hdv, ht] at hdle
    have := Elimination.deg_one_nonneg (p := p) b
    have := varDegree_pos (p := p) v
    linarith
  obtain ⟨H, hHspan, hH0, hHS⟩ := two _ K S y F G hFirr hFS hGS hGF
  have hHq : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hFq, hGq⟩)) hHspan
  exact hH0 (hout H hHq hHS)

end AbcNumberFields.Elimination
