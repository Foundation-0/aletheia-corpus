import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.NullSpaceStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace PlaceCofactor

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem deg_X_pow {v : Var dep} {k : ℕ} {a : Mon dep} (ha : a ∈ ((X v ^ k : O K dep)).support) :
    deg p 1 a = k * dv p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [deg, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem dLe_mono {γ γ' : ℝ} (h : γ ≤ γ') {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K 1 γ) : Q ∈ weightedDegreeLE p dep K 1 γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

def bottom {n : ℕ} (hn : 0 < n) (l : ι) : Var fun _ : ι => n := ⟨(l, 0), hn⟩

theorem pow_mul_degree_bottom_eq_one {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * dv p (bottom hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [dv, bottom, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem deg_bottom_pow {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : Mon fun _ : ι => n}
    (ha : a ∈ ((X (bottom hn l) ^ (p ^ (n - 1) * t) : O K fun _ : ι => n)).support) : deg p 1 a = t := by
  rw [deg_X_pow ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, pow_mul_degree_bottom_eq_one, mul_one]

theorem bottom_pow_mem {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (bottom hn l) ^ p ^ (n - 1) : O K fun _ : ι => n) ∈ weightedDegreeLE p (fun _ : ι => n) K 1 1 := by
  refine mem_dLe.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [deg_bottom_pow hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem bar_X_eq (hn : 0 < n) (l : ν) :
    bar p (fun _ : ν => n) (JetTheory.Kb p) (X l) = X (bottom hn l) ^ p ^ (n - 1) := by
  simp [bar, uni, bottom, hn]

theorem coeff_zero_rel (hn : 0 < n) (m : Witt p) (a b c : ν) :
    (eval₂ (WittVector.map C) (uni p (fun _ : ν => n) (JetTheory.Kb p)) (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (bottom hn a) - X (bottom hn b) * X (bottom hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, uni, bottom, hn]

theorem natCast_mul_mem {γ : ℝ} (N : ℕ) {Q : O (JetTheory.Kb p) fun _ : ν => n}
    (hQ : Q ∈ weightedDegreeLE p (fun _ : ν => n) (JetTheory.Kb p) 1 γ) :
    (N : O (JetTheory.Kb p) fun _ : ν => n) * Q ∈ weightedDegreeLE p (fun _ : ν => n) (JetTheory.Kb p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem pow_mem_null₀ (hn : 0 < n) (r : Pt p κ (O (JetTheory.Kb p) fun _ : ν => n)) (i : κ) {t k' : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ null₀ p (JetTheory.Kb p) n k' r := by
  rw [← pow_mul, null₀]
  refine ⟨X (bottom hn i) ^ (p ^ (n - 1) * t), ⟨mem_dGe.2 fun a ha => ?_, mem_dLe.2 fun a ha => ?_⟩, ?_⟩
  · rw [deg_bottom_pow hn i t ha]; exact_mod_cast ht
  · rw [deg_bottom_pow hn i t ha]; exact_mod_cast htk
  · change ev (JetTheory.Kb p) (fun _ : κ => n) r (X (bottom hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end PlaceCofactor

open PlaceCofactor in
theorem placeCofactor : PlaceCofactor := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [bar_X_eq hn a, bar_X_eq hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (bottom hn a) - X (bottom hn b) * X (bottom hn c) := by
    rw [hr, coeff_zero_rel hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have hfrob : (r i).coeff 0 ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1)) * X (bottom hn a) ^ p ^ (n - 1) -
      X (bottom hn b) ^ p ^ (n - 1) * X (bottom hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (bottom hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (bottom hn b) ^ p ^ (n - 1) * X (bottom hn c) ^ p ^ (n - 1)) := by
    rw [hfrob, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have htg : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := bottom_pow_mem (p := p) (K := JetTheory.Kb p) hn b
  have hc := bottom_pow_mem (p := p) (K := JetTheory.Kb p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z : O (JetTheory.Kb p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine dLe_mono ?_ (dLe_mul (natCast_mul_mem _ (dLe_pow hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : O (JetTheory.Kb p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right (pow_mem_null₀ hn r i ht0 (k' := k') (by omega))) ?_
    refine dLe_mono ?_ (dLe_mul (natCast_mul_mem _ (dLe_pow (dLe_mul hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub htg] at this ⊢
    linarith
end AbcNumberFields.DegreeFree.Homog.Balance
