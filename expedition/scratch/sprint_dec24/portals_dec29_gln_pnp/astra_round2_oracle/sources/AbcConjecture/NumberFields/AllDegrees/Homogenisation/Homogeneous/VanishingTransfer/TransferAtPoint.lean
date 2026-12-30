import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.TransferAtPointStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.E.Homog (Tw' tT kap omH omN HomogenizeAtWeight WeightHomogenisation homogenisingSubst wEq t0)

namespace EndOf

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem natWeight_le_of_deg_le (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : Mon (fun _ : Tw' ι Unit s => n))
    (h : deg p (omH n k τ) a ≤ E) : AbcNumberFields.E.Homog.wtN p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : Tw' ι Unit s, omH n k τ t = (omN n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [omH, omN]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (AbcNumberFields.E.Homog.wtN p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * deg p (omH (m + 1) k τ) a := by
    simp only [AbcNumberFields.E.Homog.wtN, deg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, dv]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (AbcNumberFields.E.Homog.wtN p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : AbcNumberFields.E.Homog.wtN p (m + 1) k τ a ≤ p ^ m * E)

theorem homogenisation_mem_weightPiece (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : O (JetTheory.Kb p) (fun _ : Tw' ι Unit s => n))
    (hF : ∀ a ∈ F.support, AbcNumberFields.E.Homog.wtN p n k τ a ≤ N) :
    WeightHomogenisation p (JetTheory.Kb p) n k hn τ N F ∈ wEq p (JetTheory.Kb p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show AbcNumberFields.E.Homog.wtN p n k τ _ = N
  have h1 : AbcNumberFields.E.Homog.wtN p n k τ (Finsupp.single (t0 (ι := ι) (φ := Unit) (s := s) n hn) (N - AbcNumberFields.E.Homog.wtN p n k τ a)) =
      N - AbcNumberFields.E.Homog.wtN p n k τ a := by
    show Finsupp.weight (fun v : Var (fun _ : Tw' ι Unit s => n) => omN n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show AbcNumberFields.E.Homog.wtN p n k τ (a + _) = AbcNumberFields.E.Homog.wtN p n k τ a + AbcNumberFields.E.Homog.wtN p n k τ _ from map_add _ _ _, h1]
  omega

end EndOf

open EndOf in
theorem endOf : EndOf := by
  intro _ _ hScaleProperty hEval hPhi ι s n k hn τ p _ E P hP m z' hmz hzero
  set c : JetTheory.Kb p := (z' tT).coeff 0 with hcdef
  have hmc : m.coeff 0 * c = 1 := by
    rw [hcdef, ← WittVector.mul_coeff_zero, hmz, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hmc
    exact zero_ne_one hmc
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : Tw' ι Unit s → Witt p := fun l => WittVector.teichmuller p (c⁻¹ ^ omN n k τ l) * z' l with hx
  have hxt : (x tT).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show omN n k τ (tT : Tw' ι Unit s) = 1 from rfl, pow_one, ← hcdef, inv_mul_cancel₀ hc]
  have hW := homogenisation_mem_weightPiece (k := k) hn τ (p ^ (n - 1) * E)
    (homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ P)
    fun a ha => natWeight_le_of_deg_le hn τ E a (((Finsupp.mem_supported (JetTheory.Kb p) _).mp hP) ha)
  have h1 := hScaleProperty ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (JetTheory.Kb p) _ z' (WeightHomogenisation p (JetTheory.Kb p) n k hn τ (p ^ (n - 1) * E)
      (homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ P)) = 0 := hzero
  rw [h0, mul_zero] at h1
  have h2 : ev (JetTheory.Kb p) _ x (homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ P) = 0 := by
    rw [← hEval ι s n k hn τ p E _ x hxt]
    exact h1
  have hv : (WittVector.teichmuller p c * m) * x tT = 1 := by
    simp only [hx]
    rw [show omN n k τ (tT : Tw' ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' tT) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' tT) by ring, hcc, hmz, one_mul]
  rw [hPhi ι s n k τ p P x _ hn hxt hv] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (JetTheory.Kb p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show omN n k τ (Sum.inl l : Tw' ι Unit s) = kap n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ kap n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ kap n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ kap n k τ l *
        (m ^ kap n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end AbcNumberFields.DegreeFree.Homog
