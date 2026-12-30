import PCurvature.ZeroEstimate.Basic
import PCurvature.ZeroEstimate.FrobeniusAntecedent.FrameChanges

noncomputable section
namespace PCurvatureTheory.Zero.Antecedent
open PowerSeries Finset
variable {κ R ι : Type*} [Field κ] [CommRing R] [Algebra κ R] [Fintype ι] [DecidableEq ι] {p n N M : ℕ} {Y Z : Matrix ι ι R⟦X⟧}

def jet (Y : Matrix ι ι R⟦X⟧) (N : ℕ) (γ : Fin n → ℕ) (x : Fin n → Fin (N + 1) × ι × ι) : R :=
  ∏ i, coeff (γ i) (X ^ ((x i).1 : ℕ) * Y (x i).2.1 (x i).2.2)

theorem Over.exists_sum {D j : ℕ} (h : Over Y D M Z) (le : j + D ≤ N) (a b : ι) :
    ∃ c : Fin (N + 1) × ι → R, ∀ m < M, coeff m (X ^ j * Z a b) = ∑ x, c x * coeff m (X ^ (x.1 : ℕ) * Y x.2 b) := by
  obtain ⟨H, hH, e⟩ := over_iff.1 ((h.smul (Polynomial.natDegree_X_pow_le j)).mono le le_rfl)
  refine ⟨fun x => (H a x.2).coeff x.1, fun m hm => ?_⟩
  have := X_pow_dvd_iff.1 (e a b) m hm
  rw [map_sub, sub_eq_zero, Matrix.smul_apply, Polynomial.coe_pow, Polynomial.coe_X, smul_eq_mul] at this
  rw [this, Fintype.sum_prod_type_right, Matrix.mul_apply, map_sum]
  refine sum_congr rfl fun c _ => ?_
  conv_lhs => rw [up_apply, (H a c).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hH a c)), ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp [sum_mul, mul_assoc, sum_range]

theorem exists_jets {hp : p ≠ 0} {D u : ℕ} (h : Over Y D (u * p) (ex hp Z)) (le : p + D ≤ N) (n : ℕ) :
    ∃ (σ : Type) (_ : Fintype σ) (γ : σ → Fin n → ℕ), Fintype.card σ = p ^ n * jetRank κ n u Z ∧ (∀ s i, γ s i < u * p) ∧
      LinearIndependent κ fun s => jet Y N (γ s) := by
  obtain ⟨σ, β, inj, span, ind⟩ := exists_linearIndependent' κ fun (β : Fin n → Fin u) (a b : Fin n → ι) => ∏ i, coeff (β i) (Z (a i) (b i))
  have := Fintype.ofInjective β inj
  have lt (s : (Fin n → Fin p) × σ) (i) : p * β s.2 i + s.1 i < u * p := by nlinarith [(β s.2 i).2, (s.1 i).2]
  refine ⟨(Fin n → Fin p) × σ, inferInstance, fun s i => p * β s.2 i + s.1 i, ?_, lt, Fintype.linearIndependent_iff.2 fun ℓ e ⟨j, s⟩ => ?_⟩
  · rw [jetRank, Set.finrank, ← span, finrank_span_eq_card ind]
    simp
  refine Fintype.linearIndependent_iff.1 ind (fun s => ℓ (j, s)) ?_ s
  ext a b
  have : ∑ s, ℓ s • ∏ i, coeff (p * β s.2 i + s.1 i) (X ^ (j i : ℕ) * ex hp Z (a i) (b i)) = 0 := by
    choose c hc using fun i => h.exists_sum (N := N) (j := j i) (by omega) (a i) (b i)
    simp only [fun s i => hc i _ (lt s i), Fintype.prod_sum, smul_sum, prod_mul_distrib]
    refine sum_comm.trans (sum_eq_zero fun x _ => ?_)
    simpa [jet, mul_sum] using congrArg (fun v => (∏ i, c i (x i)) * v fun i => ((x i).1, (x i).2, b i)) e
  simpa [coeff_shift_expand, Fintype.prod_ite_zero, ← funext_iff, Fintype.sum_prod_type_right] using this

end PCurvatureTheory.Zero.Antecedent
