import PCurvature.ZeroEstimate.DifferentialEquation.LinearDependence
import PCurvature.ZeroEstimate.DifferentialEquation.OneVariable

namespace PCurvatureTheory.Zero
open Polynomial Filter Module IsLocalRing
open scoped PowerSeries
variable (ι : Type) [Fintype ι] [DecidableEq ι]

section

variable {ι} {κ K : Type} [Field κ] [Field K] [Algebra κ K] {n : ℕ}

noncomputable def Filling.tensor (f : Fin n → K[X]) : MvPolynomial (Fin n) K := ∏ l, aeval (MvPolynomial.X l) (f l)

theorem Filling.totalDegree_tensor {f : Fin n → K[X]} {d : ℕ} (h : ∀ l, (f l).natDegree ≤ d) : (tensor f).totalDegree ≤ n * d := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ d fun l _ => ?_).trans (by simp))
  rw [aeval_eq_sum_range]
  exact MvPolynomial.totalDegree_finsetSum_le fun i hi => (MvPolynomial.totalDegree_smul_le _ _).trans <|
    (MvPolynomial.totalDegree_X_pow _ _).trans_le ((Finset.mem_range_succ_iff.1 hi).trans (h l))

theorem Filling.tensor_sub_mem {f g : Fin n → K[X]} {v : ℕ} (h : ∀ l, X ^ v ∣ f l - g l) :
    tensor f - tensor g ∈ MvPolynomial.idealOfVars (Fin n) K ^ v := by
  rw [← Ideal.Quotient.eq, tensor, tensor, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => Ideal.Quotient.eq.2 ?_
  exact Ideal.mem_of_dvd _ (by simpa using _root_.map_dvd (aeval (MvPolynomial.X l : MvPolynomial (Fin n) K)) (h l))
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self l)) v)

theorem Filling.equation [CharZero K] {C m u v : ℕ} {q : κ[X]} {S : Sys K ι} {G : Matrix ι ι K[X]} {Δ : K[X]} {A : ℕ → Matrix ι ι K[X]}
    (hq : S.q = q.map (algebraMap κ K)) (hG : G.map (coeff · 0) = 1) (hΔ : Δ ≠ 0) (hd : ∀ i a b, (A i a b).natDegree ≤ C * (i + 1))
    (hA : ∀ i, Δ • (nabla S.q S.A)^[i] G = A i * G) (hu : v + m ≤ u)
    (hv : m ^ n * (n * (C * m)) < v * (m ^ n - jetRank κ n u (G.map (fun a : K[X] => (a : K⟦X⟧)) * S.fund))) : Equation q S.A G n := by
  obtain ⟨H, hH⟩ := exists_close S G hq hG Δ u v
  generalize G.map (fun a : K[X] => (a : K⟦X⟧)) * S.fund = Z at hH hv
  have (j : (Fin n → ι) × (Fin n → ι)) : ∃ L : ((Fin n → ι) → (Fin n → ι) → K) →ₗ[κ] MvPolynomial (Fin n) K,
      ∀ w, L w = ∑ c, w j.1 c • tensor fun l => H (c l) (j.2 l) :=
    ⟨⟨⟨fun w => ∑ c, w j.1 c • tensor fun l => H (c l) (j.2 l), by simp [add_smul, Finset.sum_add_distrib]⟩, by simp [Finset.smul_sum]⟩, fun _ => rfl⟩
  choose L hL using this
  obtain ⟨D, h0, hD⟩ := exists_relation (d := n * (C * m)) (v := v)
    (fun (β : Fin n → Fin m) (j : (Fin n → ι) × (Fin n → ι)) => tensor fun l => A (β l) (j.1 l) (j.2 l))
    (fun β (γ : Fin n → Fin u) => tensor fun l => (q * derivative ·)^[β l] (X ^ (γ l : ℕ)))
    (fun γ (a b : Fin n → ι) => ∏ l, PowerSeries.coeff (γ l) (Z (a l) (b l))) L
    (fun β j => totalDegree_tensor fun l => (hd _ _ _).trans (Nat.mul_le_mul_left _ (β l).2))
    (fun β j => by
      convert tensor_sub_mem fun l => hH (β l) _ (by omega) (hA _) (j.1 l) (j.2 l) using 2
      simp only [hL, tensor, map_sum, map_mul, map_smul, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.prod_smul, map_prod, aeval_map_algebraMap]
      congr! 3 with γ _ l
      simpa using (aeval_algHom_apply (MvPolynomial.mapAlgHom (Algebra.ofId κ K)) (MvPolynomial.X l) _).symm)
    (by simpa [jetRank] using hv)
  refine ⟨m, D, h0, fun a b => ?_⟩
  have : tensor (fun _ : Fin n => Δ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ h => hΔ <| by
    simpa [← aeval_algHom_apply] using congrArg (MvPolynomial.aeval fun _ => (X : K[X])) h
  have e (β : Fin n → Fin m) : (tensor fun l => (nabla S.q S.A)^[β l] G (a l) (b l)) * tensor (fun _ => Δ) =
      ∑ c : Fin n → ι, (tensor fun l => A (β l) (a l) (c l)) * tensor fun l => G (c l) (b l) := by
    have (i : ℕ) (a b : ι) : (nabla S.q S.A)^[i] G a b * Δ = ∑ c, A i a c * G c b := (mul_comm _ _).trans (congrFun₂ (hA i) a b)
    simp only [tensor, ← Finset.prod_mul_distrib, ← map_mul, this, map_sum, Fintype.prod_sum]
  rw [← hq]
  refine (mul_eq_zero_iff_right this).1 (show (∑ β, _ * tensor _) * _ = 0 from ?_)
  simp only [Finset.sum_mul, mul_assoc, e, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun c _ => by simp only [← mul_assoc, ← Finset.sum_mul, hD (a, c), zero_mul]

end

theorem exists_equation (C : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ c > (0 : ℝ), ∀ᶠ u : ℕ in atTop, ∀ (κ K : Type) [Field κ] [Field K] [CharZero K] [Algebra κ K] (q : κ[X]) (S : Sys K ι) (G : Matrix ι ι K[X]) (Δ : K[X]),
      S.q = q.map (algebraMap κ K) → G.map (coeff · 0) = 1 → Δ ≠ 0 →
      (∀ i, ∃ A : Matrix ι ι K[X], (∀ a b, (A a b).natDegree ≤ C * (i + 1)) ∧ Δ • (nabla S.q S.A)^[i] G = A * G) →
      jetRank κ n u (G.map (fun a : K[X] => (a : K⟦X⟧)) * S.fund) < c * u ^ n → Equation q S.A G n := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * (n * C) + 2 := ⟨_, rfl⟩
  have h0 : 0 < N := by omega
  refine ⟨(2 * (2 * N) ^ n)⁻¹, by positivity, (eventually_ge_atTop N).mono fun u hu κ K _ _ _ _ q S G Δ hq hG hΔ h hs => ?_⟩
  choose A hd hA using h
  have h1 := Nat.div_pos hu h0
  have h2 := Nat.mul_div_le u N
  have h3 := Nat.lt_mul_div_succ u h0
  generalize u / N = m at h1 h2 h3
  refine Filling.equation (m := m) (u := u) (v := (2 * (n * C) + 1) * m) hq hG hΔ hd hA (by subst hN; linarith) ?_
  generalize jetRank κ n u (G.map (fun a : K[X] => (a : K⟦X⟧)) * S.fund) = s at hs
  have h4 : 2 * (2 * N) ^ n * s < u ^ n := by exact_mod_cast (lt_inv_mul_iff₀ (by positivity)).1 hs
  have h5 : u ^ n ≤ (2 * N) ^ n * m ^ n := mul_pow (2 * N) m n ▸ Nat.pow_le_pow_left (by nlinarith) n
  have h6 : 2 * s < m ^ n := Nat.lt_of_mul_lt_mul_left (a := (2 * N) ^ n) (by linarith)
  have h7 : m ^ n ≤ 2 * (m ^ n - s) := by omega
  have h8 : 0 < m * (m ^ n - s) := Nat.mul_pos h1 (by omega)
  linarith [Nat.mul_le_mul_right (n * (C * m)) h7]

end PCurvatureTheory.Zero
