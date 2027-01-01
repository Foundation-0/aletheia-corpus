import Ising.Shared.LowTemperature.DifferentialEquations.Euler
import Ising.Shared.Anisotropic.Domain.Partition
import Ising.Shared.Consequences.DifferentialEquations.ExpNoADE
import Ising.Shared.Consequences.DifferentialEquations.BivariateObstruction

/-!
# Euler versus ordinary `u`-derivatives in mixed jets (audit entry I10)

`manuscript/ising_obstructions_combined.tex`, l.171: "Setting `δ = u ∂_u`, replacing powers of
`δ` by ordinary `u`-derivatives amounts over `ℂ(q, u)` to an invertible triangular change of jet
variables." The library states the anisotropic theorem for the jets `δ^a ∂_q^b h`
(`SatisfiesADE₂`, `mixedJet`) and has the one-variable conversion only
(`lowTD_ordJet_succ`, `lowTD_aeval_phiX`).

* `combQA_ordJet G a b = ∂_u^a ∂_q^b G` and `combQA_SatisfiesADE₂Ord`: an algebraic partial
  differential equation over `ℂ[q, u]` in the ordinary mixed jets.
* `combQA_pow_mul_ordJet`, `combQA_mixedJet_eq_sum`: the triangular change of jets,
  `u^a ∂_u^a ∂_q^b G = Σ_{k ≤ a} s(a, k) δ^k ∂_q^b G` (Stirling numbers of the first kind, the
  coefficients of the falling factorial) and
  `δ^a ∂_q^b G = Σ_{k ≤ a} c(a, k) u^k ∂_u^k ∂_q^b G` with integers `c(a, k)`, `c(a, a) = 1`
  (Stirling numbers of the second kind): unitriangular up to the units `u^k` of `ℂ(q, u)`.
* `combQA_satisfiesADE₂_iff_ord`: `G` satisfies an equation in the jets `δ^a ∂_q^b G` iff it
  satisfies one in the jets `∂_u^a ∂_q^b G`.
* `combQA_aniso_main_ord`: Theorem `aniso:main` for ordinary `u`-derivatives: none of the four
  germs `𝓕, 𝒫, 𝒢, 𝒵` satisfies a nonzero algebraic partial differential equation in the jets
  `∂_u^a ∂_q^b h`.
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The ordinary mixed jet `∂_u^a ∂_q^b G` of a two-variable series. -/
noncomputable def combQA_ordJet (G : MvPowerSeries (Fin 2) ℂ) (a b : ℕ) :
    MvPowerSeries (Fin 2) ℂ :=
  (⇑(MvPowerSeries.pderiv 1))^[a] ((⇑(MvPowerSeries.pderiv 0))^[b] G)

/-- `G(q, u)` satisfies an algebraic differential equation over `ℂ(q, u)` in the ordinary mixed
jets: a nonzero polynomial with coefficients in `ℂ[q, u]` vanishes on the `∂_u^a ∂_q^b G`. -/
def combQA_SatisfiesADE₂Ord (G : MvPowerSeries (Fin 2) ℂ) : Prop :=
  ∃ P : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧
    MvPolynomial.aeval (fun ab : ℕ × ℕ ↦ combQA_ordJet G ab.1 ab.2) P = 0

/-- The coefficient ring `ℂ[q, u]` of the differential polynomials. -/
local notation "Kqu" => MvPolynomial (Fin 2) ℂ

/-- **I10**, ordinary jets from Euler jets:
`u^a ∂_u^a ∂_q^b G = Σ_{k ≤ a} s(a, k) δ^k ∂_q^b G`, where `s(a, k)` is the coefficient of `T^k`
in the falling factorial `T (T - 1) ⋯ (T - a + 1)` (so `s(a, a) = 1`). -/
theorem combQA_pow_mul_ordJet (G : MvPowerSeries (Fin 2) ℂ) (a b : ℕ) :
    MvPowerSeries.X 1 ^ a * combQA_ordJet G a b =
      ∑ k ∈ Finset.range (a + 1),
        (((descPochhammer ℤ a).coeff k : ℤ) : MvPowerSeries (Fin 2) ℂ) * mixedJet G k b := by
  have h := lowTD_aeval_phiX a ((⇑(MvPowerSeries.pderiv 0))^[b] G)
  rw [combQA_ordJet, ← h, lowTD_phiX, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_intCast, MvPolynomial.aeval_X]
  rfl

/-- The Euler operator on a rescaled ordinary jet:
`u ∂_u (u^k ∂_u^k ∂_q^b G) = k u^k ∂_u^k ∂_q^b G + u^(k+1) ∂_u^(k+1) ∂_q^b G`. -/
theorem combQA_eul_euler_ordJet (G : MvPowerSeries (Fin 2) ℂ) (k b : ℕ) :
    MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (MvPowerSeries.X 1 ^ k * combQA_ordJet G k b) =
      (k : MvPowerSeries (Fin 2) ℂ) * (MvPowerSeries.X 1 ^ k * combQA_ordJet G k b) +
        MvPowerSeries.X 1 ^ (k + 1) * combQA_ordJet G (k + 1) b := by
  rw [lowTD_X_mul_pderiv_pow_mul, combQA_ordJet, combQA_ordJet, Function.iterate_succ_apply']

/-- The Euler jets are obtained from each other by one more Euler derivative:
`δ^(a+1) ∂_q^b G = u ∂_u (δ^a ∂_q^b G)`. -/
theorem combQA_eul_mixedJet_succ (G : MvPowerSeries (Fin 2) ℂ) (a b : ℕ) :
    mixedJet G (a + 1) b = MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (mixedJet G a b) := by
  simp only [mixedJet, Function.iterate_succ_apply']

/-- **I10**, Euler jets from ordinary jets: there are integers `c(a, k)` with `c(a, a) = 1` and
`c(a, k) = 0` for `k > a` (the Stirling numbers of the second kind) such that
`δ^a ∂_q^b G = Σ_{k ≤ a} c(a, k) u^k ∂_u^k ∂_q^b G` for every series `G`. Together with
`combQA_pow_mul_ordJet` this is the invertible triangular change of jet variables over
`ℂ(q, u)`. -/
theorem combQA_mixedJet_eq_sum :
    ∃ c : ℕ → ℕ → ℤ, (∀ a, c a a = 1) ∧ (∀ a k, a < k → c a k = 0) ∧
      ∀ (G : MvPowerSeries (Fin 2) ℂ) (a b : ℕ), mixedJet G a b =
        ∑ k ∈ Finset.range (a + 1), ((c a k : ℤ) : MvPowerSeries (Fin 2) ℂ) *
          (MvPowerSeries.X 1 ^ k * combQA_ordJet G k b) := by
  refine ⟨fun a k ↦ (Nat.stirlingSecond a k : ℤ), fun a ↦ by simp [Nat.stirlingSecond_self],
    fun a k h ↦ by simp [Nat.stirlingSecond_eq_zero_of_lt h], fun G a b ↦ ?_⟩
  induction a with
  | zero => simp [mixedJet, combQA_ordJet]
  | succ a ih =>
    set y : ℕ → MvPowerSeries (Fin 2) ℂ := fun k ↦ MvPowerSeries.X 1 ^ k * combQA_ordJet G k b
      with hy
    have hterm : ∀ k, MvPowerSeries.X 1 * MvPowerSeries.pderiv 1
        (((Nat.stirlingSecond a k : ℤ) : MvPowerSeries (Fin 2) ℂ) * y k) =
        (k : MvPowerSeries (Fin 2) ℂ) * ((Nat.stirlingSecond a k : ℤ) : MvPowerSeries (Fin 2) ℂ)
          * y k + ((Nat.stirlingSecond a k : ℤ) : MvPowerSeries (Fin 2) ℂ) * y (k + 1) := by
      intro k
      rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_left_comm, hy]
      simp only [combQA_eul_euler_ordJet]
      ring
    have hshift : ∑ k ∈ Finset.range (a + 1), (k : MvPowerSeries (Fin 2) ℂ) *
        ((Nat.stirlingSecond a k : ℤ) : MvPowerSeries (Fin 2) ℂ) * y k =
        ∑ k ∈ Finset.range (a + 1), ((k + 1 : ℕ) : MvPowerSeries (Fin 2) ℂ) *
          ((Nat.stirlingSecond a (k + 1) : ℤ) : MvPowerSeries (Fin 2) ℂ) * y (k + 1) := by
      have h1 := Finset.sum_range_succ (fun k ↦ (k : MvPowerSeries (Fin 2) ℂ) *
        ((Nat.stirlingSecond a k : ℤ) : MvPowerSeries (Fin 2) ℂ) * y k) (a + 1)
      have h2 := Finset.sum_range_succ' (fun k ↦ (k : MvPowerSeries (Fin 2) ℂ) *
        ((Nat.stirlingSecond a k : ℤ) : MvPowerSeries (Fin 2) ℂ) * y k) (a + 1)
      simp only [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self a), Nat.cast_zero,
        Int.cast_zero, mul_zero, zero_mul, add_zero] at h1 h2
      rw [← h1, h2]
    rw [combQA_eul_mixedJet_succ, ih, map_sum, Finset.mul_sum, Finset.sum_congr rfl
      (fun k _ ↦ hterm k), Finset.sum_add_distrib, hshift, Finset.sum_range_succ' _ (a + 1),
      ← Finset.sum_add_distrib]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, Int.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.stirlingSecond_succ_succ]
    push_cast
    ring

/-- The weighted monomial evaluation behind the rescalings: evaluating `c y^v` at the family
`u^a D_(a,b)` gives `u^(wt v)` times its value at the family `D`, `wt v = Σ_(a,b) a v_(a,b)`. -/
theorem combQA_eul_aeval_monomial (D : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ) (v : ℕ × ℕ →₀ ℕ)
    (c : Kqu) :
    MvPolynomial.aeval (fun ab : ℕ × ℕ ↦ MvPowerSeries.X 1 ^ ab.1 * D ab)
        (MvPolynomial.monomial v c) =
      MvPowerSeries.X 1 ^ (v.sum fun i k ↦ i.1 * k) *
        MvPolynomial.aeval D (MvPolynomial.monomial v c) := by
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  have hprod : (v.prod fun i k ↦ (MvPowerSeries.X 1 ^ i.1 * D i) ^ k) =
      MvPowerSeries.X 1 ^ (v.sum fun i k ↦ i.1 * k) * v.prod fun i k ↦ D i ^ k := by
    simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  ring

/-- A sum of monomials with non-zero coefficients over the support of a non-zero polynomial
is non-zero. -/
theorem combQA_eul_sum_monomial_ne_zero (P : MvPolynomial (ℕ × ℕ) Kqu) (hP : P ≠ 0)
    (e : (ℕ × ℕ →₀ ℕ) → ℕ) :
    ∑ v ∈ P.support, MvPolynomial.monomial v (P.coeff v * MvPolynomial.X 1 ^ e v) ≠ 0 := by
  classical
  obtain ⟨v₀, hv₀⟩ := MvPolynomial.support_nonempty.mpr hP
  intro h0
  have hc := congrArg (fun p : MvPolynomial (ℕ × ℕ) Kqu ↦ p.coeff v₀) h0
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single v₀ (fun v _ hv ↦ by simp [hv])
      (fun h ↦ absurd hv₀ h), MvPolynomial.coeff_monomial] at hc
  simp only [↓reduceIte] at hc
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hv₀)
    (pow_ne_zero _ (MvPolynomial.X_ne_zero 1)) (hc.trans (by simp))

/-- **Rescaling up.** If `P ≠ 0` vanishes on a family `D_(a,b)`, then some `Q ≠ 0` vanishes on
the family `u^a D_(a,b)`: `Q = Σ_v c_v u^(W - wt v) y^v` with `W = max_v wt v`. -/
theorem combQA_eul_rescale_up (D : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ)
    (P : MvPolynomial (ℕ × ℕ) Kqu) (hP : P ≠ 0) (hPx : MvPolynomial.aeval D P = 0) :
    ∃ Q : MvPolynomial (ℕ × ℕ) Kqu, Q ≠ 0 ∧
      MvPolynomial.aeval (fun ab : ℕ × ℕ ↦ MvPowerSeries.X 1 ^ ab.1 * D ab) Q = 0 := by
  classical
  set wt : (ℕ × ℕ →₀ ℕ) → ℕ := fun v ↦ v.sum fun i k ↦ i.1 * k with hwt
  set W := P.support.sup wt
  refine ⟨_, combQA_eul_sum_monomial_ne_zero P hP fun v ↦ W - wt v, ?_⟩
  have hterm : ∀ v ∈ P.support, MvPolynomial.aeval
      (fun ab : ℕ × ℕ ↦ MvPowerSeries.X 1 ^ ab.1 * D ab)
      (MvPolynomial.monomial v (P.coeff v * MvPolynomial.X 1 ^ (W - wt v))) =
      MvPowerSeries.X 1 ^ W * MvPolynomial.aeval D (MvPolynomial.monomial v (P.coeff v)) := by
    intro v hv
    have hle : wt v ≤ W := Finset.le_sup (f := wt) hv
    rw [combQA_eul_aeval_monomial, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      map_mul, map_pow, lowTD_algebraMap_X_one]
    rw [show W = (W - wt v) + wt v by omega, pow_add]
    simp only [Nat.add_sub_cancel]
    ring
  rw [map_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← P.as_sum, hPx,
    mul_zero]

/-- **Rescaling down.** If `Q ≠ 0` vanishes on the family `u^a D_(a,b)`, then some `P ≠ 0`
vanishes on the family `D_(a,b)`: `P = Σ_v c_v u^(wt v) y^v`. -/
theorem combQA_eul_rescale_down (D : ℕ × ℕ → MvPowerSeries (Fin 2) ℂ)
    (Q : MvPolynomial (ℕ × ℕ) Kqu) (hQ : Q ≠ 0)
    (hQx : MvPolynomial.aeval (fun ab : ℕ × ℕ ↦ MvPowerSeries.X 1 ^ ab.1 * D ab) Q = 0) :
    ∃ P : MvPolynomial (ℕ × ℕ) Kqu, P ≠ 0 ∧ MvPolynomial.aeval D P = 0 := by
  classical
  refine ⟨_, combQA_eul_sum_monomial_ne_zero Q hQ fun v ↦ v.sum fun i k ↦ i.1 * k, ?_⟩
  have hterm : ∀ v ∈ Q.support, MvPolynomial.aeval D
      (MvPolynomial.monomial v (Q.coeff v * MvPolynomial.X 1 ^ (v.sum fun i k ↦ i.1 * k))) =
      MvPolynomial.aeval (fun ab : ℕ × ℕ ↦ MvPowerSeries.X 1 ^ ab.1 * D ab)
        (MvPolynomial.monomial v (Q.coeff v)) := by
    intro v _
    rw [combQA_eul_aeval_monomial, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      map_mul, map_pow, lowTD_algebraMap_X_one]
    ring
  rw [map_sum, Finset.sum_congr rfl hterm, ← map_sum, ← Q.as_sum, hQx]

/-- The substitution `φ₂(y_(a,b)) = Σ_{k ≤ a} s(a, k) y_(k,b)` of the mixed jet variables. -/
noncomputable def combQA_eul_phi (ab : ℕ × ℕ) : MvPolynomial (ℕ × ℕ) Kqu :=
  MvPolynomial.rename (fun k : ℕ ↦ (k, ab.2)) (lowTD_phiX ab.1)

/-- The inverse substitution `ψ₂(y_(a,b)) = ψ(y_a)` with second index `b`. -/
noncomputable def combQA_eul_psi (ab : ℕ × ℕ) : MvPolynomial (ℕ × ℕ) Kqu :=
  MvPolynomial.rename (fun k : ℕ ↦ (k, ab.2)) (lowTD_psiX ab.1)

/-- The one-variable substitutions are inverse to each other in the other order as well:
`φ(ψ(y_a)) = y_a`. -/
theorem combQA_eul_phiX_psiX (a : ℕ) :
    MvPolynomial.aeval lowTD_phiX (lowTD_psiX a) = MvPolynomial.X a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    have hlead : (descPochhammer ℤ a).coeff a = 1 := by
      have h := (monic_descPochhammer ℤ a).leadingCoeff
      rwa [Polynomial.leadingCoeff, descPochhammer_natDegree] at h
    rw [lowTD_psiX, map_sub, map_sum, MvPolynomial.aeval_X]
    simp only [map_mul, map_intCast]
    rw [Finset.sum_congr rfl (fun (k : Fin a) _ ↦ by rw [ih k k.isLt]), lowTD_phiX,
      Finset.sum_range_succ, hlead, Fin.sum_univ_eq_sum_range
        (fun k ↦ (((descPochhammer ℤ a).coeff k : ℤ) : MvPolynomial ℕ Kqu) * MvPolynomial.X k) a]
    simp

/-- `ψ₂(φ₂(y_(a,b))) = y_(a,b)`. -/
theorem combQA_eul_psi_phi (ab : ℕ × ℕ) :
    MvPolynomial.aeval combQA_eul_psi (combQA_eul_phi ab) = MvPolynomial.X ab := by
  rw [combQA_eul_phi, MvPolynomial.aeval_rename]
  have h := MvPolynomial.comp_aeval_apply (f := lowTD_psiX)
    (MvPolynomial.rename (R := Kqu) (fun k : ℕ ↦ (k, ab.2))) (lowTD_phiX ab.1)
  rw [lowTD_psi_phi, MvPolynomial.rename_X] at h
  exact h.symm

/-- `φ₂(ψ₂(y_(a,b))) = y_(a,b)`. -/
theorem combQA_eul_phi_psi (ab : ℕ × ℕ) :
    MvPolynomial.aeval combQA_eul_phi (combQA_eul_psi ab) = MvPolynomial.X ab := by
  rw [combQA_eul_psi, MvPolynomial.aeval_rename]
  have h := MvPolynomial.comp_aeval_apply (f := lowTD_phiX)
    (MvPolynomial.rename (R := Kqu) (fun k : ℕ ↦ (k, ab.2))) (lowTD_psiX ab.1)
  rw [combQA_eul_phiX_psiX, MvPolynomial.rename_X] at h
  exact h.symm

/-- The substitution `φ₂` evaluates on the Euler jets to the rescaled ordinary jets:
`φ₂(y_(a,b))(δ^• ∂_q^• G) = u^a ∂_u^a ∂_q^b G`. -/
theorem combQA_eul_aeval_phi (G : MvPowerSeries (Fin 2) ℂ) (ab : ℕ × ℕ) :
    MvPolynomial.aeval (fun ab : ℕ × ℕ ↦ mixedJet G ab.1 ab.2) (combQA_eul_phi ab) =
      MvPowerSeries.X 1 ^ ab.1 * combQA_ordJet G ab.1 ab.2 := by
  rw [combQA_eul_phi, MvPolynomial.aeval_rename]
  exact lowTD_aeval_phiX ab.1 ((⇑(MvPowerSeries.pderiv 0))^[ab.2] G)

/-- The substitution `ψ₂` evaluates on the rescaled ordinary jets to the Euler jets:
`ψ₂(y_(a,b))(u^• ∂_u^• ∂_q^• G) = δ^a ∂_q^b G`. -/
theorem combQA_eul_aeval_psi (G : MvPowerSeries (Fin 2) ℂ) (ab : ℕ × ℕ) :
    MvPolynomial.aeval
        (fun ab : ℕ × ℕ ↦ MvPowerSeries.X 1 ^ ab.1 * combQA_ordJet G ab.1 ab.2)
        (combQA_eul_psi ab) = mixedJet G ab.1 ab.2 := by
  have h := MvPolynomial.comp_aeval_apply (f := combQA_eul_phi)
    (MvPolynomial.aeval (R := Kqu) (fun ab : ℕ × ℕ ↦ mixedJet G ab.1 ab.2)) (combQA_eul_psi ab)
  rw [combQA_eul_phi_psi, MvPolynomial.aeval_X] at h
  simp only [combQA_eul_aeval_phi] at h
  exact h.symm

/-- **I10** (l.171): a nonzero algebraic differential equation in the jets `(u∂_u)^a ∂_q^b G`
exists iff one in the ordinary jets `∂_u^a ∂_q^b G` exists. -/
theorem combQA_satisfiesADE₂_iff_ord (G : MvPowerSeries (Fin 2) ℂ) :
    SatisfiesADE₂ G ↔ combQA_SatisfiesADE₂Ord G := by
  constructor
  · rintro ⟨P, hP, hPx⟩
    refine combQA_eul_rescale_down (fun ab : ℕ × ℕ ↦ combQA_ordJet G ab.1 ab.2)
      (MvPolynomial.aeval combQA_eul_psi P) (fun h0 ↦ hP ?_) ?_
    · have h := congrArg (MvPolynomial.aeval (R := Kqu) combQA_eul_phi) h0
      rw [MvPolynomial.comp_aeval_apply] at h
      simpa only [combQA_eul_phi_psi, MvPolynomial.aeval_X_left, AlgHom.id_apply, map_zero]
        using h
    · rw [MvPolynomial.comp_aeval_apply]
      simp only [combQA_eul_aeval_psi]
      exact hPx
  · rintro ⟨P, hP, hPx⟩
    obtain ⟨Q, hQ, hQx⟩ := combQA_eul_rescale_up
      (fun ab : ℕ × ℕ ↦ combQA_ordJet G ab.1 ab.2) P hP hPx
    refine ⟨MvPolynomial.aeval combQA_eul_phi Q, fun h0 ↦ hQ ?_, ?_⟩
    · have h := congrArg (MvPolynomial.aeval (R := Kqu) combQA_eul_psi) h0
      rw [MvPolynomial.comp_aeval_apply] at h
      simpa only [combQA_eul_psi_phi, MvPolynomial.aeval_X_left, AlgHom.id_apply, map_zero]
        using h
    · rw [MvPolynomial.comp_aeval_apply]
      simp only [combQA_eul_aeval_phi]
      exact hQx

/-- **I10** (l.171-182): Theorem `aniso:main` for ordinary `u`-derivatives. None of the four
germs `𝓕`, `𝒫 = 𝓕 + h₀`, `𝒢 = e^𝓕`, `𝒵 = e^𝒫` satisfies a nonzero algebraic partial
differential equation over `ℂ(q, u)` in the jets `∂_u^a ∂_q^b h`: for all `A, B` the jets with
`a ≤ A`, `b ≤ B` are algebraically independent over `ℂ(q, u)`. -/
theorem combQA_aniso_main_ord :
    ¬ combQA_SatisfiesADE₂Ord (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) ∧
      ¬ combQA_SatisfiesADE₂Ord
        (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂) ∧
      ¬ combQA_SatisfiesADE₂Ord
        ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) ∧
      ¬ combQA_SatisfiesADE₂Ord comb_anisoPartition :=
  ⟨fun h ↦ equalTransverse_no_ADE ((combQA_satisfiesADE₂_iff_ord _).mpr h),
    fun h ↦ equalTransverse_add_elementary_no_ADE ((combQA_satisfiesADE₂_iff_ord _).mpr h),
    fun h ↦ exp_equalTransverse_no_ADE ((combQA_satisfiesADE₂_iff_ord _).mpr h),
    fun h ↦ comb_anisoPartition_no_ADE ((combQA_satisfiesADE₂_iff_ord _).mpr h)⟩

end Ising3D
