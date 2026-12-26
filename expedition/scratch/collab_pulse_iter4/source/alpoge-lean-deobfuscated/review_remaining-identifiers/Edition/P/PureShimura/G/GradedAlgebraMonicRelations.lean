/- Reading edition
Studies graded algebras with homogeneous generators and dimension growth, using linear
algebra on homogeneous polynomials to produce monic integral relations with controlled
degree budgets.
-/

import P.PureShimura.N.NonIntegralValuationDescent
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.GradedRelations
open MvPolynomial Module Finset

theorem pow_le_factorial_mul_choose (J e : ℕ) : (J + 1) ^ e ≤ e.factorial * (J + e).choose e :=
  Nat.ascFactorial_eq_factorial_mul_choose J e ▸ Nat.pow_succ_le_ascFactorial (J + 1) e
theorem local_charts_exist_of_realization (x e a : ℕ) : (x + (e + 1)).choose (e + 1) + a * (x + e).choose e ≤ (x + a + (e + 1)).choose (e + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have := Nat.choose_le_choose e (show x + e ≤ x + a + (e + 1) by omega)
    rw [show x + (a + 1) + (e + 1) = x + a + (e + 1) + 1 by omega, Nat.choose_succ_succ', Nat.succ_mul]
    omega
theorem degree_le_of_bounded_shear (e K : ℕ) : ∃ μ : (Fin ((K + e).choose e) → ℂ) →ₗ[ℂ] MvPolynomial (Fin (e + 1)) ℂ, Function.Injective μ ∧
    ∀ x, (μ x).IsHomogeneous K := by
  classical
  let s := (univ : Finset (Fin (e + 1))).finsuppAntidiag K
  let q : Fin ((K + e).choose e) ≃ s := (s.equivFinOfCardEq (by
    rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin, show e + 1 + K - 1 = K + e by omega,
      Nat.choose_symm_add])).symm
  refine ⟨Fintype.linearCombination ℂ fun i => basisMonomials _ ℂ (q i).1, LinearIndependent.fintypeLinearCombination_injective
    ((basisMonomials _ ℂ).linearIndependent.comp _ (Subtype.val_injective.comp q.injective)), fun x => ?_⟩
  exact (homogeneousSubmodule _ ℂ K).sum_mem fun i _ => Submodule.smul_mem _ _ (isHomogeneous_monomial _
    ((Finsupp.degree_eq_sum _).trans (mem_finsuppAntidiag.1 (q i).2).1))

structure GradedGenerationData {O : Type} [CommRing O] [Algebra ℂ O] {e : ℕ} (E : ℕ → Submodule ℂ O) (s : Fin (e + 1) → O) (w Δ : ℕ) : Prop where
  one : 1 ∈ E 0
  mul : ∀ {a b x y}, x ∈ E a → y ∈ E b → x * y ∈ E (a + b)
  mem : 0 < w ∧ ∀ i, s i ∈ E w
  ind : ∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → aeval s P = 0 → P = 0
  dim : ∀ k, Module.Finite ℂ (E k) ∧ finrank ℂ (E k) ≤ Δ * (k + 1) ^ e
  int : ∀ k, ∀ f ∈ E (w * k), ∃ P : Polynomial (MvPolynomial (Fin (e + 1)) ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ P.eval₂ (aeval s).toRingHom f = 0
variable {O : Type} [CommRing O] [Algebra ℂ O] {e w Δ : ℕ} {E : ℕ → Submodule ℂ O}
theorem scale2 {T : ℕ → Submodule ℂ O} (o : 1 ∈ T 0) (m : ∀ {a b x y}, x ∈ T a → y ∈ T b → x * y ∈ T (a + b)) {a : ℕ} {x : O}
    (h : x ∈ T a) (n : ℕ) : x ^ n ∈ T (a * n) := by
  induction n with
  | zero => simpa using o
  | succ n ih => rw [pow_succ]; exact m ih h
theorem homogeneous_mem_graded {σ : Type} {K : ℕ} {P : MvPolynomial σ ℂ} (h : P.IsHomogeneous K) (S : ℕ → Submodule ℂ (MvPolynomial σ ℂ))
    (o : 1 ∈ S 0) (m : ∀ j p i, p ∈ S j → p * X i ∈ S (j + 1)) : P ∈ S K := by
  have : ∀ μ : σ →₀ ℕ, monomial μ (1 : ℂ) ∈ S μ.degree := fun μ => by
    induction μ using Finsupp.induction₂ with
    | zero => exact o
    | add_single i n μ _ _ ih =>
      rw [map_add, Finsupp.degree_single, monomial_add_single]
      exact n.rec (by simpa using ih) fun n k => by rw [pow_succ, ← mul_assoc]; exact m _ _ i k
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [← mul_one (P.coeff μ), ← smul_eq_mul, ← smul_monomial, ← (by_contra fun c => mem_support_iff.1 hμ (h.coeff_eq_zero c) : μ.degree = K)]
  exact Submodule.smul_mem _ _ (this μ)
section
variable {s : Fin (e + 1) → O} (G : GradedGenerationData E s w Δ)
theorem degree_scaleCols_le {K : ℕ} {P : MvPolynomial (Fin (e + 1)) ℂ} (h : P.IsHomogeneous K) :
    aeval (fun i => Polynomial.monomial 1 (s i)) P = Polynomial.monomial K (aeval s P) :=
  homogeneous_mem_graded h (fun j => LinearMap.eqLocus (aeval fun i => Polynomial.monomial 1 (s i)).toLinearMap
    ((Polynomial.monomial j).restrictScalars ℂ ∘ₗ (aeval s).toLinearMap)) (by simp) fun j p i k => by
      simp only [LinearMap.mem_eqLocus, AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply] at k ⊢
      rw [map_mul, k, map_mul, aeval_X, aeval_X, Polynomial.monomial_mul_monomial]
include G
theorem GradedGenerationData.ev {K : ℕ} {P : MvPolynomial (Fin (e + 1)) ℂ} (h : P.IsHomogeneous K) : aeval s P ∈ E (w * K) :=
  homogeneous_mem_graded h (fun j => (E (w * j)).comap (aeval s).toLinearMap) (by simpa using G.one) fun j p i k => by
    simpa [mul_add] using G.mul k (G.mem.2 i)
theorem GradedGenerationData.rel (c : ℕ) (g : Fin (e.factorial * Δ * (2 * w) ^ e + 1) → O) (h : ∀ i, g i ∈ E (w * c)) :
    ∃ b : _ → MvPolynomial (Fin (e + 1)) ℂ, b ≠ 0 ∧ (∀ i, (b i).IsHomogeneous c) ∧ ∑ i, aeval s (b i) * g i = 0 := by
  obtain ⟨μ, m1, rho_inv_mul_rho⟩ := degree_le_of_bounded_shear e c
  haveI := (G.dim (w * c + w * c)).1
  let L := (∑ i, LinearMap.mulRight ℂ (g i) ∘ₗ (aeval s).toLinearMap ∘ₗ μ ∘ₗ LinearMap.proj (φ := fun _ => _ → ℂ) i).codRestrict
    (E (w * c + w * c)) fun x => by
      rw [LinearMap.sum_apply]; exact Submodule.sum_mem _ fun i _ => G.mul (G.ev (rho_inv_mul_rho _)) (h i)
  obtain ⟨x, x1, x0⟩ := (Submodule.ne_bot_iff _).1 (L.ker_ne_bot_of_finrank_lt (by
    rw [finrank_pi_fintype, sum_const, card_univ, finrank_fin_fun, Fintype.card_fin, smul_eq_mul]
    have a := Nat.mul_le_mul_left (Δ * (2 * w) ^ e) (pow_le_factorial_mul_choose c e)
    have b := Nat.mul_le_mul_left Δ (Nat.pow_le_pow_left (show w * c + w * c + 1 ≤ 2 * w * (c + 1) by nlinarith [G.mem.1]) e)
    rw [mul_pow (2 * w)] at b
    nlinarith [(G.dim (w * c + w * c)).2, Nat.choose_pos (Nat.le_add_left e c)]))
  exact ⟨fun i => μ (x i), fun z => x0 (funext fun i => m1 ((congrFun z i).trans (map_zero μ).symm)), fun i => rho_inv_mul_rho _,
    (LinearMap.sum_apply _ _ x).symm.trans (congrArg Subtype.val x1)⟩
theorem GradedGenerationData.pow [IsDomain O] {k K₁ K a : ℕ} {φ : O} {P₁ : MvPolynomial (Fin (e + 1)) ℂ} (h : φ ∈ E (k + w * K₁)) (p : P₁.IsHomogeneous K₁)
    (p0 : P₁ ≠ 0) {I : Submodule ℂ _} (one_le_I_two : I ≤ homogeneousSubmodule _ ℂ K) (alpha_add_three_le_two_pow_I_two : (K - a + e).choose e < finrank ℂ I) {δ : ℕ}
    (d : δ = e.factorial * Δ * (2 * w) ^ e) (one_le_second_constant : ∀ P ∈ I, ∃ ψ ∈ E (k * (w * (δ * a)) + w * K),
      aeval s P * φ ^ (w * (δ * a)) = ψ * aeval s P₁ ^ (w * (δ * a))) :
    ∃ Q : Polynomial (MvPolynomial (Fin (e + 1)) ℂ), Q.Monic ∧ (Q.scaleRoots (P₁ ^ w)).eval₂ (aeval s).toRingHom (φ ^ w) = 0 := by
  by_cases hAtZero3 : φ = 0
  · exact ⟨Polynomial.X, Polynomial.monic_X, by
      rw [hAtZero3, zero_pow G.mem.1.ne', Polynomial.eval₂_at_zero, Polynomial.coeff_scaleRoots, Polynomial.coeff_X_zero, zero_mul, map_zero]⟩
  let L := FractionRing (Polynomial O)
  let ι := algebraMap (Polynomial O) L
  have hIotaInj : Function.Injective ι := IsFractionRing.injective _ _
  let j₀ : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] Polynomial O := aeval fun i => Polynomial.monomial 1 (s i)
  let m : ℕ → O → L := fun n x => ι (Polynomial.monomial n x)
  have mm : ∀ a b x y, m a x * m b y = m (a + b) (x * y) := fun a b x y => by
    simp only [m, ← map_mul, Polynomial.monomial_mul_monomial]
  have mp : ∀ a x n, m a x ^ n = m (a * n) (x ^ n) := fun a x n => by simp only [m, ← map_pow, Polynomial.monomial_pow]
  have m0 : ∀ a x, x ≠ 0 → m a x ≠ 0 := fun a x z => (map_ne_zero_iff _ hIotaInj).2 (by simpa using z)
  have ms : ∀ a {κ : Type} (t : Finset κ) (x : κ → O), ∑ i ∈ t, m a (x i) = m a (∑ i ∈ t, x i) := fun a _ t x => by
    simp only [m, map_sum]
  have hMZero : ∀ a, m a 0 = 0 := fun a => by simp [m]
  let j := ι.comp j₀.toRingHom
  have hHomogEval : ∀ {n} {P : MvPolynomial _ ℂ}, P.IsHomogeneous n → j P = m n (aeval s P) := fun h => congrArg ι (degree_scaleCols_le h)
  have hJInj : Function.Injective j := hIotaInj.comp ((injective_iff_map_eq_zero j₀).2 fun P z => by
    rw [← P.sum_homogeneousComponent] at z ⊢
    refine sum_eq_zero fun n hn => G.ind n _ (homogeneousComponent_isHomogeneous n P) ?_
    have := congrArg (·.coeff n) z
    simpa only [j₀, map_sum, degree_scaleCols_le (homogeneousComponent_isHomogeneous _ P), Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
      sum_ite_eq', if_pos hn, Polynomial.coeff_zero] using this)
  have q0 := m0 (K₁ * w) _ (pow_ne_zero w fun z => p0 (G.ind _ _ p z))
  have hMNeZero := m0 (k + w * K₁) _ (pow_ne_zero w hAtZero3)
  obtain ⟨Q, hQDefinable, hQSpec⟩ := PowerInjectivity.denominator_bound e L j (m (k + w * K₁) (φ ^ w) / m (K₁ * w) (aeval s P₁ ^ w)) δ a K I hJInj (by
    subst d
    obtain ⟨b, hbRel, b1, b2⟩ := G.rel ((k + w * K₁) * (e.factorial * Δ * (2 * w) ^ e)) (fun i => s 0 ^ (k * i) *
        ((aeval s P₁ ^ w) ^ (i : ℕ) * (φ ^ w) ^ (i.rev : ℕ))) fun i => by
      convert G.mul (scale2 G.one G.mul (G.mem.2 0) _) (G.mul (scale2 G.one G.mul (scale2 G.one G.mul (G.ev p) w) _)
        (scale2 G.one G.mul (scale2 G.one G.mul h w) _)) using 2
      exact (congrArg (fun n => w * ((k + w * K₁) * n)) i.add_rev_cast.symm).trans (by ring)
    refine ⟨fun i => b i * X 0 ^ (k * i), fun z => hbRel (funext fun i => (mul_eq_zero.1 (congrFun z i)).resolve_right
      (pow_ne_zero _ (X_ne_zero 0))), mul_right_cancel₀ (pow_ne_zero (e.factorial * Δ * (2 * w) ^ e) hMNeZero) ?_⟩
    rw [zero_mul, sum_mul, ← hMZero (2 * ((k + w * K₁) * (e.factorial * Δ * (2 * w) ^ e))), ← b2, ← ms]
    refine sum_congr rfl fun i _ => ?_
    rw [hHomogEval ((b1 i).mul ((isHomogeneous_X ℂ 0).pow _)), inv_div, div_pow,
      (congrArg (m (k + w * K₁) (φ ^ w) ^ ·) i.add_rev_cast.symm).trans (pow_add _ _ _),
      mul_assoc, ← mul_assoc (_ / _), div_mul_cancel₀ _ (pow_ne_zero _ hMNeZero), mp, mp, mm, mm, map_mul, map_pow, aeval_X,
      mul_assoc (aeval s (b i))]
    congr 1
    have := i.add_rev_cast
    generalize (i.rev : ℕ) = r at this
    generalize (i : ℕ) = n at this
    rw [← this]; ring) one_le_I_two alpha_add_three_le_two_pow_I_two fun P hP => by
      obtain ⟨ψ, h1, h2⟩ := one_le_second_constant P hP
      obtain ⟨R, r1, r2, hRSpec⟩ := G.int (k * (δ * a) + K) ψ (by convert h1 using 2; ring)
      rw [show j P * _ = m (k * (δ * a) + K) ψ by
        rw [hHomogEval (one_le_I_two hP), div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ q0), mp, mp, mm, mm, ← pow_mul, ← pow_mul, h2]
        congr 1; ring]
      refine ⟨R, r1, ?_⟩
      rw [Polynomial.eval₂_eq_sum_range] at hRSpec ⊢
      rw [← hMZero (R.natDegree * (k * (δ * a) + K)), ← hRSpec, ← ms]
      refine sum_congr rfl fun n hn => ?_
      rw [hHomogEval (r2 n), mp, mm, mul_comm _ n, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 hn))]
      rfl
  refine ⟨Q, hQDefinable, ?_⟩
  have := Polynomial.scaleRoots_eval₂_eq_zero j (s := P₁ ^ w) hQSpec
  rw [hHomogEval (p.pow w), map_pow, mul_div_cancel₀ _ q0, ← Polynomial.hom_eval₂, map_eq_zero_iff _ hIotaInj] at this
  have := congrArg (Polynomial.evalRingHom 1) this
  rw [Polynomial.hom_eval₂, map_zero, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one] at this
  convert this using 2
  exact ringHom_ext (fun c => by simp [j₀]) fun i => by simp [j₀]
end

structure GradedComparisonData {𝓕 : Type} [CommRing 𝓕] [Algebra ℂ 𝓕] (E : ℕ → Submodule ℂ O) (T : ℕ → Submodule ℂ 𝓕) (ρ : O →ₐ[ℂ] 𝓕) (u : O)
    (k₀ Q : ℕ) : Prop where
  mul : ∀ {a b x y}, x ∈ T a → y ∈ T b → x * y ∈ T (a + b)
  res : ∀ {a x}, x ∈ E a → ρ x ∈ T a
  mem : u ∈ E k₀ ∧ u ≠ 0
  growthBound_scale : ∀ k ≤ Q, ∀ g ∈ E k, ρ g = 0 → g = 0
  hDimBound3 : ∀ k, k + k₀ ≤ Q → ∀ g : Fin (finrank ℂ (E (k₀ + (k₀ + k))) + 1) → 𝓕, (∀ j, g j ∈ T k) →
    ¬ LinearIndependent ℂ fun j => ρ u * g j
def hDegBound7 (w h a κ : ℕ) : ℕ := κ + w * (4 * h * (κ + 1 + a)) + w * h
variable [IsDomain O] {𝓕 : Type} [CommRing 𝓕] [Algebra ℂ 𝓕] {T : ℕ → Submodule ℂ 𝓕} {ρ : O →ₐ[ℂ] 𝓕} {u : O} {h Q a κ : ℕ}
  {s : Fin (e + 1 + 1) → O} (G : GradedGenerationData E s w Δ) (H : GradedComparisonData E T ρ u (w * h) Q) (h0 : 0 < h)
  (ha : e.factorial * Δ * (5 * w * h) ^ (e + 1) < a)
include G H h0 ha
theorem ideal_bounded {f : 𝓕} (m : f ∈ T κ) (l : hDegBound7 w h a κ ≤ Q) : ∃ K ≤ 4 * h * (κ + 1 + a), ∃ I ≤ homogeneousSubmodule (Fin (e + 1 + 1)) ℂ K,
    (K - a + (e + 1)).choose (e + 1) < finrank ℂ I ∧ ∀ P ∈ I, ∃ φ ∈ E (κ + w * K), ρ u * (ρ (aeval s P) * f - ρ φ) = 0 := by
  obtain ⟨M, hM⟩ : ∃ M, M = κ + 1 + a := ⟨_, rfl⟩
  rw [hDegBound7, ← hM] at l
  let d := fun i => finrank ℂ (E (κ + w * (2 * h * (M + i))))
  obtain ⟨i, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ : ∃ i < M, d (i + 1) < d i + a * (M + e).choose e := by
    by_contra! c
    have k : ∀ i ≤ M, i * (a * (M + e).choose e) ≤ d i := fun i => i.rec (by simp) fun i ih l =>
      (Nat.succ_mul _ _).le.trans ((Nat.add_le_add_right (ih (Nat.le_of_succ_le l)) _).trans (c i l))
    have hMulPos := Nat.mul_pos G.mem.1 h0
    have k1_2 := ((k M le_rfl).trans (G.dim _).2).trans (Nat.mul_le_mul_left Δ (Nat.pow_le_pow_left
      (show κ + w * (2 * h * (M + M)) + 1 ≤ 5 * w * h * M by nlinarith [Nat.mul_le_mul_right M hMulPos]) _))
    have k2 := Nat.mul_le_mul_left (M * a) ((Nat.pow_le_pow_left (Nat.le_succ M) e).trans (pow_le_factorial_mul_choose M e))
    have hLower8 := Nat.mul_lt_mul_of_pos_right ha (pow_pos (show 0 < M by omega) (e + 1))
    rw [mul_pow _ M] at k1_2
    nlinarith [Nat.mul_le_mul_left e.factorial k1_2, pow_succ M e]
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * h * (M + i) := ⟨_, rfl⟩
  have K1 : K ≤ 4 * h * M := by nlinarith
  have K2 : M + a ≤ K := by nlinarith
  have hMulLe := Nat.mul_le_mul_left w K1
  simp only [d] at alpha_add_three_le_two_pow_I_two
  rw [show κ + w * (2 * h * (M + (i + 1))) = w * h + (w * h + (κ + w * K)) by rw [hK]; ring, ← hK] at alpha_add_three_le_two_pow_I_two
  obtain ⟨μ, m1, rho_inv_mul_rho⟩ := degree_le_of_bounded_shear (e + 1) K
  haveI := (G.dim (κ + w * K)).1
  let L₀ := (LinearMap.mulRight ℂ f ∘ₗ (ρ.comp (aeval s)).toLinearMap ∘ₗ μ).coprod (-(ρ.toLinearMap ∘ₗ (E (κ + w * K)).subtype))
  let L := LinearMap.mulLeft ℂ (ρ u) ∘ₗ L₀
  have eL : ∀ x, L x = ρ u * (ρ (aeval s (μ x.1)) * f - ρ x.2) := fun x => congrArg _ (sub_eq_add_neg _ _).symm
  have r : finrank ℂ (LinearMap.range L) ≤ finrank ℂ (E (w * h + (w * h + (κ + w * K)))) := le_of_not_gt fun c => by
    obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_finrank c
    choose x hx using fun j => (g j).2
    refine H.hDimBound3 (κ + w * K) (by omega) _ (fun j => sub_mem (H.mul m (H.res (G.ev (rho_inv_mul_rho (x j).1)))) (H.res (x j).2.2)) ?_
    simp only [mul_comm f, ← eL, hx]
    exact hg.map' _ (Submodule.ker_subtype _)
  let π := μ ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ (LinearMap.ker L).subtype
  have pi : Function.Injective π := (injective_iff_map_eq_zero π).2 fun x z => by
    have z' : μ x.1.1 = 0 := z
    have := (eL _).symm.trans x.2
    rw [z', map_zero, map_zero, zero_mul, zero_sub, mul_neg, neg_eq_zero, ← map_mul] at this
    exact Subtype.ext (Prod.ext (m1 (z'.trans (map_zero μ).symm)) (Subtype.ext ((mul_eq_zero.1
      (H.growthBound_scale _ (by omega) _ (G.mul H.mem.1 x.1.2.2) this)).resolve_left H.mem.2)))
  refine ⟨K, hM ▸ K1, LinearMap.range π, by rintro _ ⟨x, rfl⟩; exact rho_inv_mul_rho _, ?_, by
    rintro _ ⟨x, rfl⟩; exact ⟨_, x.1.2.2, (eL _).symm.trans x.2⟩⟩
  have t := L.finrank_range_add_finrank_ker
  have c := local_charts_exist_of_realization (K - a) e a
  have c' := Nat.mul_le_mul_left a (Nat.choose_le_choose e (show M + e ≤ K - a + e by omega))
  rw [finrank_prod, finrank_fin_fun] at t
  rw [Nat.sub_add_cancel (by omega)] at c
  rw [LinearMap.finrank_range_of_inj pi]
  omega
theorem exists_monic_scaled_relation {f : 𝓕} (m : f ∈ T κ) {N : ℕ} (hN : N = w * ((e + 1).factorial * Δ * (2 * w) ^ (e + 1) * a))
    (l : hDegBound7 w h a (κ * N) + (N + 1) * hDegBound7 w h a κ ≤ Q) : ∃ K P φ, ∃ R : Polynomial (MvPolynomial (Fin (e + 1 + 1)) ℂ),
      w * h + w * K ≤ Q ∧ P.IsHomogeneous K ∧ P ≠ 0 ∧ φ ∈ E (κ + w * K) ∧ ρ u * (ρ (aeval s P) * f - ρ φ) = 0 ∧ R.Monic ∧
        (R.scaleRoots (P ^ w)).eval₂ (aeval s).toRingHom (φ ^ w) = 0 := by
  rw [Nat.succ_mul] at l
  obtain ⟨K₁, k1_2, I₁, a1, a2, a3⟩ := ideal_bounded G H h0 ha m (by omega)
  obtain ⟨P₁, p1, p0⟩ := (Submodule.ne_bot_iff I₁).1 fun z => by rw [z, finrank_bot] at a2; omega
  obtain ⟨φ, f1, f2⟩ := a3 P₁ p1
  obtain ⟨K, k2, I, b1, b2, hKSpec⟩ := ideal_bounded G H h0 ha (scale2 (map_one ρ ▸ H.res G.one) H.mul m N) (by omega)
  have hLower8 := Nat.mul_le_mul_left w k1_2
  have hWMulLe := Nat.mul_le_mul_left w k2
  have hMulRightLe := Nat.mul_le_mul_right N (show κ + w * K₁ ≤ hDegBound7 w h a κ by rw [hDegBound7]; omega)
  rw [mul_comm (hDegBound7 _ _ _ _)] at hMulRightLe
  obtain ⟨R, r⟩ := G.pow f1 (a1 p1) p0 b1 b2 rfl fun P hP => by
    rw [← hN]
    obtain ⟨ψ, g1, g2⟩ := hKSpec P hP
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (ρ (aeval s P₁) * f) (ρ φ) N
    refine ⟨ψ, g1, sub_eq_zero.1 ((mul_eq_zero.1 (H.growthBound_scale _ ?_ _ (G.mul H.mem.1 (sub_mem (G.mul (G.ev (b1 hP)) (scale2 G.one G.mul f1 N))
      ?_)) ?_)).resolve_left H.mem.2)⟩
    · rw [hDegBound7] at l; omega
    · convert G.mul g1 (scale2 G.one G.mul (G.ev (a1 p1)) N) using 2; ring
    · simp only [map_mul, map_sub, map_pow]
      rw [mul_pow] at hc
      linear_combination ρ (aeval s P₁) ^ N * g2 - ρ (aeval s P) * c * f2 - ρ u * ρ (aeval s P) * hc
  exact ⟨K₁, P₁, φ, R, by simp only [hDegBound7] at l hMulRightLe; omega, a1 p1, p0, f1, f2, r⟩
end PureShimura2.ModularFunctionBounds.GradedRelations
