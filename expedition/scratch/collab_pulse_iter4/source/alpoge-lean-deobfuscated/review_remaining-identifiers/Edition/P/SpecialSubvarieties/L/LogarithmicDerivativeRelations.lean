/- Reading edition
Computes weighted derivations of monomials, transfers multiplicative relations among
coordinates into linear relations among logarithmic derivatives, and records base-change
and grid-shift identities for theta derivatives.
-/

import P.SpecialSubvarieties.D.DerivationDescentStatements

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.matrixTracedHeight.TangentMultiplicativeRelations
open Matrix Complex Siegel2 MixedShimura2 Filter Topology
open MvPolynomial (aeval X rename)
open GrowthBounds (ScaleAtLeast65536 slotDegree Le)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
open MixedShimura2.Special2 (ComplexSubfield weights5 thetaCharAtLevel thetaRatioDirectionalDeriv)
open MixedShimura2.Special2.ResidueBox
open ZilberPink3.H (permutationTags)

theorem mono_restrict {γ γ' ν ν' : Type} [Fintype ν] [Fintype ν'] {Y Y' : ℕ} {κ : γ → ℂ} {κ' : γ' → ℂ} {x v : ν' → ℂ}
    (h : LocalModelGrowth Y' κ' x v) (l : Y ≤ Y') (hκ : ∀ i, ∃ j, κ' j = κ i) (e : ν → ν') : LocalModelGrowth Y κ (x ∘ e) (v ∘ e) := by
  obtain ⟨y, a1, a2, a3, hyProp⟩ := h
  choose b hb using hκ
  have k : ∀ w : ν' → ℂ, Sum.elim κ' w ∘ Sum.map b e = Sum.elim κ (w ∘ e) := fun w => by
    rw [Sum.elim_comp_map, show κ' ∘ b = κ from funext hb]
  refine ⟨fun s => y s ∘ e, analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 a1 (e i), congrArg (· ∘ e) a2,
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 a3 (e i), fun f s h0 => ?_⟩
  simpa only [MvPolynomial.aeval_rename, k] using
    hyProp _ (rename6 (s.mono l) (Sum.map b e)) (by rwa [MvPolynomial.aeval_rename, k])

variable {ι κ : Type} [Fintype ι] {Y : ℕ}
theorem map_complex_mem_tangent {k : ComplexSubfield} {z v : ι → k} (h : v ∈ tangentSpace3 Y z) : permutationTags v ∈ tangentSpace3 Y (permutationTags z) := fun f s h0 =>
  (ring_hom_aeval_derivative (algebraMap k ℂ) f).2.symm.trans ((congrArg _ (h f s ((algebraMap k ℂ).injective
    ((ring_hom_aeval_derivative (v := v) (algebraMap k ℂ) f).1.trans (h0.trans (map_zero _).symm))))).trans (map_zero _))

variable {z v : ι → ℂ}
theorem coordWeight_X_pow {j : ι} (h : z j ≠ 0) (a : ℕ) : coordWeight z v (X j ^ a) = z j ^ a * (a * ((z j)⁻¹ * v j)) := by
  induction a with
  | zero => simpa using coordWeight_C (z := z) (v := v) 1
  | succ a ih =>
    rw [pow_succ, directional_deriv_mul2, ih, coeff_deriv_X, map_pow, MvPolynomial.aeval_X]
    push_cast; field_simp; ring
theorem coordWeight_monomial_prod (s : Finset κ) {m : κ → ι} (h : ∀ i, z (m i) ≠ 0) (a : κ → ℕ) :
    coordWeight z v (∏ i ∈ s, X (m i) ^ a i) = (∏ i ∈ s, z (m i) ^ a i) * ∑ i ∈ s, a i * ((z (m i))⁻¹ * v (m i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using coordWeight_C (z := z) (v := v) 1
  | cons i s hi ih =>
    simp only [Finset.prod_cons, Finset.sum_cons, directional_deriv_mul2, ih, coordWeight_X_pow (h i), map_pow, map_prod, MvPolynomial.aeval_X]
    ring
omit [Fintype ι] in
theorem prod_X_pow_has_permutation_expansion (s : Finset κ) (m : κ → ι) (a : κ → ℕ) : HasPermutationExpansion (∏ i ∈ s, X (m i) ^ a i) (∑ i ∈ s, a i) 1 := by
  induction s using Finset.cons_induction with
  | empty => exact HasPermutationExpansion.one2
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (((HasPermutationExpansion.X _).pow _).mul ih).mono (by simp) (by simp)

theorem sum_log_deriv_eq_zero_of_prod_zpow_eq_one [Fintype κ] (h : v ∈ tangentSpace3 Y z) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (hn : ∀ i, (n i).natAbs ≤ N)
    (l : Fintype.card κ * N + 1 ≤ Y) (h0 : ∀ i, z (m i) ≠ 0) (e : ∏ i, z (m i) ^ n i = 1) :
    ∑ i, n i * ((z (m i))⁻¹ * v (m i)) = 0 := by
  have p : ∀ a : κ → ℕ, (∀ i, a i ≤ N) → HasPermutationExpansion (∏ i, X (m i) ^ a i) Y 1 := fun a ha => (prod_X_pow_has_permutation_expansion _ m a).mono
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ha i).trans (Nat.le_of_succ_le l)) le_rfl
  have q : ∏ i, z (m i) ^ (n i).toNat = ∏ i, z (m i) ^ (-n i).toNat := by
    rw [← one_mul (∏ i, z (m i) ^ (-n i).toNat), ← e, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (h0 i)]; congr 1; omega
  have := h _ (((p (fun i => (n i).toNat) fun i => by have := hn i; omega).sub2
    (p (fun i => (-n i).toNat) fun i => by have := hn i; omega)).mono le_rfl
      (one_add_one_eq_two.le.trans (le_self_pow₀ one_le_two (by omega))))
    (by simp only [map_sub, map_prod, map_pow, MvPolynomial.aeval_X, q, sub_self])
  rw [directional_deriv_sub3, coordWeight_monomial_prod _ h0, coordWeight_monomial_prod _ h0, q, ← mul_sub, ← Finset.sum_sub_distrib] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i)))
  rw [← sub_mul]
  congr 1
  exact_mod_cast (Int.toNat_sub_toNat_neg (n i)).symm
theorem logDeriv_relation_of_pow_eq_prod [Fintype κ] (h : v ∈ tangentSpace3 Y z) (j : ι) (a : ℤ) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (ha : a.natAbs ≤ N)
    (hn : ∀ i, (n i).natAbs ≤ N) (l : (Fintype.card κ + 1) * N + 1 ≤ Y) (hj : z j ≠ 0) (h0 : ∀ i, z (m i) ≠ 0)
    (e : z j ^ a = ∏ i, z (m i) ^ n i) : a * ((z j)⁻¹ * v j) = ∑ i, n i * ((z (m i))⁻¹ * v (m i)) := by
  have := sum_log_deriv_eq_zero_of_prod_zpow_eq_one h (fun o : Option κ => o.elim j m) (fun o => o.elim (-a) n) (N := N)
    (Option.forall.2 ⟨(Int.natAbs_neg a).le.trans ha, hn⟩) (by rwa [Fintype.card_option]) (Option.forall.2 ⟨hj, h0⟩) (by
      simp only [Fintype.prod_option, Option.elim, ← e, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero a hj)])
  simp only [Fintype.sum_option, Option.elim, Int.cast_neg] at this
  linear_combination -this

theorem zpow_sum_eq_prod2 {x : ℂ} (h : x ≠ 0) (s : Finset κ) (e : κ → ℤ) : x ^ ∑ i ∈ s, e i = ∏ i ∈ s, x ^ e i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ h, ih]

variable {g r M : ℕ}
theorem thetaDeriv_change_base {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {c₀ c₁ : LayeredIndex g M} {z : Fin g → ℂ} (w : Fin g → ℂ) (h0 : thetaCharAtLevel M τ c₀ z ≠ 0)
    (h1 : thetaCharAtLevel M τ c₁ z ≠ 0) (e : LayeredIndex g M) :
    thetaRatioDirectionalDeriv M τ c₀ z w e = thetaCharAtLevel M τ e z / thetaCharAtLevel M τ c₁ z * thetaRatioDirectionalDeriv M τ c₀ z w c₁ + thetaCharAtLevel M τ c₁ z / thetaCharAtLevel M τ c₀ z * thetaRatioDirectionalDeriv M τ c₁ z w e := by
  have k : ∀ c e : LayeredIndex g M, thetaCharAtLevel M τ c z ≠ 0 → thetaRatioDirectionalDeriv M τ c z w e = (deriv (fun s : ℂ => thetaCharAtLevel M τ e (z + s • w)) 0 * thetaCharAtLevel M τ c z -
      thetaCharAtLevel M τ e z * deriv (fun s : ℂ => thetaCharAtLevel M τ c (z + s • w)) 0) / thetaCharAtLevel M τ c z ^ 2 := fun c e hc => by
    have := ((differentiable_theta_line h e z w 0).hasDerivAt.fun_div (differentiable_theta_line h c z w 0).hasDerivAt (by rwa [zero_smul, add_zero])).deriv
    rwa [zero_smul, add_zero] at this
  rw [k _ _ h0, k _ _ h0, k _ _ h1]
  field_simp
  ring
theorem add_grid_symm_properties {Δ : CoordinateFamily (g + r)} {S : CoordinateFamily r} (h : Δ.IsSymm) (h0 : tau2 Δ = 0) (hS : S.IsSymm) :
    (Δ + idempotent_combination_mul g S).IsSymm ∧ tau2 (Δ + idempotent_combination_mul g S) = 0 ∧ ∀ o, localLift (Δ + idempotent_combination_mul g S) o = localLift Δ o ∧
      lowerBlockMinor (Δ + idempotent_combination_mul g S) o = lowerBlockMinor Δ o + halfQuadraticForm S o := by
  have a2 : traceOrthogonalCenter (Δ + idempotent_combination_mul g S) = traceOrthogonalCenter Δ := by ext i j; simp [traceOrthogonalCenter, idempotent_combination_mul]
  have a3 : (Δ + idempotent_combination_mul g S).submatrix (Fin.natAdd g) (Fin.natAdd g) = Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + S := by
    ext i j; simp [idempotent_combination_mul]
  refine ⟨h.add ((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _), ?_, fun o => ⟨by rw [localLift, a2, localLift], ?_⟩⟩
  · rw [← h0]; ext i j; simp [tau2, idempotent_combination_mul]
  · simp only [lowerBlockMinor, a3, halfQuadraticForm, add_mulVec, dotProduct_add, add_div]

theorem tangent_vector_lifting (local_tangent_of_computability : localAnalyticTangent) : torus_fixed_point_tangent_eigenvalues := by
  classical
  intro g r M k _ 𝒳 α γ _ _ _ D N κ ok hκ X' Y hN st v hvMem
  have hx : ∀ c j, permutationTags D.x (c, j) = hNormSmul c.1 D.e D.T j := ok.x
  obtain ⟨Δ, d1, d2, d3⟩ := ok.tan (permutationTags v ∘ fun p => (D.c₀, .inl p)) (by
    have := mono_restrict (κ := fun o : Option (LayeredIndex g M) => o.elim (Special2.seq2 M) (valueRatio M (D.c₀.1 none) (tau2 D.T)))
      (local_tangent_of_computability _ _ k X' Y κ D.x st v hvMem) (hN.trans ((GrowthBounds.exponent_le_slotDegree 4 X').trans st.le)) (Option.forall.2
        ⟨(hκ ⟨.inr none, rfl⟩).imp fun j e => (congrArg Subtype.val e).trans ok.ζ,
          fun c => (hκ ⟨.inr (some (0, c)), rfl⟩).imp fun j e => (congrArg Subtype.val e).trans (ok.u c)⟩)
      fun p => (D.c₀, .inl p)
    rwa [show (permutationTags D.x ∘ fun p => (D.c₀, .inl p)) = fun p => MixedShimura2.co M D.T p / MixedShimura2.co M D.T (p.1, D.c₀.1 p.1) from
      funext fun p => hx _ _] at this)
  have hTagsMem : permutationTags v ∈ tangentSpace3 (slotDegree 4 X') (permutationTags D.x) := map_complex_mem_tangent (tangent_space_comp (mem_relative_tangent_iff.1 hvMem) Sum.inr)
  have hCoNeZero : ∀ (c : NonvanishingCoordinateChoice M D.T) o, thetaCharAtLevel M (tau2 D.T) (c.1 o) (localLift D.T o) ≠ 0 := fun c o =>
    left_ne_zero_of_mul (co_eq_theta_mul_exp (M := M) ok.mem.1 o _ ▸ c.2 o)
  have x1 : ∀ (c : NonvanishingCoordinateChoice M D.T) o b, permutationTags D.x (c, .inl (o, b)) =
      thetaCharAtLevel M (tau2 D.T) b (localLift D.T o) / thetaCharAtLevel M (tau2 D.T) (c.1 o) (localLift D.T o) := fun c o b => by
    rw [hx, hNormSmul, Sum.elim_inl, co_eq_theta_mul_exp ok.mem.1, co_eq_theta_mul_exp ok.mem.1, mul_div_mul_right _ _ (GaloisActionOnDomainPoints.ex_ne_zero _)]
  have hTagsProd : ∀ (c : NonvanishingCoordinateChoice M D.T) χ, permutationTags D.x (c, .inr χ) = ∏ o, MixedShimura2.co M D.T (o, c.1 o) ^ D.e χ o := fun c χ => hx c _
  have hTagsNeZero : ∀ (c : NonvanishingCoordinateChoice M D.T) χ, permutationTags D.x (c, .inr χ) ≠ 0 := fun c χ =>
    hTagsProd c χ ▸ Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o)
  have hNLarge : 65536 ≤ N := ok.hundred_le_lam
  have hCardLe : Fintype.card (UpperIndex r) ≤ N := (Fintype.card_le_of_injective (β := α ⊕ FlowVariable g r M 𝒳)
    (fun o => .inr (.inl (o, true, none))) fun a b e => by simpa using e).trans ((Nat.le_add_left _ _).trans ok.card)
  have sz : (N + 2) * N + 1 ≤ slotDegree 4 X' := (Le.add (Le.mul (Le.add (Le.pairSub hN) Le.discriminant_estimates_le_bound) (Le.pairSub hN)) Le.discriminant_estimates_le_bound : Le 4 X' _) st.hundred_le_lam
  have sz' : ∀ a ≤ N + 1, (a + 1) * N + 1 ≤ slotDegree 4 X' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_right N (Nat.succ_le_succ h))).trans sz
  obtain ⟨n, s, b, n0, n1, hCons⟩ := ok.cons
  obtain ⟨f, hf⟩ : ∃ f : NonvanishingCoordinateChoice M D.T → 𝒳 → ℂ, ∀ c χ, f c χ = (permutationTags D.x (c, .inr χ))⁻¹ * permutationTags v (c, .inr χ) := ⟨_, fun _ _ => rfl⟩
  have A : ∀ c χ, f c χ = f D.c₀ χ + ∑ o, D.e χ o * (correctedThetaLogDeriv M D.T Δ (c.1 o) o 0 0 - correctedThetaLogDeriv M D.T Δ (D.c₀.1 o) o 0 0) := fun c χ => by
    have := logDeriv_relation_of_pow_eq_prod hTagsMem (c, .inr χ) 1 (fun o : Option (UpperIndex r) => o.elim (D.c₀, .inr χ) fun o => (D.c₀, .inl (o, c.1 o)))
      (fun o => o.elim 1 (D.e χ)) (N := N) (le_trans (by norm_num) hNLarge)
      (Option.forall.2 ⟨le_trans (by norm_num) hNLarge, (ok.e χ).2⟩)
      (sz' _ (Fintype.card_option.le.trans (Nat.succ_le_succ hCardLe))) (hTagsNeZero c χ)
      (Option.forall.2 ⟨hTagsNeZero _ χ, fun o => (x1 _ o _).trans_ne (div_ne_zero (hCoNeZero c o) (hCoNeZero _ o))⟩) (by
        rw [Fintype.prod_option]
        simp only [Option.elim_none, Option.elim_some, zpow_one, hTagsProd]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun o _ => by rw [← mul_zpow, hx, hNormSmul, Sum.elim_inl, mul_div_cancel₀ _ (D.c₀.2 o)])
    rw [Fintype.sum_option] at this
    simp only [Option.elim_none, Option.elim_some, Int.cast_one, one_mul, ← hf] at this
    refine this.trans (congrArg _ (Finset.sum_congr rfl fun o _ => congrArg _ ?_))
    have l := ratio_inv_mul_deriv_eq_sub ok.mem.2 (localLift D.T o) (localLift Δ o) (s := 0) (c₁ := D.c₀.1 o) (e := c.1 o)
      (by rw [zero_smul, add_zero]; exact hCoNeZero _ o) (by rw [zero_smul, add_zero]; exact hCoNeZero c o)
    rw [zero_smul, add_zero] at l
    rw [x1, show permutationTags v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), correctedThetaLogDeriv, correctedThetaLogDeriv, add_sub_add_right_eq_sub]
    exact l
  have B : ∀ χ, n * f D.c₀ χ = ∑ μ ∈ s, D.e χ (some μ) * f D.c₀ (b μ) := fun χ => by
    have := logDeriv_relation_of_pow_eq_prod hTagsMem (D.c₀, .inr χ) n (fun μ : s => (D.c₀, .inr (b μ))) (fun μ => D.e χ (some μ)) n1 (fun _ => (ok.e χ).2 _)
      (sz' _ ((Fintype.card_le_of_injective (β := UpperIndex r) (fun μ : s => some μ.1)
        fun a b e => Subtype.ext (Option.some.inj e)).trans (hCardLe.trans N.le_succ))) (hTagsNeZero _ _) (fun _ => hTagsNeZero _ _) (by
        rw [Finset.prod_coe_sort s fun μ => permutationTags D.x (D.c₀, .inr (b μ)) ^ D.e χ (some μ)]
        simp only [hTagsProd, ← Finset.prod_zpow, ← _root_.zpow_mul]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun o _ => ?_
        rw [mul_comm, hCons, zpow_sum_eq_prod2 (D.c₀.2 o)]
        exact Finset.prod_congr rfl fun μ _ => by rw [mul_comm])
    simp only [← hf] at this
    exact this.trans (Finset.sum_coe_sort s fun μ => (D.e χ (some μ) : ℂ) * f D.c₀ (b μ))
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝒳 → ℂ, ∀ χ, φ χ = f D.c₀ χ - ∑ o, D.e χ o * correctedThetaLogDeriv M D.T Δ (D.c₀.1 o) o 0 0 := ⟨_, fun _ => rfl⟩
  have C : ∀ χ, n * φ χ = ∑ μ ∈ s, D.e χ (some μ) * φ (b μ) := fun χ => by
    simp only [hφ, mul_sub, B, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, hCons, Int.cast_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  obtain ⟨S, s1, s2⟩ := exists_symm_with_halfQuad (fun o : UpperIndex r => o.elim 0 fun μ => if μ ∈ s then φ (b μ) / (n * (2 * Real.pi * I)) else 0) rfl
  have F : ∀ χ, ∑ o, D.e χ o * (2 * Real.pi * I * halfQuadraticForm S o) = φ χ := fun χ => by
    have n' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n0
    have := two_pi_I_ne_zero
    refine mul_left_cancel₀ n' ?_
    rw [C, Fintype.sum_option, s2, Option.elim_none, mul_zero, mul_zero, zero_add, Finset.mul_sum,
      ← Finset.sum_subset s.subset_univ fun μ _ h => by rw [s2, Option.elim_some, if_neg h]; ring]
    refine Finset.sum_congr rfl fun μ h => ?_
    rw [s2, Option.elim_some, if_pos h]
    generalize 2 * (Real.pi : ℂ) * I = p at this ⊢
    field_simp
  obtain ⟨e1, e2, hCompat⟩ := add_grid_symm_properties d1 d2 s1
  refine ⟨_, e1, e2, fun c => ⟨fun ⟨o, p⟩ => ?_, fun χ => ?_⟩⟩
  · have := hTagsMem (X (c, .inl (o, p)) * X (D.c₀, .inl (o, c.1 o)) - X (D.c₀, .inl (o, p)))
      (Condition.mono (Y := 2) ((((HasPermutationExpansion.X _).mul (HasPermutationExpansion.X _)).sub2 ((HasPermutationExpansion.X _).mono one_le_two le_rfl)).mono le_rfl (by norm_num))
        (le_trans (by nlinarith) sz))
      (by simp only [map_sub, map_mul, MvPolynomial.aeval_X, x1, div_mul_div_cancel₀ (hCoNeZero c o), sub_self])
    rw [directional_deriv_sub3, directional_deriv_mul2, coeff_deriv_X, coeff_deriv_X, coeff_deriv_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, x1, x1,
      show permutationTags v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), show permutationTags v (D.c₀, .inl (o, p)) = _ from d3 (o, p)] at this
    rw [(hCompat _).1]
    refine mul_left_cancel₀ (div_ne_zero (hCoNeZero c o) (hCoNeZero D.c₀ o)) ?_
    have q := thetaDeriv_change_base (show tau2 D.T ∈ siegelProof g from ok.mem.2) (localLift Δ o) (hCoNeZero D.c₀ o) (hCoNeZero c o) p
    change _ * permutationTags v (c, .inl (o, p)) = _
    dsimp only at this ⊢
    linear_combination this + q
  · have l : ∀ o, correctedThetaLogDeriv M D.T (Δ + idempotent_combination_mul g S) (c.1 o) o 0 0 = correctedThetaLogDeriv M D.T Δ (c.1 o) o 0 0 + 2 * Real.pi * I * halfQuadraticForm S o := fun o => by
      rw [correctedThetaLogDeriv, correctedThetaLogDeriv, (hCompat o).1, (hCompat o).2]; ring
    refine (hf c χ).symm.trans ?_
    simp only [A c χ, l, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, F, hφ]
    ring

end ZilberPink3.matrixTracedHeight.TangentMultiplicativeRelations
