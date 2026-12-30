import Mathlib
import AbelianVarieties.IsogenyEstimate.Multiplicity.MultiplicityCore
import AbelianVarieties.IsogenyEstimate.Multiplicity.Global
import AbelianVarieties.IsogenyEstimate.Multiplicity.DeterminantNonvanishing
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Derivations
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms
import AbelianVarieties.IsogenyEstimate.Multiplicity.VectorExistence
import AbelianVarieties.IsogenyEstimate.Elimination.DescendingInduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M.GenericPointDerivations

open MvPolynomial IsogenyEstimate IsogenyEstimate.M IsogenyEstimate.E IsogenyEstimate.G IntermediateField IsogenyEstimate.M.MatrixSeries

noncomputable section

section Setting
variable {Kf : Type} [Field Kf] [CharZero Kf] (z : ℕ) (η : Fin 10 → Kf)

theorem kap_gen {j : Fin 10} (hj : j.val + 1 < z) : η j ∈ initialCoordinateField z η :=
  IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩

theorem der_kap (d : Derivation ℚ Kf Kf)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) = 0) : ∀ x ∈ initialCoordinateField z η, d x = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => exact d.map_algebraMap c
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem der_kap_mem (d : Derivation ℚ Kf Kf)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) ∈ initialCoordinateField z η) : ∀ x ∈ initialCoordinateField z η, d x ∈ initialCoordinateField z η := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => rw [d.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem kap_der (d : Derivation ℚ Kf Kf) (hk : ∀ x ∈ initialCoordinateField z η, d x = 0) :
    ∃ dd : Derivation (initialCoordinateField z η) Kf Kf, ⇑dd = ⇑d := by
  let L : Kf →ₗ[initialCoordinateField z η] Kf :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
          Algebra.smul_def]
        have : d (algebraMap (initialCoordinateField z η) Kf c) = 0 := hk _ c.2
        rw [this, mul_zero, add_zero] }
  exact ⟨Derivation.mk' L fun a b => d.leibniz a b, rfl⟩

theorem preserves (w : Fin 10) (d : Derivation ℚ Kf Kf) (hk : ∀ x ∈ initialCoordinateField z η, d x ∈ initialCoordinateField z η)
    (hσ : d (η w) ∈ initialCoordinateField z η) : PreservesPoly (κ := initialCoordinateField z η) (η w) (d.restrictScalars ℤ) := by
  intro p
  refine ⟨∑ j ∈ Finset.range (p.natDegree + 1),
    (Polynomial.C ⟨d (p.coeff j), hk _ (p.coeff j).2⟩ * Polynomial.X ^ j +
      Polynomial.C (p.coeff j * (j : initialCoordinateField z η) * ⟨d (η w), hσ⟩) * Polynomial.X ^ (j - 1)), ?_⟩
  rw [Polynomial.aeval_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Derivation.coe_restrictScalars, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow,
    map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_natCast,
    Algebra.algebraMap_self, RingHom.id_apply, IntermediateField.algebraMap_apply]
  rw [show (algebraMap ℕ Kf) j = (j : Kf) from rfl]
  ring

theorem adjoin_kapF_restrictScalars_eq (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (initialCoordinateField z η) {η w}).restrictScalars ℚ = sField z η := by
  refine (IntermediateField.adjoin_adjoin_left ℚ (η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  rw [sField]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff, sSet]
  constructor
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j.val + 1 < z
    · exact Or.inl ⟨j, h, rfl⟩
    · right; congr 1; ext; omega

omit [CharZero Kf] in
theorem val_ge (nu : AddValuation Kf (WithTop ℤ)) (e : ℕ) (d : Derivation ℤ Kf Kf)
    (h : ∀ f : Kf, nu f ≤ nu (d f) + ((e : ℤ) : WithTop ℤ)) :
    ∀ (k : ℤ) (f : Kf), HasValueAtLeast nu k f → HasValueAtLeast nu (k - e) (d f) := by
  intro k f hf
  unfold HasValueAtLeast at *
  have h1 := le_trans hf (h f)
  cases hdf : nu (d f) with
  | top => exact le_top
  | coe b =>
    rw [hdf, ← WithTop.coe_add] at h1
    have : k ≤ b + e := by exact_mod_cast h1
    exact_mod_cast (show k - e ≤ b by omega)

end Setting

section Gen
variable {Kf : Type} [Field Kf] [CharZero Kf]

theorem lt_ge {k : ℤ} {x : WithTop ℤ} (h : ((k : ℤ) : WithTop ℤ) < x) : ((k + 1 : ℤ) : WithTop ℤ) ≤ x := by
  cases x with
  | top => exact le_top
  | coe b => have : k < b := by exact_mod_cast h
             exact_mod_cast (show k + 1 ≤ b by omega)

theorem generic_point_condition_of_isPrimeVal {z : ℕ} {η : Fin 10 → Kf} {σ : Kf} (nu : AddValuation Kf (WithTop ℤ)) (π : Kf)
    (hPV : IsPrimeVal (κ := initialCoordinateField z η) σ nu π) : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ Kf c) = 0 := by
  intro c hc
  have := hPV.1 (algebraMap ℚ (initialCoordinateField z η) c) (by simpa using hc)
  rwa [← IsScalarTower.algebraMap_apply] at this

theorem eta_nonneg {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → Kf} (hG : GenPt z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation Kf (WithTop ℤ)) (π : Kf)
    (hPV : IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π) (p : MvPolynomial (Fin 10) ℤ) :
    HasValueAtLeast nu 0 (aeval η p) := by
  have hQ := generic_point_condition_of_isPrimeVal nu π hPV
  have hs : ∀ x ∈ sAlg z η, 0 ≤ nu x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      by_cases h : j.val + 1 < z
      · exact IsogenyEstimate.G.DerivationNonnegBound.alg_nonneg nu hPV.1 ⟨η j, kap_gen z η h⟩
      · have : j = w := Fin.ext (by simp [sSet] at hj; omega)
        subst this; exact hPV.2.1
    | algebraMap c => exact IsogenyEstimate.G.DerivationNonnegBound.alg_nonneg nu hQ c
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (nu.map_add x y)
    | mul x y _ _ hx hy => rw [nu.map_mul]; exact add_nonneg hx hy
  have hη : ∀ i, HasValueAtLeast nu 0 (η i) := fun i => by
    simpa [HasValueAtLeast] using IsogenyEstimate.G.DerivationNonnegBound.integral_nonneg nu (sAlg z η) hs (hG.2.2.1 i)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ Kf a = algebraMap ℚ Kf (a : ℚ) by simp]
    exact ge_rat nu hQ _
  | add p q hp hq => rw [map_add]; exact ge_add nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using ge_mul nu hp (hη n)

theorem transfer {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → Kf} (hG : GenPt z δ ξ m η)
    (G : MvPolynomial (Fin 10) ℤ) (h : aeval η G = 0) : aeval ξ G = 0 := by
  have := hG.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G)
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at this
  exact this h

theorem map_D (p : FiveVariablePolynomialRing ℤ) : map (algebraMap ℤ ℚ) (D ℤ p) = D ℚ (map (algebraMap ℤ ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : D ℤ (C a : FiveVariablePolynomialRing ℤ) = 0 := by
      rw [show (C a : FiveVariablePolynomialRing ℤ) = algebraMap ℤ (FiveVariablePolynomialRing ℤ) a from rfl, Derivation.map_algebraMap]
    have h2 : D ℚ (C (algebraMap ℤ ℚ a) : FiveVariablePolynomialRing ℚ) = 0 := by
      rw [show (C (algebraMap ℤ ℚ a) : FiveVariablePolynomialRing ℚ) = algebraMap ℚ (FiveVariablePolynomialRing ℚ) (algebraMap ℤ ℚ a) from rfl,
        Derivation.map_algebraMap]
    rw [h1, map_zero, map_C, h2]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    have hX : map (algebraMap ℤ ℚ) (D ℤ (X n)) = D ℚ (X n) := by
      fin_cases n <;> simp [D_X']
    rw [Derivation.leibniz, map_add, map_mul, map_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hX, hp, map_X]

theorem aeval_iterate_derivation_int_eq_rat (y : Fin 5 → Kf) (j : ℕ) (i : Fin 5) :
    aeval y ((D ℤ)^[j] (X i)) = aeval y ((D ℚ)^[j] (X i)) := by
  have : ∀ p : FiveVariablePolynomialRing ℤ, map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) = (D ℚ)^[j] (map (algebraMap ℤ ℚ) p) := by
    induction j with
    | zero => intro p; rfl
    | succ j ih => intro p; rw [Function.iterate_succ_apply', map_D, ih, Function.iterate_succ_apply']
  rw [← aeval_map_algebraMap ℚ, this, map_X]

theorem gPoly_eval (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → Kf) (μ : ℕ) (i : Fin 5) :
    aeval η (bind₁ lam (gPoly μ i)) / (μ.factorial : Kf) =
      genericQ lam η i - ev (yAt lam η) (tAt lam η) μ (ExpDerivationSeries (X i)) := by
  have hf : (μ.factorial : Kf) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hf]
  simp only [gPoly, ev, ExpDerivationSeries, map_sub, map_mul, map_sum, map_pow, map_natCast, qVar, yVar,
    bind₁_X_right, PowerSeries.coeff_mk, map_smul, aeval_bind₁, aeval_X, genericQ, yAt, tAt]
  rw [sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j.factorial ∣ μ.factorial :=
      Nat.factorial_dvd_factorial (by simpa [Nat.lt_succ_iff] using hj)
    have hjf : (j.factorial : Kf) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_div hj' hjf, aeval_iterate_derivation_int_eq_rat, Algebra.smul_def, map_inv₀, map_natCast]
    field_simp
    rw [mul_comm]; rfl

theorem der_aeval10 (d : Derivation ℚ Kf Kf) (η : Fin 10 → Kf) (p : MvPolynomial (Fin 10) ℤ) :
    d (aeval η p) = ∑ j, aeval η (pderiv j p) * d (η j) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ Kf a = algebraMap ℚ Kf (a : ℚ) by simp, d.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, pderiv_X, map_add, map_mul, smul_eq_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · exact Finset.sum_congr rfl fun j _ => by ring

end Gen

section Main
open IsogenyEstimate.M.DeterminantDegreeBound

theorem multiplicity_estimate_of_derivationCoordMemFrac (hE6b : IsogenyEstimate.E.E6b) (hE6c : IsogenyEstimate.E.E6c) (hE6d : IsogenyEstimate.E.E6d) (hDerivationCoordMemFrac : IsogenyEstimate.M.DerivationCoordMemFrac) :
    IsogenyEstimate.M.M5 := by
  intro F _ _ y q hGy hGq htq z δ ξ lam mu m hδ hz hSt Kf _ _ η d hGP hr0 hdual w hw hdw i hi n n'
    hn hn' hn0 nu π hPV hνt
  by_contra H
  push_neg at H
  set Y := yAt lam η with hYd
  set Q := genericQ lam η with hQd
  have hQ := generic_point_condition_of_isPrimeVal nu π hPV
  have hO := eta_nonneg hGP w hw nu π hPV
  have hy : ∀ j, HasValueAtLeast nu 0 (Y j) := fun j => hO _
  have hq : ∀ j, HasValueAtLeast nu 0 (Q j) := fun j => hO _
  have hr : ∀ Z : Fin 5 → Kf, aeval Z (r0 ℤ) = 0 → 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 := by
    intro Z h; simp [r0, VariableL, VariableA] at h; linear_combination h
  have hry := hr Y hr0.1
  have hrq := hr Q hr0.2
  have hne : ∀ Z : Fin 5 → Kf, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 0 ≠ 0 ∧ Z 0 ≠ 1 := by
    intro Z hZ
    exact ⟨fun h => by rw [h] at hZ; simp at hZ, fun h => by rw [h] at hZ; simp at hZ⟩
  have ht : HasValueAtLeast nu 1 (Q 0 - Y 0) := by
    have h0 : ((0 : ℤ) : WithTop ℤ) < nu (Q 0 - Y 0) := hνt
    have := lt_ge h0
    simpa [HasValueAtLeast] using this
  have hg : ∀ j ∈ ({2, 3, 4} : Finset (Fin 5)),
      HasValueAtLeast nu ((muE δ : ℕ) + 1) (ev Y (Q 0 - Y 0) (muE δ) (ExpDerivationSeries (X j)) - Q j) := by
    intro j hj
    have h1 := H j hj
    rw [gPoly_eval] at h1
    have h3 := ge_neg nu (lt_ge (k := ((muE δ : ℕ) : ℤ)) (by exact_mod_cast h1))
    rw [neg_sub] at h3
    exact h3
  have hwz : w.val < z := by omega
  have hkw : ∀ x ∈ initialCoordinateField z η, d w x = 0 := der_kap z η (d w) fun j hj => by
    rw [hdual w hwz j (by omega), if_neg (fun h => by subst h; omega)]
  obtain ⟨dd, hdd⟩ := kap_der z η (d w) hkw
  have hσ1 : d w (η w) = 1 := by rw [hdual w hwz w hwz, if_pos rfl]
  have htr : Transcendental (initialCoordinateField z η) (η w) :=
    IsogenyEstimate.M.DerivationValuationBound.transc_of_der dd (by rw [hdd, hσ1]; exact one_ne_zero)
  have hks := adjoin_kapF_restrictScalars_eq z η w hw
  have hfin : FiniteDimensional (IntermediateField.adjoin (initialCoordinateField z η) {η w}) Kf := by
    have h := hGP.2.2.2.2.1; rw [← hks] at h; exact h
  have hrank : Module.finrank (IntermediateField.adjoin (initialCoordinateField z η) {η w}) Kf ≤ rho δ := by
    have h := hGP.2.2.2.2.2.1; rw [← hks] at h; exact h
  set e := Module.finrank (IntermediateField.adjoin (initialCoordinateField z η) {η w}) Kf
  have hbd : ∀ j : Fin 10, j.val < z → ∀ (k : ℤ) (f : Kf), HasValueAtLeast nu k f → HasValueAtLeast nu (k - e) (d j f) := by
    intro j hj
    have hgen : ∀ l : Fin 10, l.val + 1 < z → d j (η l) ∈ initialCoordinateField z η := fun l hl => by
      rw [hdual j hj l (by omega)]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    have hσ : d j (η w) ∈ initialCoordinateField z η := by
      rw [hdual j hj w hwz]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    exact val_ge nu e ((d j).restrictScalars ℤ)
      (IsogenyEstimate.G.G2i_holds (initialCoordinateField z η) Kf (η w) htr hfin nu π hPV _
        (preserves z η w (d j) (der_kap_mem z η (d j) hgen) hσ))
  have hD2 : ∀ (Z : Fin 5 → F) (sel : Fin 5 → Fin 10), (∀ j, aeval ξ (lam (sel j)) = Z j) →
      aeval Z (D2 ℤ) ≠ 0 → aeval η (bind₁ (fun j => lam (sel j)) (D2 ℤ)) ≠ 0 := by
    intro Z sel hZ hne0 h0
    apply hne0
    have := transfer hGP _ h0
    rw [aeval_bind₁] at this
    have hf : (fun j => aeval ξ (lam (sel j))) = Z := funext hZ
    rwa [hf] at this
  have hZy : ∀ j, aeval ξ (lam (Fin.castAdd 5 j)) = y j := fun j => by rw [hSt.2.2.1]; exact Fin.append_left y q j
  have hZq : ∀ j, aeval ξ (lam (Fin.natAdd 5 j)) = q j := fun j => by
    rw [hSt.2.2.1]; exact Fin.append_right y q j
  have hD2y' := hD2 y (Fin.castAdd 5) hZy hGy.2
  have hD2q' := hD2 q (Fin.natAdd 5) hZq hGq.2
  have hD2y : aeval Y (D2 ℤ) ≠ 0 := by rw [aeval_bind₁] at hD2y'; exact hD2y'
  have hD2q : aeval Q (D2 ℤ) ≠ 0 := by rw [aeval_bind₁] at hD2q'; exact hD2q'
  have htne : Q 0 - Y 0 ≠ 0 := by
    intro h0; apply htq
    have := transfer hGP (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) (by rw [map_sub]; exact h0)
    rw [map_sub, hZy, hZq] at this; exact this
  have hΔ : aeval η (Delta z m) ≠ 0 := by
    intro h0
    have := transfer hGP _ h0
    simp only [Delta, map_prod] at this
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 this
    exact (hSt.2.2.2.2 j (by simpa [upSet] using hj)).2 hj0
  have huu : uu z lam m η ≠ 0 := mul_ne_zero (mul_ne_zero hΔ hD2y) hD2q
  obtain ⟨nl, hnl, -⟩ := IsogenyEstimate.M.derivationCoordExistsUnique_holds Kf (d w) Y hD2y
  have hC := hE6c F Kf z δ ξ lam mu m η (by omega) hSt.2.1 hSt.2.2.2.1 hGP huu
  have add_pow_frobenius : ∀ k φ ψ, φ ∈ Fr z δ lam m η k → ψ ∈ Fr z δ lam m η k → φ + ψ ∈ Fr z δ lam m η k :=
    fun k φ ψ h1 h2 => ((hC.1 k).2 φ ψ h1 h2).1
  have fneg : ∀ k φ, φ ∈ Fr z δ lam m η k → -φ ∈ Fr z δ lam m η k :=
    fun k φ h => ((hC.1 k).2 φ φ h h).2
  have fsub : ∀ k φ ψ, φ ∈ Fr z δ lam m η k → ψ ∈ Fr z δ lam m η k → φ - ψ ∈ Fr z δ lam m η k :=
    fun k φ ψ h1 h2 => by rw [sub_eq_add_neg]; exact add_pow_frobenius k _ _ h1 (fneg k _ h2)
  have fzero : ∀ k, (0 : Kf) ∈ Fr z δ lam m η k := fun k => (hC.1 k).1
  have fmono : ∀ k k' φ, k ≤ k' → φ ∈ Fr z δ lam m η k → φ ∈ Fr z δ lam m η k' :=
    fun k k' φ h hφ => hC.2.2.1 k k' h hφ
  have fmul : ∀ k k' k'' φ ψ, φ ∈ Fr z δ lam m η k → ψ ∈ Fr z δ lam m η k' → k + k' ≤ k'' →
      φ * ψ ∈ Fr z δ lam m η k'' := fun k k' k'' φ ψ h1 h2 h3 => fmono _ _ _ h3 (hC.2.1 k k' φ ψ h1 h2)
  have fder : ∀ k φ, φ ∈ Fr z δ lam m η k → dd φ ∈ Fr z δ lam m η (k + 2) := fun k φ h => by
    rw [hdd]; exact hC.2.2.2 (d w) w hwz (hdual w hwz) k φ h
  have fconst : ∀ (c : ℚ) k, algebraMap ℚ Kf c ∈ Fr z δ lam m η k := fun c k =>
    fmono 0 k _ (Nat.zero_le _) ⟨C c, by simp, by simp⟩
  have hlam1 : ∀ j, (lam j).totalDegree ≤ 1 := fun j => (hSt.2.1.1 j).1.totalDegree_le
  have hdegreeD : (D2 ℤ).totalDegree ≤ 3 := by
    unfold D2 VariableQ VariableR; exact le_trans (totalDegree_sub_le_max_of_le (dpow 3 (dX _)) (dpow 2 (dX _))) (by norm_num)
  have hΔdeg : (Delta z m).totalDegree ≤ 10 * δ := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j hj =>
      ((IsogenyEstimate.E.GenericState.totalDegree_pderiv_le j (m j)).trans (Nat.sub_le _ _)).trans
        (hSt.2.2.2.1 j (by simpa [upSet] using hj)).2.1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hby : (bind₁ (fun j => lam (Fin.castAdd 5 j)) (D2 ℤ)).totalDegree ≤ 3 :=
    (deg_bind_le _ (fun j => hlam1 _) _).trans hdegreeD
  have hbq : (bind₁ (fun j => lam (Fin.natAdd 5 j)) (D2 ℤ)).totalDegree ≤ 3 :=
    (deg_bind_le _ (fun j => hlam1 _) _).trans hdegreeD
  set uuP := Delta z m * bind₁ (fun j => lam (Fin.castAdd 5 j)) (D2 ℤ) *
    bind₁ (fun j => lam (Fin.natAdd 5 j)) (D2 ℤ) with huuPd
  have huuP : aeval η uuP = uu z lam m η := by
    simp only [huuPd, map_mul, aeval_bind₁, uu]; rfl
  have huudeg : uuP.totalDegree ≤ 10 * δ + 6 := (totalDegree_mul_le_add_of_le (totalDegree_mul_le_add_of_le hΔdeg hby) hbq).trans (by omega)
  have fint : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 19 * δ → aeval η p ∈ Fr z δ lam m η 1 := by
    intro p hp
    refine ⟨map (algebraMap ℤ ℚ) (p * uuP), (deg_map_le _ _).trans ((totalDegree_mul_le_add_of_le hp huudeg).trans (by omega)), ?_⟩
    rw [aeval_map_algebraMap, map_mul, huuP, pow_one, mul_div_assoc, div_self huu, mul_one]
  have hY1 : Y 1 ∈ Fr z δ lam m η 1 := fint _ ((hlam1 _).trans (by omega))
  have hQ1 : Q 1 ∈ Fr z δ lam m η 1 := fint _ ((hlam1 _).trans (by omega))
  have ht1 : Q 0 - Y 0 ∈ Fr z δ lam m η 1 := by
    have := fint (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) ((totalDegree_sub_le_max_of_le (hlam1 _) (hlam1 _)).trans (by omega))
    rwa [map_sub] at this
  have hD2q1 : aeval Q (D2 ℤ) ∈ Fr z δ lam m η 1 := by
    have := fint _ (hbq.trans (by omega)); rwa [aeval_bind₁] at this
  choose G hG using hE6b F Kf z δ ξ m η (d w) w (by omega) hSt.2.2.2.1 hGP hΔ hwz (hdual w hwz)
  have hder : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 1 → dd (aeval η p) ∈ Fr z δ lam m η 1 := by
    intro p hp
    refine ⟨(∑ j, map (algebraMap ℤ ℚ) (pderiv j p) * G j) *
      map (algebraMap ℤ ℚ) (bind₁ (fun j => lam (Fin.castAdd 5 j)) (D2 ℤ) *
        bind₁ (fun j => lam (Fin.natAdd 5 j)) (D2 ℤ)), ?_, ?_⟩
    · refine (totalDegree_mul_le_add_of_le ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
        totalDegree_mul_le_add_of_le ((deg_map_le _ _).trans ((IsogenyEstimate.E.GenericState.totalDegree_pderiv_le j p).trans (Nat.sub_le _ _)))
          (hG j).1)) ((deg_map_le _ _).trans (totalDegree_mul_le_add_of_le hby hbq))).trans ?_
      nlinarith
    · rw [pow_one, eq_div_iff huu, ← huuP, hdd, der_aeval10]
      simp only [huuPd, map_mul, map_sum, aeval_map_algebraMap, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hG j).2]; ring
  have hY0d : dd (Y 0) ∈ Fr z δ lam m η 1 := hder _ (hlam1 _)
  have hQ0d : dd (Q 0) ∈ Fr z δ lam m η 1 := hder _ (hlam1 _)
  have hBK : ∀ Z : Fin 5 → Kf, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 1 ∈ Fr z δ lam m η 1 →
      ∀ a b, BracketMatrixAtPoint (Z 0) a b ∈ Fr z δ lam m η 1 := by
    intro Z hZ hZ1 a b
    rw [← BY_eval nu hQ hZ]
    have hc : Z 1 * Z 0 * (Z 0 - 1) = 1 / 2 := by linear_combination hZ / 2
    have h2 : (2 : Kf) ∈ Fr z δ lam m η 0 := by simpa using fconst 2 0
    have hh : (2⁻¹ : Kf) ∈ Fr z δ lam m η 1 := by simpa using fconst 2⁻¹ 1
    have h1 : (1 : Kf) ∈ Fr z δ lam m η 1 := by simpa using fconst 1 1
    fin_cases a <;> fin_cases b <;> simp [BracketMatrixGeneric, BracketMatrix, VariableA, cY, VariableL, hc] <;>
      (first | exact fzero 1 | exact hZ1 | exact fneg 1 _ hh | exact fneg 1 _ h1 |
        exact fmul 0 1 1 _ _ h2 hZ1 (by norm_num))
  have hBy := hBK Y hry hY1
  have hBq := hBK Q hrq hQ1
  have hnab : ∀ Z : Fin 5 → Kf, (∀ a b, BracketMatrixAtPoint (Z 0) a b ∈ Fr z δ lam m η 1) → dd (Z 0) ∈ Fr z δ lam m η 1 →
      ∀ k (v : Fin 3 → Kf), (∀ r, v r ∈ Fr z δ lam m η k) → ∀ r, nab dd (Z 0) v r ∈ Fr z δ lam m η (k + 2) := by
    intro Z hB hd0 k v hv r
    simp only [nab, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine fsub _ _ _ (fder k _ (hv r)) (fmul 1 (k + 1) _ _ _ hd0 (add_pow_frobenius _ _ _ (add_pow_frobenius _ _ _
      (fmul 1 k _ _ _ (hB r 0) (hv 0) (by omega)) (fmul 1 k _ _ _ (hB r 1) (hv 1) (by omega)))
      (fmul 1 k _ _ _ (hB r 2) (hv 2) (by omega))) (by omega))
  have hdetF : ∀ (M : Matrix (Fin 3) (Fin 3) Kf) (k0 k1 k2 : ℕ), (∀ a, M a 0 ∈ Fr z δ lam m η k0) →
      (∀ a, M a 1 ∈ Fr z δ lam m η k1) → (∀ a, M a 2 ∈ Fr z δ lam m η k2) →
      M.det ∈ Fr z δ lam m η (k0 + k1 + k2) := by
    intro M k0 k1 k2 h0 h1 h2
    have t3 : ∀ (x y u : Kf) (ka kb kc : ℕ), x ∈ Fr z δ lam m η ka → y ∈ Fr z δ lam m η kb →
        u ∈ Fr z δ lam m η kc → ka + kb + kc = k0 + k1 + k2 → x * y * u ∈ Fr z δ lam m η (k0 + k1 + k2) :=
      fun x y u ka kb kc hx hy hu he => fmul (ka + kb) kc _ _ _ (fmul ka kb _ _ _ hx hy le_rfl) hu (by omega)
    rw [Matrix.det_fin_three]
    refine fsub _ _ _ (add_pow_frobenius _ _ _ (add_pow_frobenius _ _ _ (fsub _ _ _ (fsub _ _ _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact t3 _ _ _ k0 k1 k2 (h0 0) (h1 1) (h2 2) rfl
    · exact t3 _ _ _ k0 k2 k1 (h0 0) (h2 1) (h1 2) (by omega)
    · exact t3 _ _ _ k1 k0 k2 (h1 0) (h0 1) (h2 2) (by omega)
    · exact t3 _ _ _ k1 k2 k0 (h1 0) (h2 1) (h0 2) (by omega)
    · exact t3 _ _ _ k2 k0 k1 (h2 0) (h0 1) (h1 2) (by omega)
    · exact t3 _ _ _ k2 k1 k0 (h2 0) (h1 1) (h0 2) (by omega)
  have hMn := hDerivationCoordMemFrac F (xOf y q) z δ ξ lam mu m Kf η (d i) i hδ hSt hGP huu hi (hdual i hi)
  have hnF : ∀ r, n r ∈ Fr z δ lam m η 1 := hMn.1 n hn
  have hn'F : ∀ r, n' r ∈ Fr z δ lam m η 1 := hMn.2 n' hn'
  have c1 := hnab Y hBy hY0d 1 n hnF
  have c2 := hnab Y hBy hY0d _ _ c1
  have c3 := hnab Y hBy hY0d _ _ c2
  have c1' := hnab Q hBq hQ0d 1 n' hn'F
  have c2' := hnab Q hBq hQ0d _ _ c1'
  have c3' := hnab Q hBq hQ0d _ _ c2'
  have hdet9 : (nablaWronskian dd (Y 0) n).det ∈ Fr z δ lam m η 9 :=
    hdetF _ 1 3 5 (fun a => by simpa [nablaWronskian] using hnF a) (fun a => by simpa [nablaWronskian] using c1 a)
      (fun a => by simpa [nablaWronskian] using c2 a)
  have hdef16 : ∀ r, ((nablaWronskian dd (Y 0) n).det • nab dd (Q 0) (nab dd (Q 0) (nab dd (Q 0) n')) -
      (nablaWronskian dd (Q 0) n').mulVec ((nablaWronskian dd (Y 0) n).adjugate.mulVec
        (nab dd (Y 0) (nab dd (Y 0) (nab dd (Y 0) n))))) r ∈ Fr z δ lam m η 16 := by
    intro r
    rw [← Matrix.cramer_eq_adjugate_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cramer_apply]
    refine fsub _ _ _ (fmul 9 7 _ _ _ hdet9 (c3' r) le_rfl) (add_pow_frobenius _ _ _ (add_pow_frobenius _ _ _ ?_ ?_) ?_)
    · refine fmul 1 15 _ _ _ (by simpa [nablaWronskian] using hn'F r) (hdetF _ 7 3 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, nablaWronskian] <;> first | exact c3 a | exact c1 a | exact c2 a
    · refine fmul 3 13 _ _ _ (by simpa [nablaWronskian] using c1' r) (hdetF _ 1 7 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, nablaWronskian] <;> first | exact c3 a | exact hnF a | exact c2 a
    · refine fmul 5 11 _ _ _ (by simpa [nablaWronskian] using c2' r) (hdetF _ 1 3 7 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, nablaWronskian] <;> first | exact c3 a | exact hnF a | exact c1 a
  have hε := hE6d F Kf z δ ξ lam mu m η w hw hδ hSt.2.1 hSt.2.2.2.1 hGP huu nu π hPV
  have h20 : ∀ φ (k : ℕ), φ ∈ Fr z δ lam m η k → k ≤ 20 → φ ≠ 0 →
      ((-(deltaPowTwentySeven δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((deltaPowTwentySeven δ : ℕ) : ℤ) : WithTop ℤ) :=
    fun φ k h hk hne => hε φ (fmono k 20 φ hk h) hne
  have hnb : ∀ r, HasValueAtLeast nu (-((deltaPowTwentySeven δ : ℕ) : ℤ)) (n r) := by
    intro r
    by_cases h0 : n r = 0
    · rw [h0]; exact ge_zero nu _
    · exact (h20 _ 1 (hnF r) (by norm_num) h0).1
  have hset : Setting (η w) dd (Y 0) := ⟨htr, hfin, by rw [hdd]; exact hdw, (hne Y hry).1, (hne Y hry).2⟩
  have hdet0 := IsogenyEstimate.M.M3_holds (initialCoordinateField z η) Kf (η w) dd (Y 0) hset n hn0
  have hD2Q : aeval Q (D2 ℚ) = aeval Q (D2 ℤ) := by simp [D2, VariableQ, VariableR]
  have hrk : e ≤ δ ^ 10 := hrank
  have hμ : δ ^ 28 = δ * δ ^ 27 := by ring
  have h1027 : δ ^ 10 ≤ δ ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine multiplicity_core_final_step nu hQ dd π hPV.2.2 hy hq ht hry hrq (muE δ) ?_ hg (d i) (d w) hdd.symm e (deltaPowTwentySeven δ)
    (deltaPowTwentySeven δ) (deltaPowTwentySeven δ) (deltaPowTwentySeven δ) (deltaPowTwentySeven δ) (hbd i hi) (hbd w hwz) n n' nl hn hn' hnl hnb ?_ ?_ hdet0
    ?_ ?_ ?_ ?_
  · unfold muE; exact le_trans (by omega) (Nat.le_self_pow (by norm_num) δ)
  · rw [hD2Q]; exact_mod_cast (h20 _ 1 hD2q1 (by norm_num) hD2q).2
  · exact_mod_cast (h20 _ 1 ht1 (by norm_num) htne).2
  · exact_mod_cast (h20 _ 9 hdet9 (by norm_num) hdet0).2
  · intro r hr0'; exact_mod_cast (h20 _ 16 (hdef16 r) (by norm_num) hr0').2
  · intro Ψ hΨ
    exact IsogenyEstimate.M.M2_holds (initialCoordinateField z η) Kf (η w) dd (Y 0) (Q 0) hset (hne Q hrq).1 (hne Q hrq).2 Ψ hΨ
  · have hA : 1024 * δ ^ 27 ≤ δ ^ 28 := by rw [hμ]; exact Nat.mul_le_mul_right _ hδ
    have hp : 0 < δ ^ 27 := by positivity
    unfold muE deltaPowTwentySeven; linarith

end Main

end

end IsogenyEstimate.M.GenericPointDerivations
