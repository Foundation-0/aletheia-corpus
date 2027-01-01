import Ising.PaperII.Virial.Shells.Map

set_option autoImplicit false

/-!
# The virial shell identity: activity-level transport, restriction and homogeneity

Three facts about the fixed-density activities `virS_act` (VirSFix) needed for the locality of the
logarithmic activities (L1.r, in VirSGlue): transport along a ring map, restriction to the sites
of positive density, and homogeneity in independent site densities. Decomposition proposed on
17 December by the prover of VirSGlue.
-/

open Polynomial

namespace Ising3D

noncomputable section

variable {W : Type*} [DecidableEq W] {R : Type*} [CommRing R]

omit [DecidableEq W] in
/-- A ring map `Ψ` of power series that acts on constants by `φ` and sends `ρ` to `c ρ` carries
`Q_Λ(ρ τ u)` to `Q_Λ` of the image weight at the activities `ρ (c φ(τ)) Ψ(u)`. -/
private theorem virS_aux_actloc_Q_hom {R' : Type*} [CommRing R']
    (Ψ : PowerSeries R →+* PowerSeries R') (φ : R →+* R') (c : R')
    (hC : ∀ a, Ψ (PowerSeries.C a) = PowerSeries.C (φ a))
    (hX : Ψ PowerSeries.X = PowerSeries.C c * PowerSeries.X)
    (ω : Finset W → R) (τ : W → R) (Λ : Finset W) (u : W → PowerSeries R) :
    Ψ (virS_Q ω Λ (virS_z τ u)) =
      virS_Q (fun S ↦ φ (ω S)) Λ (virS_z (fun i ↦ c * φ (τ i)) fun i ↦ Ψ (u i)) := by
  unfold virS_Q virS_z
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, map_prod, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, hC]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, hX, hC, map_mul]
  ring

/-- The same for `R_i`. -/
private theorem virS_aux_actloc_Qd_hom {R' : Type*} [CommRing R']
    (Ψ : PowerSeries R →+* PowerSeries R') (φ : R →+* R') (c : R')
    (hC : ∀ a, Ψ (PowerSeries.C a) = PowerSeries.C (φ a))
    (hX : Ψ PowerSeries.X = PowerSeries.C c * PowerSeries.X)
    (ω : Finset W → R) (τ : W → R) (Λ : Finset W) (u : W → PowerSeries R) (i : W) :
    Ψ (virS_Qd ω Λ (virS_z τ u) i) =
      virS_Qd (fun S ↦ φ (ω S)) Λ (virS_z (fun i ↦ c * φ (τ i)) fun i ↦ Ψ (u i)) i := by
  unfold virS_Qd virS_z
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, map_prod, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, hC]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, hX, hC, map_mul]
  ring

/-- The equations of the activities are transported by such a ring map. -/
private theorem virS_aux_actloc_isAct_hom {R' : Type*} [CommRing R']
    (Ψ : PowerSeries R →+* PowerSeries R') (φ : R →+* R') (c : R')
    (hC : ∀ a, Ψ (PowerSeries.C a) = PowerSeries.C (φ a))
    (hX : Ψ PowerSeries.X = PowerSeries.C c * PowerSeries.X)
    (h0 : ∀ f, PowerSeries.constantCoeff (Ψ f) = φ (PowerSeries.constantCoeff f))
    (ω : Finset W → R) (τ : W → R) (Λ : Finset W) (u : W → PowerSeries R)
    (hu : virS_IsAct ω τ Λ u) :
    virS_IsAct (fun S ↦ φ (ω S)) (fun i ↦ c * φ (τ i)) Λ fun i ↦ Ψ (u i) := by
  obtain ⟨hu0, hoff, heq⟩ := hu
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [h0, hu0, map_one]
  · simp only [hoff i hi, map_one]
  · rw [← virS_aux_actloc_Q_hom Ψ φ c hC hX, ← virS_aux_actloc_Qd_hom Ψ φ c hC hX, ← map_mul,
      heq i hi]

/-- Transport of the activities along a ring map `Ψ` of power series that acts on constants by
`φ` and sends `ρ` to `c ρ`. -/
private theorem virS_aux_actloc_act_hom {R' : Type*} [CommRing R']
    (Ψ : PowerSeries R →+* PowerSeries R') (φ : R →+* R') (c : R')
    (hC : ∀ a, Ψ (PowerSeries.C a) = PowerSeries.C (φ a))
    (hX : Ψ PowerSeries.X = PowerSeries.C c * PowerSeries.X)
    (h0 : ∀ f, PowerSeries.constantCoeff (Ψ f) = φ (PowerSeries.constantCoeff f))
    (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1) (τ : W → R) (Λ : Finset W) :
    virS_act (fun S ↦ φ (ω S)) (fun i ↦ c * φ (τ i)) Λ = fun i ↦ Ψ (virS_act ω τ Λ i) :=
  virS_act_eq _ (by rw [hω0, map_one]) (fun i ↦ by rw [hω1, map_one]) _ _ _
    (virS_aux_actloc_isAct_hom Ψ φ c hC hX h0 ω τ Λ _ (virS_act_spec ω hω0 hω1 τ Λ))

/-- Transport of the activities along a ring map. -/
theorem virS_act_map {R' : Type*} [CommRing R'] (φ : R →+* R') (ω : Finset W → R)
    (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1) (τ : W → R) (Λ : Finset W) (i : W) :
    PowerSeries.map φ (virS_act ω τ Λ i) =
      virS_act (fun S ↦ φ (ω S)) (fun k ↦ φ (τ k)) Λ i := by
  have h := virS_aux_actloc_act_hom (PowerSeries.map φ) φ 1 (fun a ↦ PowerSeries.map_C φ a)
    (by rw [PowerSeries.map_X, map_one, one_mul])
    (fun f ↦ by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply])
    ω hω0 hω1 τ Λ
  simp only [one_mul] at h
  rw [h]

omit [DecidableEq W] in
/-- `Q_Λ(z) = Q_B(z)` when the activities vanish on `Λ \ B`. -/
private theorem virS_aux_actloc_Q_restrict (ω : Finset W → R) {B Λ : Finset W} (hB : B ⊆ Λ)
    (z : W → PowerSeries R) (hz : ∀ j ∈ Λ, j ∉ B → z j = 0) :
    virS_Q ω Λ z = virS_Q ω B z := by
  unfold virS_Q
  refine (Finset.sum_subset (Finset.powerset_mono.2 hB) fun S hS hSB ↦ ?_).symm
  rw [Finset.mem_powerset] at hS hSB
  obtain ⟨j, hjS, hjB⟩ := Finset.not_subset.1 hSB
  rw [Finset.prod_eq_zero hjS (hz j (hS hjS) hjB), mul_zero]

/-- `R_i^Λ(z) = R_i^B(z)` when the activities vanish on `Λ \ B`. -/
private theorem virS_aux_actloc_Qd_restrict (ω : Finset W → R) {B Λ : Finset W} (hB : B ⊆ Λ)
    (z : W → PowerSeries R) (hz : ∀ j ∈ Λ, j ∉ B → z j = 0) (i : W) :
    virS_Qd ω Λ z i = virS_Qd ω B z i := by
  unfold virS_Qd
  refine (Finset.sum_subset (Finset.powerset_mono.2 (Finset.erase_subset_erase i hB))
    fun S hS hSB ↦ ?_).symm
  rw [Finset.mem_powerset] at hS hSB
  obtain ⟨j, hjS, hjB⟩ := Finset.not_subset.1 hSB
  have hjΛ := Finset.mem_erase.1 (hS hjS)
  rw [Finset.prod_eq_zero hjS (hz j hjΛ.2 fun h ↦ hjB (Finset.mem_erase.2 ⟨hjΛ.1, h⟩)),
    mul_zero]

omit [DecidableEq W] in
/-- `Q_B` only depends on the activities on `B`. -/
private theorem virS_aux_actloc_Q_congr (ω : Finset W → R) (B : Finset W)
    (z z' : W → PowerSeries R) (h : ∀ j ∈ B, z j = z' j) :
    virS_Q ω B z = virS_Q ω B z' := by
  unfold virS_Q
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.prod_congr rfl fun j hj ↦ h j (Finset.mem_powerset.mp hS hj)]

/-- `R_i^B` only depends on the activities on `B`. -/
private theorem virS_aux_actloc_Qd_congr (ω : Finset W → R) (B : Finset W)
    (z z' : W → PowerSeries R) (h : ∀ j ∈ B, z j = z' j) (i : W) :
    virS_Qd ω B z i = virS_Qd ω B z' i := by
  unfold virS_Qd
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.prod_congr rfl fun j hj ↦
    h j (Finset.mem_of_mem_erase (Finset.mem_powerset.mp hS hj))]

/-- Restriction: sites of zero density can be removed. -/
theorem virS_act_restrict (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (τ τ' : W → R) {B Λ : Finset W} (hB : B ⊆ Λ) (hτ : ∀ k ∈ B, τ' k = τ k)
    (hτ0 : ∀ k ∈ Λ, k ∉ B → τ' k = 0) (i : W) (hi : i ∈ B) :
    virS_act ω τ' Λ i = virS_act ω τ B i := by
  have hspec := virS_act_spec ω hω0 hω1 τ' Λ
  set u := virS_act ω τ' Λ with hu_def
  set v : W → PowerSeries R := fun k ↦ if k ∈ B then u k else 1 with hv_def
  have hzB : ∀ j ∈ B, virS_z τ v j = virS_z τ' u j := fun j hj ↦ by
    simp only [virS_z, hv_def, hj, ↓reduceIte, hτ j hj]
  have hz0 : ∀ j ∈ Λ, j ∉ B → virS_z τ' u j = 0 := fun j hj hjB ↦ by
    simp [virS_z, hτ0 j hj hjB]
  have hv : virS_IsAct ω τ B v := by
    refine ⟨fun k ↦ ?_, fun k hk ↦ by simp only [hv_def, hk, ↓reduceIte], fun k hk ↦ ?_⟩
    · by_cases h : k ∈ B
      · simp only [hv_def, h, ↓reduceIte]
        exact hspec.1 k
      · simp only [hv_def, h, ↓reduceIte, map_one]
    · rw [virS_aux_actloc_Q_congr ω B _ _ hzB, virS_aux_actloc_Qd_congr ω B _ _ hzB,
        ← virS_aux_actloc_Q_restrict ω hB _ hz0, ← virS_aux_actloc_Qd_restrict ω hB _ hz0]
      simp only [hv_def, hk, ↓reduceIte]
      exact hspec.2.2 k (hB hk)
  rw [virS_act_eq ω hω0 hω1 τ B v hv]
  simp only [hv_def, hi, ↓reduceIte]

/-- The formal logarithm commutes with ring maps (series with constant term one). -/
private theorem virS_aux_actloc_map_logOf {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B]
    [Algebra ℚ B] (h : A →+* B) (f : PowerSeries A) (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.map h (PowerSeries.logOf f) = PowerSeries.logOf (PowerSeries.map h f) := by
  have hs : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, hf, map_one, sub_self])
  have h1 := PowerSeries.map_subst (h := h) hs (PowerSeries.log A)
  rw [PowerSeries.map_log, map_sub, map_one] at h1
  rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq]
  exact h1

/-- The formal logarithm commutes with the substitution `ρ ↦ c ρ`. -/
private theorem virS_aux_actloc_logOf_rescale {A : Type*} [CommRing A] [Algebra ℚ A] (a : A)
    {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.rescale a (PowerSeries.logOf f) =
      PowerSeries.logOf (PowerSeries.rescale a f) := by
  have hd : ∀ g : PowerSeries A, PowerSeries.derivative (R := A) (PowerSeries.rescale a g) =
      PowerSeries.C a * PowerSeries.rescale a (PowerSeries.derivative (R := A) g) := by
    intro g
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_derivative]
    ring
  have hc : ∀ g : PowerSeries A, PowerSeries.constantCoeff (PowerSeries.rescale a g) =
      PowerSeries.constantCoeff g := by
    intro g
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine p2C_logOf_unique (by rw [hc, hf]) (by rw [hc, PowerSeries.constantCoeff_logOf hf]) ?_
  rw [hd, hd, mul_assoc, ← map_mul, p2C_logOf_deriv hf]

/-- **Scaling the profile rescales the activities**: `u[c τ](ρ) = u[τ](c ρ)`. -/
private theorem virS_aux_actloc_act_rescale (ω : Finset W → R) (hω0 : ω ∅ = 1)
    (hω1 : ∀ i, ω {i} = 1) (τ : W → R) (Λ : Finset W) (c : R) :
    virS_act ω (fun i ↦ c * τ i) Λ = fun i ↦ PowerSeries.rescale c (virS_act ω τ Λ i) := by
  have h := virS_aux_actloc_act_hom (PowerSeries.rescale c) (RingHom.id R) c (fun a ↦ ?_)
    (PowerSeries.rescale_X c) (fun f ↦ ?_) ω hω0 hω1 τ Λ
  · simpa only [RingHom.id_apply] using h
  · ext n
    rcases n with _ | n <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, RingHom.id_apply]

omit [DecidableEq W] in
/-- The grading map `t_i ↦ s t_i`, `R[t] → R[t][s]`. -/
private def virS_aux_actloc_grade (W R : Type*) [CommRing R] :
    MvPolynomial W R →+* Polynomial (MvPolynomial W R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    fun i ↦ Polynomial.X * Polynomial.C (MvPolynomial.X i)

omit [DecidableEq W] in
/-- The grading map on a homogeneous polynomial of degree `n`. -/
private theorem virS_aux_actloc_grade_homogeneous {q : MvPolynomial W R} {n : ℕ}
    (hq : q.IsHomogeneous n) :
    virS_aux_actloc_grade W R q = Polynomial.C q * Polynomial.X ^ n := by
  conv_rhs => rw [← MvPolynomial.eval₂_eta q]
  rw [virS_aux_actloc_grade, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq,
    MvPolynomial.eval₂_eq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow]
  rw [← hq.degree_eq_sum_deg_support hd]
  ring

omit [DecidableEq W] in
/-- The coefficients of the grading map are the homogeneous components. -/
private theorem virS_aux_actloc_grade_coeff (p : MvPolynomial W R) (m : ℕ) :
    (virS_aux_actloc_grade W R p).coeff m = MvPolynomial.homogeneousComponent m p := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
  simp only [map_sum, virS_aux_actloc_grade_homogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous _ p), Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero]
    rw [Finset.mem_range] at h
    omega

omit [DecidableEq W] in
/-- A polynomial whose grading is `p s^k` is homogeneous of degree `k`. -/
private theorem virS_aux_actloc_isHomogeneous_of_grade (p : MvPolynomial W R) (k : ℕ)
    (h : virS_aux_actloc_grade W R p = Polynomial.C p * Polynomial.X ^ k) :
    p.IsHomogeneous k := by
  intro d hd
  have hc : (MvPolynomial.homogeneousComponent (d.degree) p).coeff d ≠ 0 := by
    simpa [MvPolynomial.coeff_homogeneousComponent] using hd
  rw [← virS_aux_actloc_grade_coeff, h, Polynomial.coeff_C_mul_X_pow] at hc
  split_ifs at hc with hk
  · rw [← hk, Finsupp.degree_eq_weight_one, Pi.one_def]
  · exact absurd rfl hc

/-- Homogeneity: with independent site densities `X_k`, the `ρ^n` coefficient of the logarithm of
an activity is homogeneous of degree `n`. -/
theorem virS_logAct_homogeneous [Algebra ℚ R] (ω : Finset W → R) (hω0 : ω ∅ = 1)
    (hω1 : ∀ i, ω {i} = 1) (Λ : Finset W) (i : W) (n : ℕ) :
    (PowerSeries.coeff n (PowerSeries.logOf (virS_act (fun S ↦ MvPolynomial.C (ω S))
      (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) Λ i))).IsHomogeneous n := by
  have hC0 : MvPolynomial.C (ω ∅) = (1 : MvPolynomial W R) := by rw [hω0, map_one]
  have hC1 : ∀ i, MvPolynomial.C (ω {i}) = (1 : MvPolynomial W R) := fun i ↦ by
    rw [hω1, map_one]
  have hCC0 : Polynomial.C (MvPolynomial.C (ω ∅)) = (1 : Polynomial (MvPolynomial W R)) := by
    rw [hC0, map_one]
  have hCC1 : ∀ i, Polynomial.C (MvPolynomial.C (ω {i})) =
      (1 : Polynomial (MvPolynomial W R)) := fun i ↦ by rw [hC1, map_one]
  have ha := (virS_act_spec (fun S ↦ MvPolynomial.C (ω S)) hC0 hC1
    (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) Λ).1 i
  have hCa : PowerSeries.constantCoeff (PowerSeries.map Polynomial.C (virS_act
      (fun S ↦ MvPolynomial.C (ω S)) (fun k ↦ (MvPolynomial.X k : MvPolynomial W R)) Λ i)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, ha, map_one]
  refine virS_aux_actloc_isHomogeneous_of_grade _ n ?_
  have hg : (fun k ↦ virS_aux_actloc_grade W R (MvPolynomial.X k)) =
      fun k ↦ Polynomial.X * Polynomial.C (MvPolynomial.X k : MvPolynomial W R) := by
    funext k
    simp [virS_aux_actloc_grade]
  have hw : (fun S ↦ virS_aux_actloc_grade W R (MvPolynomial.C (ω S))) =
      fun S ↦ Polynomial.C (MvPolynomial.C (ω S) : MvPolynomial W R) := by
    funext S
    simp [virS_aux_actloc_grade]
  rw [← PowerSeries.coeff_map, virS_aux_actloc_map_logOf _ _ ha,
    virS_act_map _ (fun S ↦ MvPolynomial.C (ω S)) hC0 hC1, hg, hw,
    virS_aux_actloc_act_rescale (fun S ↦ Polynomial.C (MvPolynomial.C (ω S))) hCC0 hCC1]
  beta_reduce
  rw [← virS_act_map Polynomial.C (fun S ↦ MvPolynomial.C (ω S)) hC0 hC1,
    ← virS_aux_actloc_logOf_rescale _ hCa, ← virS_aux_actloc_map_logOf _ _ ha,
    PowerSeries.coeff_rescale, PowerSeries.coeff_map, mul_comm]

end

end Ising3D
