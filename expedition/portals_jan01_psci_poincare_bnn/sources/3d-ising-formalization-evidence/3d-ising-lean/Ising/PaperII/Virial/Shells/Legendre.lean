import Ising.PaperII.Virial.Shells.Fix

set_option autoImplicit false

/-!
# The virial shell identity and the central-inversion join, part 2 of 9: `VirSLegendre`

Statements designed on 17 December 2026 for the order-34 pipeline of the hand-off repository
(lemmas L1 and L6 of the research note `report/supporting/numerics_2026_12_17`); the plan is in the
evidence folder `paper2_2026_12_17/design_virial`. Conventions (from the first part):
see `VirSFix`.
-/

open Polynomial

namespace Ising3D

noncomputable section

/-! ### Auxiliary facts: the formal logarithm and the multilinear `Q_Λ` -/

section legendreAux

variable {W : Type*} [DecidableEq W]

/-- The logarithmic derivative: `(log f)' f = f'` for `f` with constant term one. -/
private theorem virS_aux_leg_logOf_deriv {A : Type*} [CommRing A] [Algebra ℚ A]
    {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.derivative (R := A) (PowerSeries.logOf f) * f =
      PowerSeries.derivative (R := A) f := by
  have h0 : PowerSeries.constantCoeff (f - 1) = 0 := by rw [map_sub, hf, map_one, sub_self]
  have h := quickLc_derivative_log_subst_mul h0
  rwa [add_sub_cancel, map_sub, PowerSeries.derivative_one, sub_zero] at h

/-- Uniqueness of the formal logarithm: a series `G` without constant term with `G' f = f'`
is `log f`. -/
private theorem virS_aux_leg_logOf_unique {A : Type*} [CommRing A] [Algebra ℚ A]
    {f G : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1)
    (hG : PowerSeries.constantCoeff G = 0)
    (h : PowerSeries.derivative (R := A) G * f = PowerSeries.derivative (R := A) f) :
    G = PowerSeries.logOf f := by
  have hud : HasUniqueDiv A := .of_module_rat A
  have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hf]; exact isUnit_one)
  refine PowerSeries.derivative.ext (hu.mul_left_injective ?_) ?_
  · exact h.trans (virS_aux_leg_logOf_deriv hf).symm
  · rw [hG, PowerSeries.constantCoeff_logOf hf]

/-- `log (f g) = log f + log g` for series with constant term one. -/
private theorem virS_aux_leg_logOf_mul {A : Type*} [CommRing A] [Algebra ℚ A]
    {f g : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.logOf (f * g) = PowerSeries.logOf f + PowerSeries.logOf g := by
  refine (virS_aux_leg_logOf_unique (by rw [map_mul, hf, hg, mul_one])
    (by rw [map_add, PowerSeries.constantCoeff_logOf hf, PowerSeries.constantCoeff_logOf hg,
      add_zero]) ?_).symm
  have h1 := virS_aux_leg_logOf_deriv hf
  have h2 := virS_aux_leg_logOf_deriv hg
  rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination g * h1 + f * h2

/-- A series divisible by `X ^ n`, `n ≥ 1`, has no constant term. -/
private theorem virS_aux_leg_constantCoeff_of_dvd {A : Type*} [CommRing A] {n : ℕ}
    (hn : 1 ≤ n) {g : PowerSeries A} (hg : (PowerSeries.X : PowerSeries A) ^ n ∣ g) :
    PowerSeries.constantCoeff g = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact PowerSeries.X_pow_dvd_iff.1 hg 0 hn

/-- If `X ^ n ∣ g` with `n ≥ 1`, then `log (1 + g) ≡ g` modulo `X ^ (2 n)`. -/
private theorem virS_aux_leg_logOf_one_add {A : Type*} [CommRing A] [Algebra ℚ A] {n : ℕ}
    (hn : 1 ≤ n) {g : PowerSeries A} (hg : (PowerSeries.X : PowerSeries A) ^ n ∣ g) :
    (PowerSeries.X : PowerSeries A) ^ (2 * n) ∣ PowerSeries.logOf (1 + g) - g := by
  have hs : PowerSeries.HasSubst g :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (virS_aux_leg_constantCoeff_of_dvd hn hg)
  set h : PowerSeries A := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 2) (PowerSeries.log A)
    with hh
  have hlog : PowerSeries.log A = PowerSeries.X + PowerSeries.X ^ 2 * h := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp [PowerSeries.coeff_X_pow_mul']
    · simp [hh, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X]
      ring_nf
  have e : PowerSeries.logOf (1 + g) - g = g ^ 2 * h.subst g := by
    rw [PowerSeries.logOf_eq, add_sub_cancel_left, hlog, ← PowerSeries.coe_substAlgHom hs,
      map_add, map_mul, map_pow, PowerSeries.coe_substAlgHom hs, PowerSeries.subst_X hs]
    ring
  rw [e, mul_comm 2 n, pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hg 2) _

/-- `∏ (z_i + a_i) ≡ ∏ z_i + Σ_j a_j ∏_{i ≠ j} z_i` modulo `I ^ 2` when every `a_i ∈ I`. -/
private theorem virS_aux_leg_prod_add {A : Type*} [CommRing A] (I : Ideal A) (S : Finset W)
    (z a : W → A) (ha : ∀ i ∈ S, a i ∈ I) :
    ∏ i ∈ S, (z i + a i) - ∏ i ∈ S, z i - ∑ j ∈ S, (∏ i ∈ S.erase j, z i) * a j ∈ I ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    have ha' : ∀ i ∈ S, a i ∈ I := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hP : ∏ i ∈ S, (z i + a i) - ∏ i ∈ S, z i ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_prod, map_prod, sub_eq_zero]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 (ha' i hi), add_zero]
    have hsum : ∑ j ∈ S, (∏ i ∈ (insert k S).erase j, z i) * a j =
        z k * ∑ j ∈ S, (∏ i ∈ S.erase j, z i) * a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
      rw [Finset.erase_insert_of_ne hkj,
        Finset.prod_insert (fun h ↦ hk (Finset.mem_of_mem_erase h)), mul_assoc]
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk,
      Finset.erase_insert hk, hsum]
    have e : (z k + a k) * ∏ i ∈ S, (z i + a i) - z k * ∏ i ∈ S, z i -
        ((∏ i ∈ S, z i) * a k + z k * ∑ j ∈ S, (∏ i ∈ S.erase j, z i) * a j) =
        z k * (∏ i ∈ S, (z i + a i) - ∏ i ∈ S, z i -
          ∑ j ∈ S, (∏ i ∈ S.erase j, z i) * a j) +
          a k * (∏ i ∈ S, (z i + a i) - ∏ i ∈ S, z i) := by ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (ih ha')) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul (ha k (Finset.mem_insert_self k S)) hP

/-- Re-indexing the pairs `j ∈ S ⊆ Λ` as `j ∈ Λ`, `S = insert j T`, `T ⊆ Λ \ {j}`. -/
private theorem virS_aux_leg_sum_powerset {M : Type*} [AddCommMonoid M] (Λ : Finset W)
    (f : Finset W → W → M) :
    ∑ S ∈ Λ.powerset, ∑ j ∈ S, f S j =
      ∑ j ∈ Λ, ∑ T ∈ (Λ.erase j).powerset, f (insert j T) j := by
  rw [Finset.sum_comm' (t' := Λ) (s' := fun j ↦ Λ.powerset.filter (fun S ↦ j ∈ S))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    refine Finset.sum_nbij' (fun S ↦ S.erase j) (fun T ↦ insert j T) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      exact Finset.mem_powerset.2 (Finset.erase_subset_erase j hS.1)
    · intro T hT
      rw [Finset.mem_powerset] at hT
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (Finset.insert_subset hj (hT.trans (Finset.erase_subset j Λ))),
        Finset.mem_insert_self j T⟩
    · intro S hS
      exact Finset.insert_erase (Finset.mem_filter.1 hS).2
    · intro T hT
      exact Finset.erase_insert fun h ↦ Finset.notMem_erase j Λ (Finset.mem_powerset.1 hT h)
    · intro S hS
      rw [Finset.insert_erase (Finset.mem_filter.1 hS).2]
  · intro S j
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2⟩, h.1 h.2⟩, fun h ↦ h.1⟩

/-- The derivative of a finite product. -/
private theorem virS_aux_leg_deriv_prod {R : Type*} [CommRing R] (S : Finset W)
    (f : W → PowerSeries R) :
    PowerSeries.derivative (R := R) (∏ i ∈ S, f i) =
      ∑ j ∈ S, (∏ i ∈ S.erase j, f i) * PowerSeries.derivative (R := R) (f j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.prod_insert hk, Derivation.leibniz, ih, Finset.sum_insert hk,
      Finset.erase_insert hk, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
    rw [Finset.erase_insert_of_ne hkj,
      Finset.prod_insert (fun h ↦ hk (Finset.mem_of_mem_erase h))]
    ring

/-- **Chain rule for `Q_Λ`**: `(Q_Λ(z))' = Σ_{j ∈ Λ} R_j(z) z_j'`. -/
private theorem virS_aux_leg_deriv_Q {R : Type*} [CommRing R] (ω : Finset W → R)
    (Λ : Finset W) (z : W → PowerSeries R) :
    PowerSeries.derivative (R := R) (virS_Q ω Λ z) =
      ∑ j ∈ Λ, virS_Qd ω Λ z j * PowerSeries.derivative (R := R) (z j) := by
  have h : ∀ S : Finset W, PowerSeries.derivative (R := R)
      (algebraMap R (PowerSeries R) (ω S) * ∏ i ∈ S, z i) =
      ∑ j ∈ S, algebraMap R (PowerSeries R) (ω S) * (∏ i ∈ S.erase j, z i) *
        PowerSeries.derivative (R := R) (z j) := by
    intro S
    rw [← Algebra.smul_def, Derivation.map_smul, virS_aux_leg_deriv_prod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, mul_assoc]
  simp only [virS_Q, virS_Qd, map_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun S _ ↦ h S, virS_aux_leg_sum_powerset]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.erase_insert fun h ↦ Finset.notMem_erase j Λ (Finset.mem_powerset.1 hT h)]

/-- **First-order expansion of `Q_Λ`**: if `z'_i = z_i + a_i` on `Λ` with every `a_i ∈ I`,
then `Q_Λ(z') ≡ Q_Λ(z) + Σ_j R_j(z) a_j` modulo `I ^ 2`. -/
private theorem virS_aux_leg_Q_add {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (ω : Finset W → R) (Λ : Finset W) (I : Ideal A) (z z' a : W → A)
    (hz : ∀ i ∈ Λ, z' i = z i + a i) (ha : ∀ i ∈ Λ, a i ∈ I) :
    virS_Q ω Λ z' - virS_Q ω Λ z - ∑ j ∈ Λ, virS_Qd ω Λ z j * a j ∈ I ^ 2 := by
  have e : virS_Q ω Λ z' - virS_Q ω Λ z - ∑ j ∈ Λ, virS_Qd ω Λ z j * a j =
      ∑ S ∈ Λ.powerset, algebraMap R A (ω S) * (∏ i ∈ S, (z i + a i) - ∏ i ∈ S, z i -
        ∑ j ∈ S, (∏ i ∈ S.erase j, z i) * a j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [virS_aux_leg_sum_powerset Λ fun S j ↦ algebraMap R A (ω S) * ((∏ i ∈ S.erase j, z i) * a j)]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.prod_congr rfl fun i hi ↦ hz i (Finset.mem_powerset.1 hS hi)]
    · simp only [virS_Qd, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.erase_insert fun h ↦ Finset.notMem_erase j Λ (Finset.mem_powerset.1 hT h)]
      ring
  rw [e]
  exact Ideal.sum_mem _ fun S hS ↦ Ideal.mul_mem_left _ _
    (virS_aux_leg_prod_add I S z a fun i hi ↦ ha i (Finset.mem_powerset.1 hS hi))

omit [DecidableEq W] in
/-- `Q_Λ(ρ τ u)` has constant term `ω ∅`. -/
private theorem virS_aux_leg_constantCoeff_Q {R : Type*} [CommRing R] (ω : Finset W → R)
    (τ : W → R) (Λ : Finset W) (u : W → PowerSeries R) :
    PowerSeries.constantCoeff (virS_Q ω Λ (virS_z τ u)) = ω ∅ := by
  simp only [virS_Q, map_sum, map_mul, map_prod]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    obtain ⟨k, hk⟩ := Finset.nonempty_of_ne_empty hS
    rw [Finset.prod_eq_zero hk (by simp [virS_z]), mul_zero]
  · simp

omit [DecidableEq W] in
/-- The derivative of `ρ c f`. -/
private theorem virS_aux_leg_deriv_XC {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    PowerSeries.derivative (R := R) (PowerSeries.X * PowerSeries.C c * f) =
      PowerSeries.C c * f +
        PowerSeries.X * PowerSeries.C c * PowerSeries.derivative (R := R) f := by
  simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_C, PowerSeries.derivative_X]
  ring

end legendreAux

/-! ### The formal Legendre transform (L1.s, L1.16) -/

section legendre

variable {W : Type*} [DecidableEq W] {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Stationarity in divisibility form: if `X ^ n ∣ u'_i - u_i` on `Λ` (`n ≥ 1`), then
`X ^ (2 n + 1) ∣ F(u') - F_Λ`. -/
private theorem virS_aux_leg_Fat_dvd (ω : Finset W → R) (hω0 : ω ∅ = 1)
    (hω1 : ∀ i, ω {i} = 1) (τ : W → R) (Λ : Finset W) {n : ℕ} (hn : 1 ≤ n)
    (u' : W → PowerSeries R) (h0 : ∀ i, PowerSeries.constantCoeff (u' i) = 1)
    (hD : ∀ i ∈ Λ, (PowerSeries.X : PowerSeries R) ^ n ∣ u' i - virS_act ω τ Λ i) :
    (PowerSeries.X : PowerSeries R) ^ (2 * n + 1) ∣ virS_Fat ω τ Λ u' - virS_F ω τ Λ := by
  obtain ⟨hu0, -, heq⟩ := virS_act_spec ω hω0 hω1 τ Λ
  set u := virS_act ω τ Λ with hu
  have hunit : ∀ i, IsUnit (u i) := fun i ↦
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hu0 i]; exact isUnit_one)
  choose v hv using fun i ↦ (hunit i).exists_right_inv
  set ε : W → PowerSeries R := fun i ↦ (u' i - u i) * v i with hε
  have hu' : ∀ i, u' i = u i * (1 + ε i) := fun i ↦ by
    simp only [hε]
    linear_combination -(u' i - u i) * hv i
  have hε1 : ∀ i, PowerSeries.constantCoeff (1 + ε i) = 1 := fun i ↦ by
    simp only [hε, map_add, map_one, map_mul, map_sub, h0, hu0, sub_self, zero_mul, add_zero]
  have hεX : ∀ i ∈ Λ, (PowerSeries.X : PowerSeries R) ^ n ∣ ε i := fun i hi ↦
    dvd_mul_of_dvd_left (hD i hi) _
  -- the logarithms of the activities
  set r : W → PowerSeries R := fun i ↦ PowerSeries.logOf (1 + ε i) - ε i with hr
  have hlogu : ∀ i, PowerSeries.logOf (u' i) - PowerSeries.logOf (u i) = ε i + r i := by
    intro i
    rw [hu' i, virS_aux_leg_logOf_mul (hu0 i) (hε1 i), hr]
    ring
  -- the first-order expansion of `Q`
  set z := virS_z τ u with hz
  set Q := virS_Q ω Λ z with hQ
  set a : W → PowerSeries R := fun i ↦ z i * ε i with ha
  have hz' : ∀ i ∈ Λ, virS_z τ u' i = z i + a i := by
    intro i _
    simp only [ha, hz, virS_z, hu' i]
    ring
  have haI : ∀ i ∈ Λ, a i ∈ Ideal.span {(PowerSeries.X : PowerSeries R) ^ (n + 1)} := by
    intro i hi
    rw [Ideal.mem_span_singleton, pow_succ']
    exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) (hεX i hi)
  have hexp := virS_aux_leg_Q_add ω Λ _ z (virS_z τ u') a hz' haI
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul] at hexp
  set s : PowerSeries R := ∑ j ∈ Λ, PowerSeries.X * PowerSeries.C (τ j) * ε j with hs
  have hsum : ∑ j ∈ Λ, virS_Qd ω Λ z j * a j = s * Q := by
    rw [hs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [ha, hz, virS_z]
    linear_combination (PowerSeries.X * PowerSeries.C (τ j) * ε j) * heq j hj
  rw [hsum] at hexp
  set E := virS_Q ω Λ (virS_z τ u') - Q - s * Q with hE
  have hQ1 : PowerSeries.constantCoeff Q = 1 := by
    rw [hQ, hz, virS_aux_leg_constantCoeff_Q, hω0]
  obtain ⟨w, hw⟩ := (PowerSeries.isUnit_iff_constantCoeff.2
    (by rw [hQ1]; exact isUnit_one)).exists_right_inv
  set g := s + E * w with hg
  have hQ' : virS_Q ω Λ (virS_z τ u') = Q * (1 + g) := by
    rw [hg]
    linear_combination (-E) * hw - hE
  have hgX : (PowerSeries.X : PowerSeries R) ^ (n + 1) ∣ g := by
    refine dvd_add (Finset.dvd_sum fun j hj ↦ ?_) (dvd_mul_of_dvd_left
      ((pow_dvd_pow _ (by omega)).trans hexp) _)
    rw [pow_succ']
    exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_refl _) _) (hεX j hj)
  have hg1 : PowerSeries.constantCoeff (1 + g) = 1 := by
    rw [map_add, map_one, virS_aux_leg_constantCoeff_of_dvd (by omega) hgX, add_zero]
  have hlogQ : PowerSeries.logOf (virS_Q ω Λ (virS_z τ u')) - PowerSeries.logOf Q =
      s + E * w + (PowerSeries.logOf (1 + g) - g) := by
    rw [hQ', virS_aux_leg_logOf_mul hQ1 hg1, hg]
    ring
  -- assembling
  have hdiff : virS_Fat ω τ Λ u' - virS_F ω τ Λ =
      ∑ i ∈ Λ, PowerSeries.X * PowerSeries.C (τ i) * r i - E * w -
        (PowerSeries.logOf (1 + g) - g) := by
    have e1 : virS_Fat ω τ Λ u' - virS_F ω τ Λ =
        ∑ i ∈ Λ, PowerSeries.X * PowerSeries.C (τ i) *
          (PowerSeries.logOf (u' i) - PowerSeries.logOf (u i)) -
        (PowerSeries.logOf (virS_Q ω Λ (virS_z τ u')) - PowerSeries.logOf Q) := by
      simp only [virS_F, virS_Fat, hQ, hz, hu, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e1, hlogQ, hs]
    simp only [hlogu, mul_add, Finset.sum_add_distrib]
    ring
  rw [hdiff]
  refine dvd_sub (dvd_sub (Finset.dvd_sum fun i hi ↦ ?_) ?_) ?_
  · rw [pow_succ']
    exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_refl _) _)
      (virS_aux_leg_logOf_one_add hn (hεX i hi))
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans hexp) _
  · exact (pow_dvd_pow _ (by omega)).trans (virS_aux_leg_logOf_one_add (by omega) hgX)

/-- **L1.s, stationarity (certifies the kernel's activity truncation).** If `u'` agrees with
the activities below `ρ^D` (`z'_i` correct through `ρ^D`), the functional agrees with `F_Λ`
through `ρ^{2D}`: the error is quadratic in `log u' - log u` and the Hessian
(`-` the occupation covariance) is `O(ρ)`. The kernel uses `D = ⌊(N+1)/2⌋`, `2D ≥ N`. -/
theorem virS_Fat_stationary (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (τ : W → R) (Λ : Finset W) (D : ℕ) (u' : W → PowerSeries R)
    (h0 : ∀ i, PowerSeries.constantCoeff (u' i) = 1)
    (hD : ∀ i ∈ Λ, ∀ j < D, PowerSeries.coeff j (u' i) =
      PowerSeries.coeff j (virS_act ω τ Λ i)) :
    ∀ k ≤ 2 * D, PowerSeries.coeff k (virS_Fat ω τ Λ u') =
      PowerSeries.coeff k (virS_F ω τ Λ) := by
  intro k hk
  have hD' : ∀ i ∈ Λ, (PowerSeries.X : PowerSeries R) ^ max D 1 ∣
      u' i - virS_act ω τ Λ i := by
    intro i hi
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, sub_eq_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h0,
        (virS_act_spec ω hω0 hω1 τ Λ).1]
    · exact hD i hi j (by omega)
  have h := virS_aux_leg_Fat_dvd ω hω0 hω1 τ Λ (le_max_right D 1) u' h0 hD'
  have hk' := PowerSeries.X_pow_dvd_iff.1 h k (by omega)
  rwa [map_sub, sub_eq_zero] at hk'

/-- **L1.16, the envelope identity (formal Legendre transform).** At the solution the explicit
dependence on the activities drops out of `d/dρ`:
`F_Λ'(ρ) = Σ_{i ∈ Λ} τ_i (log u_i(ρ) - 1)`; so `e_1 = -Σ τ_i` and
`k e_k = [ρ^{k-1}] Σ_i τ_i log u_i` for `k ≥ 2`. -/
theorem virS_F_derivative (ω : Finset W → R) (hω0 : ω ∅ = 1) (hω1 : ∀ i, ω {i} = 1)
    (τ : W → R) (Λ : Finset W) :
    PowerSeries.derivative (R := R) (virS_F ω τ Λ) =
      ∑ i ∈ Λ, PowerSeries.C (τ i) * (PowerSeries.logOf (virS_act ω τ Λ i) - 1) := by
  obtain ⟨hu0, -, heq⟩ := virS_act_spec ω hω0 hω1 τ Λ
  have hQ1 : PowerSeries.constantCoeff (virS_Q ω Λ (virS_z τ (virS_act ω τ Λ))) = 1 := by
    rw [virS_aux_leg_constantCoeff_Q, hω0]
  have hQu : IsUnit (virS_Q ω Λ (virS_z τ (virS_act ω τ Λ))) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hQ1]; exact isUnit_one)
  have hdQ : PowerSeries.derivative (R := R) (virS_Q ω Λ (virS_z τ (virS_act ω τ Λ))) =
      ∑ j ∈ Λ, (PowerSeries.C (τ j) + PowerSeries.X * PowerSeries.C (τ j) *
        PowerSeries.derivative (R := R) (PowerSeries.logOf (virS_act ω τ Λ j))) *
        virS_Q ω Λ (virS_z τ (virS_act ω τ Λ)) := by
    rw [virS_aux_leg_deriv_Q]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [virS_z, virS_aux_leg_deriv_XC, ← virS_aux_leg_logOf_deriv (hu0 j)]
    linear_combination (PowerSeries.C (τ j) + PowerSeries.X * PowerSeries.C (τ j) *
      PowerSeries.derivative (R := R) (PowerSeries.logOf (virS_act ω τ Λ j))) * heq j hj
  refine hQu.mul_left_injective ?_
  simp only
  rw [virS_F, virS_Fat, map_sub, map_sum, sub_mul, virS_aux_leg_logOf_deriv hQ1, hdQ,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [virS_aux_leg_deriv_XC]
  ring

end legendre

end

end Ising3D
