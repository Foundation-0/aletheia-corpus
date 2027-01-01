import Ising.PaperII.DifferentialAlgebra.Closure.Formal

set_option autoImplicit false

/-!
# Paper II, Appendix I: Theorems A and B, the cases of the paper (stage P2R)

Source: `appendices/I-differential-transcendence.tex`, l.472-511 (audit entries I.49, I.51), and the
conventions of l.341-384.

* `p2R_compFormal`: substitution of formal power series is a composition of germs in the sense
  of `p2R_Comp`.
* `p2R_dfinite_is_period`: every D-finite germ is a period over the torus of dimension zero;
  hence `𝒪 ⊆ 𝒢_DA` (`p2R_classO_subset_GDA`).
* `p2R_log_branch`: for `P ∈ A⟦ξ - c⟧` with constant term one, the formal logarithm of `P` is a
  branch of `log P`.
* `p2R_thmA_indeterminate`, `p2R_thmA_fixed`, `p2R_thmB_indeterminate`, `p2R_thmB_fixed`:
  Theorems A and B for `y` an indeterminate (`E' ⊇ k(y)`, for instance `E' ⊇ ℂ(y)`) and for a fixed
  complex `y₀` transcendental over `ℚ` (`E' = ℂ`), for both `𝓕` and `𝓑`, in `E'((ξ))`.
* `p2R_thmA_explicit`: Theorem A written out in the formal convention, without the general
  notions: `𝓕 ≠ A + Σ_ℓ c_ℓ [z^0] Λ_ℓ`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

universe u

attribute [-instance] HahnSeries.powerSeriesAlgebra

/-! ## Composition of formal germs -/

/-- The inclusion `E⟦ξ - c⟧ ⊆ E((ξ - c))` is injective. -/
theorem p2R_ofPS_injective (E : Type u) [Field E] (c : E) :
    Function.Injective (p2R_ofPS E c) :=
  HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := E)

/-- The formal power series among the Laurent series, identified with `E⟦X⟧`. -/
def p2R_ofPSEquiv (E : Type u) [Field E] (c : E) : E⟦X⟧ ≃ₐ[E] (p2R_ofPS E c).range :=
  AlgEquiv.ofInjective (p2R_ofPS E c) (p2R_ofPS_injective E c)

/-- The coordinate `ξ = c + X` among the power series in `X = ξ - c`. -/
theorem p2R_ofPS_x (E : Type u) [Field E] (c : E) :
    p2R_ofPS E c (PowerSeries.C c + PowerSeries.X) = (p2R_laurent E c).x := by
  have h1 : p2R_ofPS E c (PowerSeries.C c) = algebraMap E (p2R_laurent E c).K c := by
    rw [PowerSeries.C_eq_algebraMap]
    exact (p2R_ofPS E c).commutes c
  have h2 : p2R_ofPS E c PowerSeries.X = (HahnSeries.single 1 1 : HahnSeries ℤ E) :=
    HahnSeries.ofPowerSeries_X
  rw [map_add, h1, h2]
  rfl

/-- The composition homomorphism on power series: `α ↦ α(β)`. -/
def p2R_substHom (E : Type u) [Field E] (c₁ c₂ : E) (β : E⟦X⟧)
    (hβ : PowerSeries.constantCoeff β = 0) : (p2R_ofPS E c₁).range →ₐ[E] (p2R_laurent E c₂).K :=
  ((p2R_ofPS E c₂).comp (PowerSeries.substAlgHom
    (PowerSeries.HasSubst.of_constantCoeff_zero' hβ))).comp
      ((p2R_ofPSEquiv E c₁).symm : (p2R_ofPS E c₁).range →ₐ[E] E⟦X⟧)

/-- The value of the composition homomorphism. -/
theorem p2R_substHom_apply (E : Type u) [Field E] (c₁ c₂ : E) (β : E⟦X⟧)
    (hβ : PowerSeries.constantCoeff β = 0) (α : E⟦X⟧)
    (h : p2R_ofPS E c₁ α ∈ (p2R_ofPS E c₁).range) :
    p2R_substHom E c₁ c₂ β hβ ⟨p2R_ofPS E c₁ α, h⟩ =
      p2R_ofPS E c₂ (α.subst β : E⟦X⟧) := by
  have h1 : (p2R_ofPSEquiv E c₁).symm ⟨p2R_ofPS E c₁ α, h⟩ = α :=
    (p2R_ofPSEquiv E c₁).symm_apply_eq.mpr (Subtype.ext rfl)
  change p2R_ofPS E c₂ (PowerSeries.substAlgHom
    (PowerSeries.HasSubst.of_constantCoeff_zero' hβ) ((p2R_ofPSEquiv E c₁).symm
      ⟨p2R_ofPS E c₁ α, h⟩)) = _
  rw [h1, PowerSeries.coe_substAlgHom]

/-- **Composition of formal germs.** Let `b = c₁ + β(ξ - c₂)` with `β ∈ E⟦X⟧`, `β(0) = 0`: a germ at
the point `c₂` with value `c₁` there. For a germ `a(s) = α(s - c₁)`, `α ∈ E⟦X⟧`, at the point `c₁`
the composite `a(b(ξ))` is `α(β(ξ - c₂))`. This is a composition in the sense of `p2R_Comp`, with
the power series `α` as its domain. -/
def p2R_compFormal (E : Type u) [Field E] (c₁ c₂ : E) (β : E⟦X⟧)
    (hβ : PowerSeries.constantCoeff β = 0) :
    p2R_Comp (p2R_laurent E c₁) (p2R_laurent E c₂) where
  dom := (p2R_ofPS E c₁).range
  x_mem := ⟨_, p2R_ofPS_x E c₁⟩
  d_mem := by
    rintro _ ⟨α, rfl⟩
    exact ⟨PowerSeries.derivative α, p2R_ofPS_d E c₁ α⟩
  map := p2R_substHom E c₁ c₂ β hβ
  chain := by
    have hs : PowerSeries.HasSubst β := PowerSeries.HasSubst.of_constantCoeff_zero' hβ
    rintro ⟨a, ha⟩
    have hex : ∃ α, p2R_ofPS E c₁ α = a := ha
    obtain ⟨α, hα⟩ := hex
    have h1 : ∀ (f : E⟦X⟧) (g : (p2R_laurent E c₁).K) (hg : g ∈ (p2R_ofPS E c₁).range),
        p2R_ofPS E c₁ f = g →
          p2R_substHom E c₁ c₂ β hβ ⟨g, hg⟩ = p2R_ofPS E c₂ (f.subst β : E⟦X⟧) := by
      rintro f g hg rfl
      exact p2R_substHom_apply E c₁ c₂ β hβ f hg
    have hx : ((PowerSeries.C c₁ + PowerSeries.X : E⟦X⟧).subst β : E⟦X⟧) =
        PowerSeries.C c₁ + β := by
      rw [← PowerSeries.coe_substAlgHom hs, map_add, PowerSeries.C_eq_algebraMap, AlgHom.commutes,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs]
    have hd : p2R_ofPS E c₁ (PowerSeries.derivative α) = (p2R_laurent E c₁).d a := by
      rw [p2R_ofPS_d, hα]
    have hda : (p2R_laurent E c₁).d a ∈ (p2R_ofPS E c₁).range := ⟨_, hd⟩
    have hxa : (p2R_laurent E c₁).x ∈ (p2R_ofPS E c₁).range := ⟨_, p2R_ofPS_x E c₁⟩
    change (p2R_laurent E c₂).d (p2R_substHom E c₁ c₂ β hβ ⟨a, ha⟩) =
      p2R_substHom E c₁ c₂ β hβ ⟨(p2R_laurent E c₁).d a, hda⟩ *
        (p2R_laurent E c₂).d (p2R_substHom E c₁ c₂ β hβ ⟨(p2R_laurent E c₁).x, hxa⟩)
    rw [h1 α a ha hα, h1 _ _ hda hd, h1 _ _ hxa (p2R_ofPS_x E c₁), ← p2R_ofPS_d, ← p2R_ofPS_d,
      ← map_mul, hx, map_add, PowerSeries.derivative_C, zero_add, PowerSeries.derivative_subst hs]

/-- The formula for the composition of formal germs: `a = α(s - c₁)` goes to `α(β(ξ - c₂))`. -/
theorem p2R_compFormal_map (E : Type u) [Field E] (c₁ c₂ : E) (β : E⟦X⟧)
    (hβ : PowerSeries.constantCoeff β = 0) (α : E⟦X⟧) :
    (p2R_compFormal E c₁ c₂ β hβ).map ⟨p2R_ofPS E c₁ α, α, rfl⟩ =
      p2R_ofPS E c₂ (α.subst β : E⟦X⟧) :=
  p2R_substHom_apply E c₁ c₂ β hβ α ⟨α, rfl⟩

/-! ## D-finite germs are periods -/

/-- The torus of dimension zero: the integrands are the germs themselves. -/
def p2R_pointInt {E : Type u} [Field E] (𝒦 : p2R_GermField E) : p2R_TorusInt 𝒦 0 where
  H := 𝒦.K
  v := fun _ ↦ 𝒦.x
  D := fun _ ↦ 𝒦.d
  D_v := by
    rintro (_ | i) (_ | j)
    · simpa using 𝒦.d_x
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
  D_comm := fun _ _ _ ↦ rfl
  isUnit_z := fun j ↦ j.elim0
  res := LinearMap.id
  res_xi := fun _ ↦ rfl
  res_dxi := fun _ ↦ rfl
  res_dz := fun j ↦ j.elim0

/-- A D-finite germ, viewed as an integrand that does not depend on the angular variables, is
jointly D-finite. -/
theorem p2R_jointDFin_of_germ {E : Type u} [Field E] {𝒦 : p2R_GermField E} {m : ℕ}
    (S : p2R_TorusInt 𝒦 m) (e : 𝒦.K →ₐ[E] S.H) (hx : e 𝒦.x = S.v none)
    (hd : ∀ f, S.D none (e f) = e (𝒦.d f)) (hz : ∀ j f, S.D (some j) (e f) = 0) {A : 𝒦.K}
    (hA : p2R_DFinx 𝒦 A) : p2R_JointDFin S (e A) := by
  classical
  obtain ⟨V, hV, hVs, hAV⟩ := (p2R_DFin_iff_stable (p2R_rat_stable 𝒦) A).mp hA
  obtain ⟨T, hT⟩ := hV
  let φ : 𝒦.K →ₐ[E] FractionRing S.H := (p2R_fr S).comp e
  have hrat : ∀ r ∈ p2R_rat 𝒦, φ r ∈ p2R_angRat S := by
    intro r hr
    have h1 : p2R_rat 𝒦 ≤ (p2R_angRat S).comap φ := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro x rfl
      change p2R_fr S (e 𝒦.x) ∈ p2R_angRat S
      rw [hx]
      exact IntermediateField.subset_adjoin E _ ⟨none, rfl⟩
    exact h1 hr
  have hmap : ∀ v ∈ Submodule.span (p2R_rat 𝒦) (T : Set 𝒦.K),
      φ v ∈ Submodule.span (p2R_angRat S) (φ '' T) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      have h2 : φ (r • x) = (⟨_, hrat r r.2⟩ : p2R_angRat S) • φ x := map_mul φ (r : 𝒦.K) x
      rw [h2]
      exact Submodule.smul_mem _ _ hx
  have hle : Submodule.span (p2R_angRat S)
      (Set.range fun a ↦ algebraMap S.H (FractionRing S.H) (p2R_mixed S a (e A))) ≤
        Submodule.span (p2R_angRat S) (φ '' T) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    have h3 : p2R_mixed S a (e A) ∈ {h | ∃ v ∈ V, e v = h} := by
      refine p2R_mixed_mem S _ ?_ a ⟨A, hAV, rfl⟩
      rintro (_ | j) _ ⟨v, hv, rfl⟩
      · exact ⟨_, hVs v hv, (hd v).symm⟩
      · exact ⟨0, V.zero_mem, by rw [map_zero, hz]⟩
    obtain ⟨v, hv, hva⟩ := h3
    rw [← hT] at hv
    dsimp only
    rw [← hva]
    exact hmap v hv
  have hfin : FiniteDimensional (p2R_angRat S) (Submodule.span (p2R_angRat S) (φ '' T)) :=
    FiniteDimensional.span_of_finite _ (T.finite_toSet.image _)
  exact Submodule.finiteDimensional_of_le hle

/-- Every D-finite germ is a period (over the torus of dimension zero). -/
theorem p2R_dfinite_is_period {E : Type u} [Field E] (𝒦 : p2R_GermField E) {A : 𝒦.K}
    (hA : p2R_DFinx 𝒦 A) : A ∈ p2R_periods 𝒦 := by
  let e : 𝒦.K →ₐ[E] (p2R_pointInt 𝒦).H := AlgHom.id E 𝒦.K
  refine ⟨0, p2R_pointInt 𝒦, e A,
    p2R_jointDFin_of_germ (p2R_pointInt 𝒦) e rfl (fun _ ↦ rfl) (fun j ↦ j.elim0) hA, ?_⟩
  exact ((congrArg (fun t : 𝒦.K ↦ A * t) (Finset.prod_of_isEmpty _)).trans (mul_one A)).symm

/-- The classical class is contained in the generalized one: `𝒪 ⊆ 𝒢_DA`. -/
theorem p2R_classO_subset_GDA {E : Type u} [Field E] [CharZero E] (𝒦 : p2R_GermField E) {G : 𝒦.K}
    (hG : G ∈ p2R_classO 𝒦) : p2R_GDA 𝒦 G := by
  classical
  obtain ⟨A, N, c, m, S, P, Λ, hA, hlog, rfl⟩ := hG
  refine p2R_GDA.add (p2R_GDA.period (p2R_dfinite_is_period 𝒦 hA)) ?_
  have hterm : ∀ l, p2R_GDA 𝒦 (c l • p2R_mean (S l) (Λ l)) := by
    intro l
    rw [Algebra.smul_def]
    refine p2R_GDA.mul (p2R_GDA.rat ((p2R_rat 𝒦).algebraMap_mem (c l))) ?_
    exact p2R_GDA.period (p2R_dfinite_is_period 𝒦
      (p2R_log_mean_dfinite (S l) (Λ l) (P l) (hlog l).1 (hlog l).2))
  have hsum : ∀ s : Finset (Fin N), p2R_GDA 𝒦 (∑ l ∈ s, c l • p2R_mean (S l) (Λ l)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact p2R_GDA.rat (p2R_rat 𝒦).zero_mem
    | insert a s has ih =>
      rw [Finset.sum_insert has]
      exact p2R_GDA.add (hterm a) ih
  exact hsum _

/-! ## Branches of logarithms -/

/-- A derivation of the coefficients of a power series. -/
theorem p2R_coeffDer_ofPowerSeries {E R : Type*} [Field E] [CommRing R] [Algebra E R]
    (d : Derivation E R R) (f : R⟦X⟧) :
    p2R_coeffDer d (HahnSeries.ofPowerSeries ℤ R f) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n ↦ d (PowerSeries.coeff n f)) := by
  ext n
  rw [p2R_coeffDer_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  by_cases hn : n < 0
  · simp only [hn, ↓reduceIte, map_zero]
  · simp only [hn, ↓reduceIte, PowerSeries.coeff_mk]

/-- A power series `W` over a `ℚ`-algebra with `W' = L W` and `W(0) = 0` is zero. -/
theorem p2R_linear_ode_zero {R : Type*} [CommRing R] [Algebra ℚ R] (W L : R⟦X⟧)
    (h : PowerSeries.derivative W = L * W) (h0 : PowerSeries.constantCoeff W = 0) : W = 0 := by
  have hcoeff : ∀ n, ∀ k ≤ n, PowerSeries.coeff k W = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rw [Nat.le_zero.mp hk, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    | succ n ih =>
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact ih k (Nat.lt_succ_iff.mp hlt)
      · have h1 := congrArg (PowerSeries.coeff n) h
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, Finset.sum_eq_zero] at h1
        · have h2 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by
            rw [map_add, map_natCast, map_one]
          have h3 : algebraMap ℚ R ((n : ℚ) + 1) * algebraMap ℚ R ((n : ℚ) + 1)⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ (by positivity), map_one]
          calc PowerSeries.coeff (n + 1) W
              = PowerSeries.coeff (n + 1) W * ((n : R) + 1) *
                  algebraMap ℚ R ((n : ℚ) + 1)⁻¹ := by rw [mul_assoc, h2, h3, mul_one]
            _ = 0 := by rw [h1, zero_mul]
        · intro x hx
          rw [ih x.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega), mul_zero]
  ext n
  rw [hcoeff n n le_rfl, map_zero]

/-- **The formal logarithm is a branch of the logarithm.** In the coefficientwise convention over
an angular ring `A` let `P ∈ A⟦ξ - c⟧` have constant term one. Then `Λ = log P = Σ_k (-1)^{k+1}
(P-1)^k / k` satisfies `P ∂_v Λ = ∂_v P` for `v = ξ` and for each angular variable. -/
theorem p2R_log_branch {E : Type u} [Field E] {m : ℕ} (A : p2R_Ang E m) [Algebra ℚ A.R] (c : E)
    (P : A.R⟦X⟧) (hP : PowerSeries.constantCoeff P = 1) :
    p2R_IsLog (p2R_angInt A c) (HahnSeries.ofPowerSeries ℤ A.R (PowerSeries.logOf P))
      (HahnSeries.ofPowerSeries ℤ A.R P) := by
  have hlog := p2C_logOf_deriv hP
  set L : A.R⟦X⟧ := PowerSeries.logOf P with hL
  constructor
  · intro h0
    have h1 : P = 0 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := A.R) (by
      rw [map_zero]
      exact h0)
    rw [h1, map_zero] at hP
    exact zero_ne_one hP
  · rintro (_ | j)
    · change HahnSeries.ofPowerSeries ℤ A.R P *
        p2R_lsD E A.R (HahnSeries.ofPowerSeries ℤ A.R L) =
          p2R_lsD E A.R (HahnSeries.ofPowerSeries ℤ A.R P)
      rw [p2R_lsD_ofPowerSeries, p2R_lsD_ofPowerSeries, ← map_mul, mul_comm, hlog]
    · change HahnSeries.ofPowerSeries ℤ A.R P *
        p2R_coeffDer (A.dz j) (HahnSeries.ofPowerSeries ℤ A.R L) =
          p2R_coeffDer (A.dz j) (HahnSeries.ofPowerSeries ℤ A.R P)
      set D := p2R_coeffDer (Γ := ℤ) (A.dz j) with hD
      set ι := HahnSeries.ofPowerSeries ℤ A.R with hι
      have hinj : Function.Injective ι := HahnSeries.ofPowerSeries_injective
      set DL : A.R⟦X⟧ := PowerSeries.mk fun n ↦ A.dz j (PowerSeries.coeff n L) with hDL
      set DP : A.R⟦X⟧ := PowerSeries.mk fun n ↦ A.dz j (PowerSeries.coeff n P) with hDP
      have e1 : D (ι L) = ι DL := p2R_coeffDer_ofPowerSeries _ _
      have e2 : D (ι P) = ι DP := p2R_coeffDer_ofPowerSeries _ _
      have hcomm : ∀ f : A.R⟦X⟧, D (ι (PowerSeries.derivative f)) =
          p2R_lsD E A.R (D (ι f)) := by
        intro f
        rw [← p2R_lsD_ofPowerSeries (E := E)]
        exact ((p2R_angInt A c).D_comm none (some j) (ι f)).symm
      -- the defect `W = P ∂L - ∂P` satisfies `W' = L' W`, `W(0) = 0`
      have hode : PowerSeries.derivative (P * DL - DP) =
          PowerSeries.derivative L * (P * DL - DP) := by
        apply hinj
        have h1 : D (ι (PowerSeries.derivative L * P)) = D (ι (PowerSeries.derivative P)) := by
          rw [hlog]
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcomm, hcomm, e1, e2,
          p2R_lsD_ofPowerSeries, p2R_lsD_ofPowerSeries] at h1
        have h2 := congrArg ι hlog
        rw [map_mul] at h2
        rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        simp only [map_sub, map_add, map_mul]
        linear_combination h1 - ι DL * h2
      have hzero : PowerSeries.constantCoeff (P * DL - DP) = 0 := by
        have h3 : PowerSeries.constantCoeff DL = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hDL, PowerSeries.coeff_mk,
            PowerSeries.coeff_zero_eq_constantCoeff_apply, hL, PowerSeries.constantCoeff_logOf hP,
            map_zero]
        have h4 : PowerSeries.constantCoeff DP = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hDP, PowerSeries.coeff_mk,
            PowerSeries.coeff_zero_eq_constantCoeff_apply, hP, Derivation.map_one_eq_zero]
        rw [map_sub, map_mul, h3, h4, mul_zero, sub_zero]
      have h5 := sub_eq_zero.mp (p2R_linear_ode_zero _ _ hode hzero)
      rw [e1, e2, ← map_mul, h5]

/-! ## Theorems A and B: the cases of the paper -/

/-- A formal series that is not differentially algebraic lies in none of the classes, in every
field of germs into which the formal series embed. -/
theorem p2R_excluded {E : Type u} [Field E] [CharZero E] {𝒦 : p2R_GermField E}
    (ι : p2R_Expansion 𝒦) (G : E⟦X⟧) (h : ¬ p2Q_DAlg G) :
    ι.map G ∉ p2R_classO 𝒦 ∧ ι.map G ∉ p2R_classGH 𝒦 ∧ ¬ p2R_GDA 𝒦 (ι.map G) :=
  ⟨fun h0 ↦ h (p2R_DAlg_of_expansion ι _ (p2R_DA_of_DFin (p2R_classO_dfinite 𝒦 h0))),
    fun h0 ↦ h (p2R_DAlg_of_expansion ι _ (p2R_DA_of_DFin (p2R_classGH_dfinite 𝒦 h0))),
    fun h0 ↦ h (p2R_DAlg_of_expansion ι _ (p2R_GDA_da h0))⟩

/-- A formal power series in `ξ` as an element of the field of germs `E((ξ))`. -/
def p2R_ser {E : Type u} [Field E] (G : E⟦X⟧) : (p2R_laurent E 0).K :=
  (p2R_laurentExpansion E).map G

/-- **Theorem A, `y` an indeterminate** (audit I.49; thm:A, l.472-477). Let `k` be a field of
characteristic zero (`k = ℂ` in the paper) and `E' ⊇ k(y)` any extension field, whose elements are
constants for `∂_ξ`. Then neither `𝓕(ξ, y)` nor `𝓑(ξ, y)`, as formal series in `ξ` over `E'`,
belongs to the class `𝒪` of `E'((ξ))`. -/
theorem p2R_thmA_indeterminate (k : Type*) [Field k] [CharZero k] (E' : Type u) [Field E']
    [Algebra (RatFunc k) E'] :
    p2R_ser (PowerSeries.map (algebraMap (RatFunc k) E') (p2Q_calF (RatFunc k) RatFunc.X)) ∉
        p2R_classO (p2R_laurent E' 0) ∧
      p2R_ser (PowerSeries.map (algebraMap (RatFunc k) E') (p2Q_calB (RatFunc k) RatFunc.X)) ∉
        p2R_classO (p2R_laurent E' 0) := by
  have hE : CharZero E' := charZero_of_injective_algebraMap (algebraMap (RatFunc k) E').injective
  have h := p2Q_fieldext k E'
  rw [p2Q_DAlgField_iff, p2Q_DAlgField_iff] at h
  exact ⟨(p2R_excluded (p2R_laurentExpansion E') _ h.1).1,
    (p2R_excluded (p2R_laurentExpansion E') _ h.2).1⟩

/-- **Theorem A, `y = y₀` fixed and transcendental over `ℚ`** (audit I.49; thm:A): with `E' = ℂ`,
neither `𝓕(ξ, y₀)` nor `𝓑(ξ, y₀)` belongs to the class `𝒪` of `ℂ((ξ))`. -/
theorem p2R_thmA_fixed (y₀ : ℂ) (hy : Transcendental ℚ y₀) :
    p2R_ser (p2Q_calF ℂ y₀) ∉ p2R_classO (p2R_laurent ℂ 0) ∧
      p2R_ser (p2Q_calB ℂ y₀) ∉ p2R_classO (p2R_laurent ℂ 0) :=
  p2R_thmA y₀ hy (p2R_laurent ℂ 0) (p2R_laurentExpansion ℂ)

/-- **Theorem B, `y` an indeterminate** (audit I.51; thm:B, l.492-497): in the situation of
`p2R_thmA_indeterminate`, neither `𝓕` nor `𝓑` belongs to `𝒢_H`, and neither belongs to `𝒢_DA`. -/
theorem p2R_thmB_indeterminate (k : Type*) [Field k] [CharZero k] (E' : Type u) [Field E']
    [Algebra (RatFunc k) E'] :
    (p2R_ser (PowerSeries.map (algebraMap (RatFunc k) E') (p2Q_calF (RatFunc k) RatFunc.X)) ∉
        p2R_classGH (p2R_laurent E' 0) ∧
      ¬ p2R_GDA (p2R_laurent E' 0)
        (p2R_ser (PowerSeries.map (algebraMap (RatFunc k) E') (p2Q_calF (RatFunc k) RatFunc.X)))) ∧
    (p2R_ser (PowerSeries.map (algebraMap (RatFunc k) E') (p2Q_calB (RatFunc k) RatFunc.X)) ∉
        p2R_classGH (p2R_laurent E' 0) ∧
      ¬ p2R_GDA (p2R_laurent E' 0)
        (p2R_ser (PowerSeries.map (algebraMap (RatFunc k) E')
          (p2Q_calB (RatFunc k) RatFunc.X)))) := by
  have hE : CharZero E' := charZero_of_injective_algebraMap (algebraMap (RatFunc k) E').injective
  have h := p2Q_fieldext k E'
  rw [p2Q_DAlgField_iff, p2Q_DAlgField_iff] at h
  exact ⟨(p2R_excluded (p2R_laurentExpansion E') _ h.1).2,
    (p2R_excluded (p2R_laurentExpansion E') _ h.2).2⟩

/-- **Theorem B, `y = y₀` fixed and transcendental over `ℚ`** (audit I.51; thm:B): with `E' = ℂ`,
neither `𝓕(ξ, y₀)` nor `𝓑(ξ, y₀)` belongs to `𝒢_H`, and neither belongs to `𝒢_DA`. -/
theorem p2R_thmB_fixed (y₀ : ℂ) (hy : Transcendental ℚ y₀) :
    (p2R_ser (p2Q_calF ℂ y₀) ∉ p2R_classGH (p2R_laurent ℂ 0) ∧
      ¬ p2R_GDA (p2R_laurent ℂ 0) (p2R_ser (p2Q_calF ℂ y₀))) ∧
    (p2R_ser (p2Q_calB ℂ y₀) ∉ p2R_classGH (p2R_laurent ℂ 0) ∧
      ¬ p2R_GDA (p2R_laurent ℂ 0) (p2R_ser (p2Q_calB ℂ y₀))) :=
  p2R_thmB y₀ hy (p2R_laurent ℂ 0) (p2R_laurentExpansion ℂ)

/-! ## Theorem A written out in the formal convention -/

/-- The constant term in the angular variables, coefficientwise in `ξ`. -/
def p2R_CT (E : Type u) [Field E] (m : ℕ) :
    HahnSeries ℤ (HahnSeries (Lex (Fin m → ℤ)) E) →ₗ[E] HahnSeries ℤ E :=
  p2R_coeffMap
    { toFun := fun f ↦ f.coeff 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The normalized angular integral of the formal convention is the constant term. -/
theorem p2R_formal_mean_eq_CT {E : Type u} [Field E] {m : ℕ} (c : E)
    (f : HahnSeries ℤ (HahnSeries (Lex (Fin m → ℤ)) E)) :
    (p2R_mean (p2R_formalInt E m c) (p2R_toFormal c f) : HahnSeries ℤ E) = p2R_CT E m f := by
  exact HahnSeries.ext (funext fun n ↦ p2R_formal_mean_coeff c f n)

/-- **Theorem A, written out in the formal convention.** Let `E` be a field containing `ℚ` and
`y₀ ∈ E` transcendental over `ℚ`. Let `A ∈ E((ξ))` satisfy a nontrivial linear differential equation
with coefficients `p_j ∈ E[ξ]`, let `c_1, …, c_N ∈ E`, and for each `ℓ` let
`P_ℓ ∈ E((z_1, …, z_{m_ℓ}))((ξ))` be algebraic over `E(ξ, z)` with a branch `Λ_ℓ` of `log P_ℓ` in
the same field. Then `𝓕(ξ, y₀)` and `𝓑(ξ, y₀)` are both different from `A + Σ_ℓ c_ℓ ⟨Λ_ℓ⟩`, where
`⟨Λ⟩ = p2R_CT Λ` is the constant term in `z`. -/
theorem p2R_thmA_explicit (E : Type u) [Field E] [Algebra ℚ E] (y₀ : E)
    (hy : Transcendental ℚ y₀) (A : HahnSeries ℤ E) (r : ℕ) (p : Fin (r + 1) → E[X]) (hp : p ≠ 0)
    (hA : ∑ j, HahnSeries.ofPowerSeries ℤ E (p j : E⟦X⟧) * (⇑(p2R_lsD E E))^[j] A = 0)
    (N : ℕ) (c : Fin N → E) (m : Fin N → ℕ)
    (P Λ : ∀ l, HahnSeries ℤ (HahnSeries (Lex (Fin (m l) → ℤ)) E))
    (hP : ∀ l, p2R_AlgFun (p2R_formalInt E (m l) 0) (p2R_toFormal 0 (P l)))
    (hΛ : ∀ l, p2R_IsLog (p2R_formalInt E (m l) 0) (p2R_toFormal 0 (Λ l)) (p2R_toFormal 0 (P l))) :
    HahnSeries.ofPowerSeries ℤ E (p2Q_calF E y₀) ≠ A + ∑ l, c l • p2R_CT E (m l) (Λ l) ∧
      HahnSeries.ofPowerSeries ℤ E (p2Q_calB E y₀) ≠ A + ∑ l, c l • p2R_CT E (m l) (Λ l) := by
  have hE : CharZero E := algebraRat.charZero E
  have hx : ∀ q : E[X], Polynomial.aeval (p2R_laurent E 0).x q =
      p2R_ofPS E 0 (q : E⟦X⟧) := by
    intro q
    have h1 : (p2R_laurent E 0).x = p2R_ofPS E 0 PowerSeries.X :=
      ((p2R_laurentExpansion E).map_X).symm
    rw [h1, Polynomial.aeval_algHom_apply, p2C_aeval_X_series]
  have hmem : (A + ∑ l, c l • p2R_CT E (m l) (Λ l) : HahnSeries ℤ E) ∈
      p2R_classO (p2R_laurent E 0) := by
    refine ⟨A, N, c, m, fun l ↦ p2R_formalInt E (m l) 0, fun l ↦ p2R_toFormal 0 (P l),
      fun l ↦ p2R_toFormal 0 (Λ l), ?_, fun l ↦ ⟨hP l, hΛ l⟩, ?_⟩
    · refine (p2R_DFinx_iff_poly (𝒦 := p2R_laurent E 0) A).mpr ⟨r, p, hp, ?_⟩
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hA
      rw [hx]
      rfl
    · congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← p2R_formal_mean_eq_CT]
      rfl
  have h := p2R_thmA y₀ hy (p2R_laurent E 0) (p2R_laurentExpansion E)
  constructor
  · intro h0
    refine h.1 ?_
    change (HahnSeries.ofPowerSeries ℤ E (p2Q_calF E y₀) : HahnSeries ℤ E) ∈
      p2R_classO (p2R_laurent E 0)
    rw [h0]
    exact hmem
  · intro h0
    refine h.2 ?_
    change (HahnSeries.ofPowerSeries ℤ E (p2Q_calB E y₀) : HahnSeries ℤ E) ∈
      p2R_classO (p2R_laurent E 0)
    rw [h0]
    exact hmem

end

end Ising3D
