import Ising.Shared.Strips.Bonds.BondEigen

/-!
# The equal-transverse specialisation of series in the bond variables

For a finite bond set `𝔅`, `bondTrans 𝔅 f` is the series obtained from `f ∈ ℚ(q)⟦w⟧` by putting
`w_b = Y` for `b ∈ 𝔅` and `w_b = 0` for `b ∉ 𝔅`: the coefficient of `Y^N` is the finite sum of
the coefficients of `f` at the exponents supported in `𝔅` of total degree `N`. It is a ring
homomorphism `bondTransHom 𝔅 : ℚ(q)⟦w⟧ →+* ℚ(q)⟦Y⟧` (defined coefficientwise; no topology and
no `HasSubst`).
-/

open Finset

namespace Ising3D

/-- The specialisation `w_b = Y` (`b ∈ 𝔅`), `w_b = 0` (`b ∉ 𝔅`) of a series in the bond
variables: the coefficient of `Y^N` is the sum of the coefficients at the exponents supported
in `𝔅` of total degree `N`. -/
noncomputable def bondTrans (𝔅 : Finset Bond) (f : BondSeries) : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun N ↦ ∑ μ ∈ 𝔅.finsuppAntidiag N, MvPowerSeries.coeff μ f

/-- The coefficients of `bondTrans`. -/
theorem coeff_bondTrans (𝔅 : Finset Bond) (f : BondSeries) (N : ℕ) :
    PowerSeries.coeff N (bondTrans 𝔅 f) =
      ∑ μ ∈ 𝔅.finsuppAntidiag N, MvPowerSeries.coeff μ f := by
  rw [bondTrans, PowerSeries.coeff_mk]

/-- An exponent of `𝔅.finsuppAntidiag N` has total degree `N`. -/
theorem degree_eq_of_mem_finsuppAntidiag {𝔅 : Finset Bond} {N : ℕ} {μ : Bond →₀ ℕ}
    (h : μ ∈ 𝔅.finsuppAntidiag N) : μ.degree = N := by
  rw [Finset.mem_finsuppAntidiag] at h
  rw [Finsupp.degree_apply, ← h.1]
  exact Finset.sum_subset h.2 fun b _ hb ↦ Finsupp.notMem_support_iff.mp hb

/-- `bondTrans` maps `0` to `0`. -/
theorem bondTrans_zero (𝔅 : Finset Bond) : bondTrans 𝔅 0 = 0 := by
  ext N
  simp [coeff_bondTrans]

/-- `bondTrans` is additive. -/
theorem bondTrans_add (𝔅 : Finset Bond) (f g : BondSeries) :
    bondTrans 𝔅 (f + g) = bondTrans 𝔅 f + bondTrans 𝔅 g := by
  ext N
  simp [coeff_bondTrans, Finset.sum_add_distrib]

/-- `bondTrans` maps `1` to `1`. -/
theorem bondTrans_one (𝔅 : Finset Bond) : bondTrans 𝔅 1 = 1 := by
  classical
  ext N
  rw [coeff_bondTrans, PowerSeries.coeff_one]
  simp only [MvPowerSeries.coeff_one]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_finsuppAntidiag, eq_comm]

/-- `bondTrans` is multiplicative: an exponent supported in `𝔅` of degree `N` splits into two
exponents supported in `𝔅` of degrees `N₁ + N₂ = N`. -/
theorem bondTrans_mul (𝔅 : Finset Bond) (f g : BondSeries) :
    bondTrans 𝔅 (f * g) = bondTrans 𝔅 f * bondTrans 𝔅 g := by
  classical
  ext1 N
  rw [coeff_bondTrans, PowerSeries.coeff_mul]
  simp only [coeff_bondTrans, MvPowerSeries.coeff_mul, Finset.sum_mul_sum]
  have hR : ∀ q : ℕ × ℕ, ∑ α ∈ 𝔅.finsuppAntidiag q.1, ∑ β ∈ 𝔅.finsuppAntidiag q.2,
      MvPowerSeries.coeff α f * MvPowerSeries.coeff β g =
        ∑ x ∈ 𝔅.finsuppAntidiag q.1 ×ˢ 𝔅.finsuppAntidiag q.2,
          MvPowerSeries.coeff x.1 f * MvPowerSeries.coeff x.2 g :=
    fun q ↦ by rw [Finset.sum_product]
  simp only [hR]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  have hsum : ∀ α β : Bond →₀ ℕ, 𝔅.sum ⇑(α + β) = 𝔅.sum ⇑α + 𝔅.sum ⇑β := fun α β ↦ by
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  refine Finset.sum_nbij' (fun x ↦ ⟨(𝔅.sum ⇑x.2.1, 𝔅.sum ⇑x.2.2), x.2⟩)
    (fun y ↦ ⟨y.2.1 + y.2.2, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨μ, ⟨α, β⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product,
      Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_finsuppAntidiag] at hx ⊢
    obtain ⟨⟨hμN, hμB⟩, rfl⟩ := hx
    refine ⟨by rw [← hsum, hμN], ⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
    · exact (Finsupp.support_mono le_self_add).trans hμB
    · exact (Finsupp.support_mono le_add_self).trans hμB
  · rintro ⟨⟨N₁, N₂⟩, ⟨α, β⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_product,
      Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_finsuppAntidiag] at hy ⊢
    obtain ⟨hN, ⟨hα, hαB⟩, ⟨hβ, hβB⟩⟩ := hy
    refine ⟨⟨by rw [hsum, hα, hβ, hN], ?_⟩, trivial⟩
    exact Finsupp.support_add.trans (Finset.union_subset hαB hβB)
  · rintro ⟨μ, ⟨α, β⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only [Sigma.mk.injEq]
    exact ⟨hx.2, HEq.rfl⟩
  · rintro ⟨⟨N₁, N₂⟩, ⟨α, β⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_finsuppAntidiag] at hy
    simp only [Sigma.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨hy.2.1.1, hy.2.2.1⟩, HEq.rfl⟩
  · rintro ⟨μ, ⟨α, β⟩⟩ _
    rfl

/-- The specialisation `w_b = Y` (`b ∈ 𝔅`), `w_b = 0` (`b ∉ 𝔅`) as a ring homomorphism. -/
noncomputable def bondTransHom (𝔅 : Finset Bond) : BondSeries →+* PowerSeries (RatFunc ℚ) where
  toFun := bondTrans 𝔅
  map_one' := bondTrans_one 𝔅
  map_mul' := bondTrans_mul 𝔅
  map_zero' := bondTrans_zero 𝔅
  map_add' := bondTrans_add 𝔅

/-- `bondTransHom` is `bondTrans`. -/
theorem bondTransHom_apply (𝔅 : Finset Bond) (f : BondSeries) :
    bondTransHom 𝔅 f = bondTrans 𝔅 f := rfl

/-- The coefficients of `bondTransHom`. -/
theorem coeff_bondTransHom (𝔅 : Finset Bond) (f : BondSeries) (N : ℕ) :
    PowerSeries.coeff N (bondTransHom 𝔅 f) =
      ∑ μ ∈ 𝔅.finsuppAntidiag N, MvPowerSeries.coeff μ f :=
  coeff_bondTrans 𝔅 f N

/-- The constant coefficient is preserved. -/
theorem constantCoeff_bondTransHom (𝔅 : Finset Bond) (f : BondSeries) :
    PowerSeries.constantCoeff (bondTransHom 𝔅 f) = MvPowerSeries.constantCoeff f := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bondTransHom]
  have h0 : 𝔅.finsuppAntidiag 0 = {0} := by
    ext μ
    simp
  rw [h0, Finset.sum_singleton, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Constants are preserved. -/
theorem bondTransHom_C (𝔅 : Finset Bond) (c : RatFunc ℚ) :
    bondTransHom 𝔅 (MvPowerSeries.C c) = PowerSeries.C c := by
  classical
  ext N
  rw [coeff_bondTransHom, PowerSeries.coeff_C]
  simp only [MvPowerSeries.coeff_C]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_finsuppAntidiag, eq_comm]

/-- The variable of a bond of `𝔅` goes to `Y`. -/
theorem bondTransHom_X {𝔅 : Finset Bond} {b : Bond} (hb : b ∈ 𝔅) :
    bondTransHom 𝔅 (MvPowerSeries.X b) = PowerSeries.X := by
  classical
  have h1 : 𝔅.sum ⇑(Finsupp.single b 1) = 1 := by
    simp [Finsupp.single_apply, hb]
  ext N
  rw [coeff_bondTransHom, PowerSeries.coeff_X]
  simp only [MvPowerSeries.coeff_X]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_finsuppAntidiag, hb, h1, eq_comm]

/-- The monomial of a sub-bond-set `B ⊆ 𝔅` goes to `Y^{|B|}`. -/
theorem bondTransHom_bondMonomial {𝔅 B : Finset Bond} (hB : B ⊆ 𝔅) :
    bondTransHom 𝔅 (bondMonomial B) = PowerSeries.X ^ B.card := by
  rw [bondMonomial, map_prod, Finset.prod_congr rfl fun b hb ↦ bondTransHom_X (hB hb),
    Finset.prod_const]

end Ising3D
