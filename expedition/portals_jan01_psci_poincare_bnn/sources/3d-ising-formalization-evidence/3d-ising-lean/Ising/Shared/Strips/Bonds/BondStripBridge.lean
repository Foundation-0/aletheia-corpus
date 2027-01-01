import Ising.Shared.Strips.Bonds.BondFactor
import Ising.Shared.Strips.Bonds.BondTrans
import Ising.Shared.Strips.Slices.TransSeries

/-!
# The bridge from the per-bond strip eigenvalue to the three-variable strip ratio (B2)

Fix a cross-section `Ω = crossSection W W'` with its bond set `𝔅 = bonds Ω`. Under the
specialisation `q = x²`, `w_b = Y` for all `b ∈ 𝔅`, the per-bond eigenpair `(bondLam, bondXi)`
and the equal-transverse specialisation `y = z = Y` of the three-variable limit pair
`(stripRatio, stripEig)` satisfy the same eigen-equation in `ℚ⸨x⸩⟦Y⟧` with the same
normalisation, so they coincide (`powerSeries_eigen_unique`). The eigenvector of the per-bond
strip is extended by `0` to the odd subsets of `Ω`, which makes it a solution of the equation
over all subsets of `Ω`.

Consequences: the same identity for the logarithms (`bondLogT_eq_stripLogT`), and, back in the
variable `q`: the finite sum of the coefficients of `log λ` at the exponents of total degree `N`
supported in `𝔅` is a rational function of `q` whose expansion at `q = 0` is the even
contraction of the transverse slice of degree `N` of `log (stripRatio W W')`
(`coe_coeff_bondTrans_bondLogLam`).
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### The kernel in the transverse variable -/

/-- `Σ_{B ⊆ 𝔅, ∂B = D} Y^{|B|}`: the equal-transverse specialisation of the source polynomial
`τ_𝔅(D)`. -/
noncomputable def sourceTrans (K : Type*) [CommSemiring K] (𝔅 : Finset Bond) (D : Finset Site) :
    PowerSeries K :=
  ∑ B ∈ 𝔅.powerset.filter (fun B ↦ oddSites B = D), PowerSeries.X ^ B.card

/-- `sourceTrans` commutes with a change of coefficients. -/
theorem map_sourceTrans {K L : Type*} [CommSemiring K] [CommSemiring L] (φ : K →+* L)
    (𝔅 : Finset Bond) (D : Finset Site) :
    PowerSeries.map φ (sourceTrans K 𝔅 D) = sourceTrans L 𝔅 D := by
  simp only [sourceTrans, map_sum, map_pow, PowerSeries.map_X]

/-- At `Y = 0` only the empty bond set survives: the constant coefficient of `sourceTrans` is
`1` for `D = ∅` and `0` otherwise. -/
theorem constantCoeff_sourceTrans (K : Type*) [CommSemiring K] (𝔅 : Finset Bond)
    (D : Finset Site) :
    PowerSeries.constantCoeff (sourceTrans K 𝔅 D) = if D = ∅ then 1 else 0 := by
  classical
  rw [sourceTrans, map_sum]
  simp only [map_pow, PowerSeries.constantCoeff_X]
  by_cases hD : D = ∅
  · simp only [hD, ↓reduceIte]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro B _ hB
      exact zero_pow (Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hB))
    · intro h
      refine absurd ?_ h
      rw [Finset.mem_filter]
      exact ⟨Finset.empty_mem_powerset _, oddSites_empty⟩
  · simp only [hD, ↓reduceIte]
    refine Finset.sum_eq_zero fun B hB ↦ zero_pow (Finset.card_ne_zero.mpr ?_)
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact hD ((Finset.mem_filter.mp hB).2.symm.trans oddSites_empty)

/-- `sourceTrans` vanishes when `|D|` is odd (handshake lemma). -/
theorem sourceTrans_eq_zero_of_odd (K : Type*) [CommSemiring K] (𝔅 : Finset Bond)
    {D : Finset Site} (hD : Odd D.card) : sourceTrans K 𝔅 D = 0 := by
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  obtain ⟨-, hBD⟩ := Finset.mem_filter.mp hB
  exact absurd (hBD ▸ even_card_oddSites B) (Nat.not_even_iff_odd.mpr hD)

/-- The equal-transverse specialisation of the generating polynomial `Σ_B ∏_{b ∈ B} X_{b.2}` of
the sub-bond-sets of a set `𝔅` of transverse bonds with odd sites `D`. -/
theorem transHom_toSeries_sum_prod_X {𝔅 : Finset Bond} (h𝔅 : ∀ b ∈ 𝔅, b.2 ≠ 0)
    (D : Finset Site) :
    transHom (toSeries (∑ B ∈ 𝔅.powerset.filter (fun B ↦ oddSites B = D),
      ∏ b ∈ B, MvPolynomial.X b.2)) = sourceTrans ℚ⟦X⟧ 𝔅 D := by
  rw [toSeries_sum, map_sum, sourceTrans]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hB' : B ⊆ 𝔅 := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
  rw [toSeries_prod, map_prod, Finset.prod_congr rfl fun b hb ↦ by
    rw [toSeries_X, transHom_X_of_ne_zero (h𝔅 b (hB' hb))], Finset.prod_const]

/-- The equal-transverse specialisation of the three-variable source polynomial of the
cross-section. -/
theorem transHom_toSeries_sourcePoly (W W' : ℕ) (D : Finset Site) :
    transHom (toSeries (sourcePoly W W' D)) =
      sourceTrans ℚ⟦X⟧ (bonds (crossSection W W')) D :=
  transHom_toSeries_sum_prod_X (fun _ hb ↦ dir_ne_zero_of_mem_bonds_crossSection hb) D

/-- The equal-transverse specialisation of the per-bond source polynomial. -/
theorem bondTransHom_bondSource (𝔅 : Finset Bond) (D : Finset Site) :
    bondTransHom 𝔅 (bondSource 𝔅 D) = sourceTrans (RatFunc ℚ) 𝔅 D := by
  rw [bondSource, map_sum, sourceTrans]
  exact Finset.sum_congr rfl fun B hB ↦
    bondTransHom_bondMonomial (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)

/-- The transfer kernel in the variables `x` (Laurent variable) and `Y`:
`T(S, S') = τ(S' Δ S)(Y) x^{|S'|}`. -/
noncomputable def transKernelT (W W' : ℕ) (S S' : Finset Site) : PowerSeries ℚ⸨X⸩ :=
  sourceTrans ℚ⸨X⸩ (bonds (crossSection W W')) (symmDiff S' S) *
    PowerSeries.C ((HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ S'.card)

/-- At `Y = 0` the kernel is diagonal with entries `x^{|S|}`. -/
theorem constantCoeff_transKernelT (W W' : ℕ) (S S' : Finset Site) :
    PowerSeries.constantCoeff (transKernelT W W' S S') =
      if S = S' then (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ S'.card else 0 := by
  rw [transKernelT, map_mul, constantCoeff_sourceTrans, PowerSeries.constantCoeff_C]
  by_cases h : S = S'
  · subst h
    simp
  · have h' : symmDiff S' S ≠ ∅ := by
      rw [← Finset.bot_eq_empty, Ne, symmDiff_eq_bot]
      exact Ne.symm h
    simp [h, h']

/-! ### The two eigenpairs in `ℚ⸨x⸩⟦Y⟧` -/

/-- The limiting strip ratio at `y = z = Y`, with coefficients in `ℚ⸨x⸩`. -/
noncomputable def stripLamT (W W' : ℕ) : PowerSeries ℚ⸨X⸩ :=
  PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) (transHom (stripRatio W W'))

/-- The limiting strip vector at `y = z = Y`, with coefficients in `ℚ⸨x⸩`. -/
noncomputable def stripXiT (W W' : ℕ) (S : Finset Site) : PowerSeries ℚ⸨X⸩ :=
  PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) (transHom (stripEig W W' S))

/-- The per-bond eigenvalue of the cross-section at `w_b = Y`, `q = x²`. -/
noncomputable def bondLamT (W W' : ℕ) : PowerSeries ℚ⸨X⸩ :=
  PowerSeries.map ratSq (bondTransHom (bonds (crossSection W W'))
    (bondLam (crossSection W W') (bonds (crossSection W W'))))

/-- The per-bond eigenvector of the cross-section at `w_b = Y`, `q = x²`. -/
noncomputable def bondXiT (W W' : ℕ) (S : Finset Site) : PowerSeries ℚ⸨X⸩ :=
  PowerSeries.map ratSq (bondTransHom (bonds (crossSection W W'))
    (bondXi (crossSection W W') (bonds (crossSection W W')) S))

/-- The eigen-equation of the three-variable limit pair at `y = z = Y`. -/
theorem stripLamT_mul_stripXiT (W W' : ℕ) (S : Finset Site) :
    stripLamT W W' * stripXiT W W' S =
      ∑ S' ∈ (crossSection W W').powerset, transKernelT W W' S S' * stripXiT W W' S' := by
  have hk : ∀ S', PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)
      (transHom (toSeries (transferKernel W W' S S'))) = transKernelT W W' S S' := by
    intro S'
    rw [transferKernel, toSeries_mul, toSeries_pow, toSeries_X, map_mul, map_pow,
      transHom_toSeries_sourcePoly, transHom_X_zero, map_mul, map_pow, map_sourceTrans,
      PowerSeries.map_C, HahnSeries.ofPowerSeries_X, ← map_pow, transKernelT]
  rw [stripLamT, stripXiT, ← map_mul, ← map_mul, stripRatio_mul_stripEig, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  rw [map_mul, map_mul, hk, stripXiT]

/-- The eigen-equation of the per-bond pair of an arbitrary strip `(Ω, 𝔅)` at `w_b = Y`
(`b ∈ 𝔅`), `q = x²`, over *all* subsets of `Ω`: the eigenvector vanishes at the odd subsets, a
kernel entry between subsets of different parity vanishes, and `(x²)^{|S'|/2} = x^{|S'|}` for
even `S'`. -/
theorem ratSq_bondTrans_eigen (Ω : Finset Site) (𝔅 : Finset Bond) {S : Finset Site}
    (hS : S ∈ Ω.powerset) :
    PowerSeries.map ratSq (bondTransHom 𝔅 (bondLam Ω 𝔅)) *
        PowerSeries.map ratSq (bondTransHom 𝔅 (bondXi Ω 𝔅 S)) =
      ∑ S' ∈ Ω.powerset, sourceTrans ℚ⸨X⸩ 𝔅 (symmDiff S' S) *
          PowerSeries.C ((HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ S'.card) *
        PowerSeries.map ratSq (bondTransHom 𝔅 (bondXi Ω 𝔅 S')) := by
  have hx : ∀ k : ℕ, Even k → PowerSeries.map ratSq (bondTransHom 𝔅
      (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (k / 2)))) =
        PowerSeries.C ((HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ k) := by
    intro k hk
    rw [bondTransHom_C, PowerSeries.map_C, map_pow, ratSq_X, ← pow_mul,
      Nat.two_mul_div_two_of_even hk]
  rw [← map_mul, ← map_mul,
    ← sum_bondKernel_mul_bondXi_of_subset Ω 𝔅 (Finset.mem_powerset.mp hS), map_sum, map_sum,
    evenStates, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  by_cases he : Even S'.card
  · simp only [he, ↓reduceIte]
    rw [bondKernel, map_mul, map_mul, map_mul, map_mul, bondTransHom_bondSource,
      map_sourceTrans, hx _ he]
  · simp only [he, ↓reduceIte]
    rw [bondXi_of_odd Ω 𝔅 (Nat.not_even_iff_odd.mp he), map_zero, map_zero, mul_zero]

/-- The eigen-equation of the per-bond pair of the cross-section at `w_b = Y`, `q = x²`, over
all subsets of the cross-section. -/
theorem bondLamT_mul_bondXiT (W W' : ℕ) {S : Finset Site}
    (hS : S ∈ (crossSection W W').powerset) :
    bondLamT W W' * bondXiT W W' S =
      ∑ S' ∈ (crossSection W W').powerset, transKernelT W W' S S' * bondXiT W W' S' :=
  ratSq_bondTrans_eigen (crossSection W W') (bonds (crossSection W W')) hS

/-- `stripLamT = 1 + O(Y)`. -/
theorem constantCoeff_stripLamT (W W' : ℕ) :
    PowerSeries.constantCoeff (stripLamT W W') = 1 := by
  rw [stripLamT, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_transHom,
    slice_stripRatio_zero_zero, map_one]

/-- `stripXiT ∅ = 1`. -/
theorem stripXiT_empty (W W' : ℕ) : stripXiT W W' ∅ = 1 := by
  rw [stripXiT, stripEig_empty, map_one, map_one]

/-- `stripXiT S = O(Y)` for `S ≠ ∅`. -/
theorem constantCoeff_stripXiT (W W' : ℕ) {S : Finset Site} (hS : S ≠ ∅) :
    PowerSeries.constantCoeff (stripXiT W W' S) = 0 := by
  rw [stripXiT, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_transHom,
    slice_stripEig_zero_zero W W' S hS, map_zero]

/-- `bondLamT = 1 + O(Y)`. -/
theorem constantCoeff_bondLamT (W W' : ℕ) :
    PowerSeries.constantCoeff (bondLamT W W') = 1 := by
  rw [bondLamT, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_bondTransHom,
    constantCoeff_bondLam, map_one]

/-- `bondXiT ∅ = 1`. -/
theorem bondXiT_empty (W W' : ℕ) : bondXiT W W' ∅ = 1 := by
  rw [bondXiT, bondXi_empty, map_one, map_one]

/-- `bondXiT S = O(Y)` for `S ≠ ∅`. -/
theorem constantCoeff_bondXiT (W W' : ℕ) {S : Finset Site} (hS : S ≠ ∅) :
    PowerSeries.constantCoeff (bondXiT W W' S) = 0 := by
  rw [bondXiT, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_bondTransHom,
    constantCoeff_bondXi _ _ hS, map_zero]

/-! ### The bridge -/

/-- **(B2), eigenvalues.** At `q = x²` and `w_b = Y` for all bonds of the cross-section, the
per-bond eigenvalue is the equal-transverse specialisation `y = z = Y` of the limiting ratio of
the three-variable strip. -/
theorem bondLamT_eq_stripLamT (W W' : ℕ) : bondLamT W W' = stripLamT W W' :=
  (powerSeries_eigen_unique (crossSection W W').powerset ∅ (Finset.empty_mem_powerset _)
    (transKernelT W W') (fun S ↦ (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ S.card)
    (fun S _ S' _ ↦ constantCoeff_transKernelT W W' S S') (by simp)
    (fun S _ hS ↦ single_one_pow_ne_one (Finset.card_ne_zero.mpr
      (Finset.ne_empty_iff_nonempty.mp hS)))
    (constantCoeff_bondLamT W W') (bondXiT_empty W W')
    (fun S _ hS ↦ constantCoeff_bondXiT W W' hS) (fun S hS ↦ bondLamT_mul_bondXiT W W' hS)
    (constantCoeff_stripLamT W W') (stripXiT_empty W W')
    (fun S _ hS ↦ constantCoeff_stripXiT W W' hS)
    (fun S _ ↦ stripLamT_mul_stripXiT W W' S)).1

/-- **(B2), logarithms.** The same identity for `log λ` and `log (stripRatio)`. -/
theorem bondLogT_eq_stripLogT (W W' : ℕ) :
    PowerSeries.map ratSq (bondTransHom (bonds (crossSection W W'))
        (bondLogLam (crossSection W W') (bonds (crossSection W W')))) =
      PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)
        (transHom ((PowerSeries.log ℚ).subst (stripRatio W W' - 1))) := by
  have h1 := ringHom_log_subst
    ((PowerSeries.map ratSq).comp (bondTransHom (bonds (crossSection W W'))))
    (Y := bondLam (crossSection W W') (bonds (crossSection W W')) - 1)
    (by rw [map_sub, constantCoeff_bondLam, map_one, sub_self])
    (by
      rw [map_sub, map_one, map_sub, map_one]
      exact sub_eq_zero.mpr (constantCoeff_bondLamT W W'))
    (PowerSeries.log ℚ)
  have h2 := ringHom_log_subst
    ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)).comp transHom)
    (Y := stripRatio W W' - 1)
    (by rw [map_sub, constantCoeff_stripRatio, map_one, sub_self])
    (by
      rw [map_sub, map_one, map_sub, map_one]
      exact sub_eq_zero.mpr (constantCoeff_stripLamT W W'))
    (PowerSeries.log ℚ)
  have h3 : ((PowerSeries.map ratSq).comp (bondTransHom (bonds (crossSection W W'))))
      (bondLam (crossSection W W') (bonds (crossSection W W')) - 1) =
      ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)).comp transHom)
        (stripRatio W W' - 1) := by
    rw [map_sub, map_sub, map_one, map_one]
    exact congrArg (· - 1) (bondLamT_eq_stripLamT W W')
  rw [RingHom.comp_apply] at h1 h2
  rw [bondLogLam, h1, h2, h3]

/-- **(B2), coefficients in `q`.** The sum of the coefficients of `log λ` of the per-bond strip
with cross-section `W × W'` at the exponents of total degree `N` (supported in the bonds of the
cross-section) is a rational function of `q` whose Laurent expansion at `0` is the power series
`Σ_a c_a q^a`, where `c_a` is the coefficient of `x^{2a} Y^N` in
`log (stripRatio W W')(x, Y, Y)`. -/
theorem coe_coeff_bondTrans_bondLogLam (W W' N : ℕ) :
    ((PowerSeries.coeff N (bondTrans (bonds (crossSection W W'))
        (bondLogLam (crossSection W W') (bonds (crossSection W W')))) : RatFunc ℚ) : ℚ⸨X⸩) =
      ((evenContract (transSlice
        ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) N) : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  have h := congrArg (PowerSeries.coeff N) (bondLogT_eq_stripLogT W W')
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_transHom, bondTransHom_apply] at h
  exact coe_eq_evenContract_of_ratSq_eq h

end Ising3D
