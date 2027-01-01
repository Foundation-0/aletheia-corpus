import Ising.Shared.Strips.Bonds.BondStripBridge

/-!
# The bridge between the per-bond strip and the three-variable strip, with a weight on one
transverse direction

`BondStripBridge.lean` compares the per-bond eigenvalue with the limiting strip ratio after
putting all transverse variables equal to one variable `Y`. Here the comparison is made for any
pair of ring homomorphisms into `ℚ⸨x⸩⟦Y⟧` that agree on the kernel
(`bondLam_eq_stripRatio_of_ringHom`, `bondLogLam_eq_log_stripRatio_of_ringHom`), and applied to
the *weighted* specialisations `y ↦ Y`, `z ↦ c Y` (strip side) and `w_b ↦ Y` or `c Y` according
to the direction of the bond `b` (bond side), for every natural number `c`
(`bondTransW_bondLogLam`). The weight is introduced by `MvPowerSeries.rescale`, so both
specialisations are compositions of ring homomorphisms that already exist.

Comparing the two sides as polynomials in `c` separates the two transverse directions
(`SliceGraded.lean`).
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### Rescaling of variables -/

/-- Rescaling a variable: `X_i ↦ a_i X_i`. -/
theorem rescale_X_eq_C_mul_X {σ R : Type*} [CommSemiring R] (a : σ → R) (i : σ) :
    MvPowerSeries.rescale a (MvPowerSeries.X i) = MvPowerSeries.C (a i) * MvPowerSeries.X i := by
  classical
  ext n
  rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h
    rw [Finsupp.prod_single_index (by simp), pow_one, mul_one]
  · rw [mul_zero, mul_zero]

/-- Rescaling the variables does not change a constant. -/
theorem rescale_C_eq_C {σ R : Type*} [CommSemiring R] (a : σ → R) (r : R) :
    MvPowerSeries.rescale a (MvPowerSeries.C r : MvPowerSeries σ R) = MvPowerSeries.C r := by
  classical
  ext n
  rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h
    simp
  · rw [mul_zero]

/-- Rescaling the variables does not change the constant coefficient. -/
theorem constantCoeff_rescale_eq {σ R : Type*} [CommSemiring R] (a : σ → R)
    (f : MvPowerSeries σ R) :
    MvPowerSeries.constantCoeff (MvPowerSeries.rescale a f) = MvPowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_rescale]
  simp

/-! ### The comparison for a pair of ring homomorphisms -/

/-- **The bridge for a pair of ring homomorphisms.** Let `φb` (on series in the bond
variables) and `φs` (on three-variable series) be ring homomorphisms into `ℚ⸨x⸩⟦Y⟧` that send
`q ↦ x²` resp. `x ↦ x`, are compatible with the constant coefficient in the transverse
variables, and agree on the source polynomials of the cross-section. Then they send the
per-bond eigenvalue and the limiting strip ratio to the same series. -/
theorem bondLam_eq_stripRatio_of_ringHom (W W' : ℕ)
    (φb : BondSeries →+* PowerSeries ℚ⸨X⸩)
    (φs : MvPowerSeries (Fin 3) ℚ →+* PowerSeries ℚ⸨X⸩)
    (hb0 : ∀ f, PowerSeries.constantCoeff (φb f) = ratSq (MvPowerSeries.constantCoeff f))
    (hs0 : ∀ F, PowerSeries.constantCoeff (φs F) = ((slice F 0 0 : ℚ⟦X⟧) : ℚ⸨X⸩))
    (hbq : φb (MvPowerSeries.C RatFunc.X) =
      PowerSeries.C ((HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ 2))
    (hsx : φs (MvPowerSeries.X 0) = PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : ℚ)))
    (hker : ∀ D, φb (bondSource (bonds (crossSection W W')) D) =
      φs (toSeries (sourcePoly W W' D))) :
    φb (bondLam (crossSection W W') (bonds (crossSection W W'))) = φs (stripRatio W W') := by
  have ht : ∀ S S' : Finset Site, PowerSeries.constantCoeff
      (φs (toSeries (sourcePoly W W' (symmDiff S' S))) *
        PowerSeries.C ((HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ S'.card)) =
      if S = S' then (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ S'.card else 0 := by
    intro S S'
    rw [map_mul, hs0, slice_toSeries_sourcePoly_zero_zero, PowerSeries.constantCoeff_C]
    by_cases h : S = S'
    · subst h
      simp
    · have h' : symmDiff S' S ≠ ∅ := by
        rw [← Finset.bot_eq_empty, Ne, symmDiff_eq_bot]
        exact Ne.symm h
      simp [h, h']
  have hbe : ∀ S ∈ (crossSection W W').powerset,
      φb (bondLam (crossSection W W') (bonds (crossSection W W'))) *
        φb (bondXi (crossSection W W') (bonds (crossSection W W')) S) =
      ∑ S' ∈ (crossSection W W').powerset,
        φs (toSeries (sourcePoly W W' (symmDiff S' S))) *
          PowerSeries.C ((HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ S'.card) *
        φb (bondXi (crossSection W W') (bonds (crossSection W W')) S') := by
    intro S hS
    have hx : ∀ k : ℕ, Even k → φb (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (k / 2))) =
        PowerSeries.C ((HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ k) := by
      intro k hk
      rw [map_pow, map_pow, hbq, ← map_pow, ← pow_mul, Nat.two_mul_div_two_of_even hk]
    rw [← map_mul, ← sum_bondKernel_mul_bondXi_of_subset _ _ (Finset.mem_powerset.mp hS),
      map_sum, evenStates, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    by_cases he : Even S'.card
    · simp only [he, ↓reduceIte]
      rw [bondKernel, map_mul, map_mul, hker, hx _ he]
    · simp only [he, ↓reduceIte]
      rw [bondXi_of_odd _ _ (Nat.not_even_iff_odd.mp he), map_zero, mul_zero]
  have hse : ∀ S : Finset Site, φs (stripRatio W W') * φs (stripEig W W' S) =
      ∑ S' ∈ (crossSection W W').powerset,
        φs (toSeries (sourcePoly W W' (symmDiff S' S))) *
          PowerSeries.C ((HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ S'.card) *
        φs (stripEig W W' S') := by
    intro S
    rw [← map_mul, stripRatio_mul_stripEig, map_sum]
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    rw [map_mul, transferKernel, toSeries_mul, toSeries_pow, toSeries_X, map_mul, map_pow, hsx,
      ← map_pow]
  exact (powerSeries_eigen_unique (crossSection W W').powerset ∅ (Finset.empty_mem_powerset _)
    (fun S S' ↦ φs (toSeries (sourcePoly W W' (symmDiff S' S))) *
      PowerSeries.C ((HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ S'.card))
    (fun S ↦ (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ S.card)
    (fun S _ S' _ ↦ ht S S') (by simp)
    (fun S _ hS ↦ single_one_pow_ne_one (Finset.card_ne_zero.mpr
      (Finset.ne_empty_iff_nonempty.mp hS)))
    (by rw [hb0, constantCoeff_bondLam, map_one]) (by rw [bondXi_empty, map_one])
    (fun S _ hS ↦ by rw [hb0, constantCoeff_bondXi _ _ hS, map_zero]) hbe
    (by rw [hs0, slice_stripRatio_zero_zero]; exact map_one _)
    (by rw [stripEig_empty, map_one])
    (fun S _ hS ↦ by rw [hs0, slice_stripEig_zero_zero W W' S hS]; exact map_zero _)
    (fun S _ ↦ hse S)).1

/-- **The bridge for a pair of ring homomorphisms, logarithms.** Under the hypotheses of
`bondLam_eq_stripRatio_of_ringHom`, the two homomorphisms send `log λ` and
`log (stripRatio)` to the same series. -/
theorem bondLogLam_eq_log_stripRatio_of_ringHom (W W' : ℕ)
    (φb : BondSeries →+* PowerSeries ℚ⸨X⸩)
    (φs : MvPowerSeries (Fin 3) ℚ →+* PowerSeries ℚ⸨X⸩)
    (hb0 : ∀ f, PowerSeries.constantCoeff (φb f) = ratSq (MvPowerSeries.constantCoeff f))
    (hs0 : ∀ F, PowerSeries.constantCoeff (φs F) = ((slice F 0 0 : ℚ⟦X⟧) : ℚ⸨X⸩))
    (hbq : φb (MvPowerSeries.C RatFunc.X) =
      PowerSeries.C ((HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ 2))
    (hsx : φs (MvPowerSeries.X 0) = PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : ℚ)))
    (hker : ∀ D, φb (bondSource (bonds (crossSection W W')) D) =
      φs (toSeries (sourcePoly W W' D))) :
    φb (bondLogLam (crossSection W W') (bonds (crossSection W W'))) =
      φs ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) := by
  have h := bondLam_eq_stripRatio_of_ringHom W W' φb φs hb0 hs0 hbq hsx hker
  have h1 := ringHom_log_subst φb
    (Y := bondLam (crossSection W W') (bonds (crossSection W W')) - 1)
    (by rw [map_sub, constantCoeff_bondLam, map_one, sub_self])
    (by rw [hb0, map_sub, constantCoeff_bondLam, map_one, sub_self, map_zero])
    (PowerSeries.log ℚ)
  have h2 := ringHom_log_subst φs (Y := stripRatio W W' - 1)
    (by rw [map_sub, constantCoeff_stripRatio, map_one, sub_self])
    (by
      rw [map_sub, map_one, map_sub, map_one, hs0, slice_stripRatio_zero_zero]
      exact sub_eq_zero.mpr (map_one _))
    (PowerSeries.log ℚ)
  rw [bondLogLam, h1, h2, map_sub, map_sub, map_one, map_one, h]

/-! ### The weight on the second transverse direction -/

/-- The weight of the direction `d`: `c` for the second transverse direction `d = 2`, and `1`
for the other two. -/
def dirWt (R : Type*) [NatCast R] [One R] (c : ℕ) (d : Fin 3) : R :=
  if d = 2 then (c : R) else 1

/-- Ring homomorphisms preserve the weights. -/
theorem map_dirWt {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (c : ℕ) (d : Fin 3) :
    φ (dirWt R c d) = dirWt S c d := by
  unfold dirWt
  split_ifs <;> simp

/-- The weight of the longitudinal direction is `1`. -/
theorem dirWt_zero (R : Type*) [NatCast R] [One R] (c : ℕ) : dirWt R c 0 = 1 := rfl

/-- The weight of the first transverse direction is `1`. -/
theorem dirWt_one (R : Type*) [NatCast R] [One R] (c : ℕ) : dirWt R c 1 = 1 := rfl

/-- The weight of the second transverse direction is `c`. -/
theorem dirWt_two (R : Type*) [NatCast R] [One R] (c : ℕ) : dirWt R c 2 = (c : R) := rfl

/-- The weighted specialisation of series in the bond variables: `q ↦ x²`, `w_b ↦ Y` for the
bonds of `𝔅` in direction `0` or `1`, `w_b ↦ c Y` for the bonds of `𝔅` in direction `2`, and
`w_b ↦ 0` outside `𝔅`. -/
noncomputable def bondTransW (c : ℕ) (𝔅 : Finset Bond) : BondSeries →+* PowerSeries ℚ⸨X⸩ :=
  (PowerSeries.map ratSq).comp
    ((bondTransHom 𝔅).comp (MvPowerSeries.rescale fun b ↦ dirWt (RatFunc ℚ) c b.2))

/-- The weighted specialisation of three-variable series: `x ↦ x`, `y ↦ Y`, `z ↦ c Y`. -/
noncomputable def transHomW (c : ℕ) : MvPowerSeries (Fin 3) ℚ →+* PowerSeries ℚ⸨X⸩ :=
  (PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ)).comp
    (transHom.comp (MvPowerSeries.rescale fun d ↦ dirWt ℚ c d))

/-- The weighted specialisation of a bond variable of `𝔅`. -/
theorem bondTransW_X (c : ℕ) {𝔅 : Finset Bond} {b : Bond} (hb : b ∈ 𝔅) :
    bondTransW c 𝔅 (MvPowerSeries.X b) = dirWt (PowerSeries ℚ⸨X⸩) c b.2 * PowerSeries.X := by
  rw [bondTransW, RingHom.comp_apply, RingHom.comp_apply, rescale_X_eq_C_mul_X, map_mul,
    map_mul, bondTransHom_X hb, PowerSeries.map_X, ← RingHom.comp_apply,
    ← RingHom.comp_apply, map_dirWt]

/-- The weighted specialisation of a transverse variable. -/
theorem transHomW_X (c : ℕ) {d : Fin 3} (hd : d ≠ 0) :
    transHomW c (MvPowerSeries.X d) = dirWt (PowerSeries ℚ⸨X⸩) c d * PowerSeries.X := by
  rw [transHomW, RingHom.comp_apply, RingHom.comp_apply, rescale_X_eq_C_mul_X, map_mul,
    map_mul, transHom_X_of_ne_zero hd, PowerSeries.map_X, ← RingHom.comp_apply,
    ← RingHom.comp_apply, map_dirWt]

/-- The weighted specialisations agree on the source polynomials of the cross-section. -/
theorem bondTransW_bondSource (c W W' : ℕ) (D : Finset Site) :
    bondTransW c (bonds (crossSection W W')) (bondSource (bonds (crossSection W W')) D) =
      transHomW c (toSeries (sourcePoly W W' D)) := by
  rw [bondSource, sourcePoly, toSeries_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hB' : B ⊆ bonds (crossSection W W') :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
  rw [bondMonomial, map_prod, toSeries_prod, map_prod]
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  rw [bondTransW_X c (hB' hb), toSeries_X,
    transHomW_X c (dir_ne_zero_of_mem_bonds_crossSection (hB' hb))]

/-- **The weighted bridge.** For every natural number `c`, the weighted specialisations of
`log λ` of the per-bond strip and of `log (stripRatio)` coincide in `ℚ⸨x⸩⟦Y⟧`. -/
theorem bondTransW_bondLogLam (c W W' : ℕ) :
    bondTransW c (bonds (crossSection W W'))
        (bondLogLam (crossSection W W') (bonds (crossSection W W'))) =
      transHomW c ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) := by
  refine bondLogLam_eq_log_stripRatio_of_ringHom W W' _ _ (fun f ↦ ?_) (fun F ↦ ?_) ?_ ?_
    (bondTransW_bondSource c W W')
  · rw [bondTransW, RingHom.comp_apply, RingHom.comp_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_bondTransHom,
      constantCoeff_rescale_eq]
  · rw [transHomW, RingHom.comp_apply, RingHom.comp_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_transHom]
    congr 1
    ext a
    rw [coeff_slice, coeff_slice, MvPowerSeries.coeff_rescale,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    simp [expo, dirWt]
  · rw [bondTransW, RingHom.comp_apply, RingHom.comp_apply, rescale_C_eq_C, bondTransHom_C,
      PowerSeries.map_C, ratSq_X]
  · rw [transHomW, RingHom.comp_apply, RingHom.comp_apply, rescale_X_eq_C_mul_X, dirWt_zero,
      map_one, one_mul, transHom_X_zero, PowerSeries.map_C, HahnSeries.ofPowerSeries_X]

end Ising3D
