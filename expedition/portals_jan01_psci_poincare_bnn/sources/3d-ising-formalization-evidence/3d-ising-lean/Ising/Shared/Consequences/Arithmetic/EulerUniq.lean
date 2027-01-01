import Ising.Shared.Arithmetic.Integrality.DworkLog
import Ising.Shared.Strips.Slices.RecipOddDiff
import Ising.Shared.Arithmetic.Integrality.EulerUniqCore
import Ising.Shared.Lattice.Series.HtFreeEnergySymm

/-!
# Euler uniqueness: statements C21, C22 of `Challenge_full.lean`
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- If `exp a` and `exp b` have integer coefficients, so does `exp (a - b)`. -/
theorem hasIntegerCoeffs_formalExp_sub {σ : Type*} {a b : MvPowerSeries σ ℚ}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0)
    (hA : HasIntegerCoeffs (formalExp a)) (hB : HasIntegerCoeffs (formalExp b)) :
    HasIntegerCoeffs (formalExp (a - b)) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  have hB1 : MvPowerSeries.constantCoeff B = 1 := by
    have h := congrArg MvPowerSeries.constantCoeff hB
    rw [formalExp, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hb,
      PowerSeries.constantCoeff_exp, map_one, MvPowerSeries.constantCoeff_map,
      Int.coe_castRingHom, Int.cast_eq_one] at h
    exact h
  have hab : MvPowerSeries.constantCoeff (a - b) = 0 := by rw [map_sub, ha, hb, sub_zero]
  have hmul : formalExp (a - b) * formalExp b = formalExp a := by
    rw [formalExp, formalExp, formalExp, ← exp_subst_add hab hb, sub_add_cancel]
  have hV : B * MvPowerSeries.invOfUnit B 1 = 1 :=
    MvPowerSeries.mul_invOfUnit B 1 (by rw [hB1, Units.val_one])
  refine ⟨A * MvPowerSeries.invOfUnit B 1, ?_⟩
  rw [map_mul, hA, ← hmul, ← hB, mul_assoc, ← map_mul, hV, map_one, mul_one]

/-- **C21** (Claim U, Euler uniqueness with bounded slack). Let `Δ = Σ Δ_{j,k}(q) u^j v^k` be
`S₃`-symmetric with zero constant term and rational slices `R j k` whose only finite pole is
`q = 1`, vanishing on the coordinate planes, with every slice reciprocal-odd
(`Δ_{j,k}(1/q) = -Δ_{j,k}(q)`), with `exp Δ` integral, and with the pole order of `Δ_{j,k}` at
`q = 1` at most `j + k + s` for one fixed slack `s`. Then `Δ = 0`. -/
theorem euler_uniqueness_bounded_slack (Δ : MvPowerSeries (Fin 3) ℚ) (s : ℕ)
    (hsymm : IsSymm₃ Δ) (hconst : MvPowerSeries.constantCoeff Δ = 0)
    (R : ℕ → ℕ → RatFunc ℚ)
    (hR : ∀ j k, ((R j k : RatFunc ℚ) : ℚ⸨X⸩) = ((slice Δ j k : ℚ⟦X⟧) : ℚ⸨X⸩))
    (hpole : ∀ j k, ∃ L : ℕ, (R j k).denom ∣ (Polynomial.X - 1) ^ L)
    (hplanes : VanishesOnPlanes Δ)
    (hodd : ∀ j k, reciprocal (R j k) = -R j k)
    (hint : HasIntegerCoeffs (formalExp Δ))
    (hcap : ∀ j k, (R j k).denom.rootMultiplicity 1 ≤ j + k + s) :
    Δ = 0 := by
  set c : ℕ → ℕ → ℕ → ℚ := fun a j k ↦ MvPowerSeries.coeff (expo a j k) Δ with hc
  have hplane : ∀ j k, c 0 j k = 0 := fun j k ↦ hplanes (expo 0 j k) ⟨0, rfl⟩
  have hslice : ∀ a j k, PowerSeries.coeff a (slice Δ j k) = c a j k := fun a j k ↦ by
    rw [slice, PowerSeries.coeff_mk]
  have hswap₁ : ∀ a j k, Finsupp.mapDomain (Equiv.swap 0 1) (expo a j k) = expo j a k := by
    intro a j k
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    fin_cases i <;> rfl
  have hswap₂ : ∀ a j k, Finsupp.mapDomain (Equiv.swap 1 2) (expo a j k) = expo a k j := by
    intro a j k
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    fin_cases i <;> rfl
  have hsmul : ∀ (p a j k : ℕ), p • expo a j k = expo (p * a) (p * j) (p * k) := by
    intro p a j k
    ext i
    fin_cases i <;> simp [expo]
  have hzero := eq_zero_of_symm_of_evenDiff_of_dwork c s
    (fun a j k ↦ by
      simp only [hc]
      rw [← hswap₁, coeff_mapDomain_eq_of_rename_eq Δ _ (hsymm _)])
    (fun a j k ↦ by
      simp only [hc]
      rw [← hswap₂, coeff_mapDomain_eq_of_rename_eq Δ _ (hsymm _)])
    hplane
    (fun j k x ↦ by
      simpa only [hslice] using sum_choose_mul_coeff_natAbs_eq_zero (slice Δ j k) (R j k)
        (j + k + s) (hR j k) (hpole j k) (hcap j k) (hodd j k)
        ((hslice 0 j k).trans (hplane j k)) x)
    (fun p hp a j k h ↦ coeff_mem_pLocal_of_not_dvd hconst hint hp (m := expo a j k) (i := 0) h)
    (fun p hp a j k ↦ by
      simpa only [hc, hsmul] using coeff_nsmul_sub_coeff_div_mem_pLocal hconst hint hp
        (expo a j k))
  ext m
  have hm : m = expo (m 0) (m 1) (m 2) := by
    ext i
    fin_cases i <;> rfl
  rw [map_zero, hm]
  exact hzero _ _ _

/-- **C22** (Corollary EU). Reading of "`f̃` in the S3/JM/planar class": `f̃` is `S₃`-symmetric,
has the planar slices of `f` (so `f̃ - f` vanishes on the coordinate planes), and `f̃ - f` is
slicewise reciprocal-odd. If moreover `f̃` is Euler-integral, the slices of `f̃ - f` are rational
with no finite pole except `q = 1`, and their pole order at `q = 1` is at most `j + k + s`
(principal parts agree in all orders `> j + k + s`), then `f̃ = f`. -/
theorem euler_uniqueness_corollary (g : MvPowerSeries (Fin 3) ℚ) (s : ℕ)
    (hg₀ : MvPowerSeries.constantCoeff g = 0)
    (hint : HasIntegerCoeffs (formalExp g)) (hsymm : IsSymm₃ g)
    (hplanes : VanishesOnPlanes (g - htFreeEnergy))
    (R : ℕ → ℕ → RatFunc ℚ)
    (hR : ∀ j k,
      ((R j k : RatFunc ℚ) : ℚ⸨X⸩) = ((slice (g - htFreeEnergy) j k : ℚ⟦X⟧) : ℚ⸨X⸩))
    (hodd : ∀ j k, reciprocal (R j k) = -R j k)
    (hpole : ∀ j k, ∃ L : ℕ, (R j k).denom ∣ (Polynomial.X - 1) ^ L)
    (hcap : ∀ j k, (R j k).denom.rootMultiplicity 1 ≤ j + k + s) :
    g = htFreeEnergy := by
  have hsymm' : IsSymm₃ (g - htFreeEnergy) := fun σ ↦ by
    rw [map_sub, hsymm σ, isSymm₃_htFreeEnergy σ]
  have hconst : MvPowerSeries.constantCoeff (g - htFreeEnergy) = 0 := by
    rw [map_sub, hg₀, constantCoeff_htFreeEnergy, sub_zero]
  obtain ⟨G, -, hG⟩ := formalExp_htFreeEnergy_integral
  have hint' : HasIntegerCoeffs (formalExp (g - htFreeEnergy)) :=
    hasIntegerCoeffs_formalExp_sub hg₀ constantCoeff_htFreeEnergy hint ⟨G, hG⟩
  exact sub_eq_zero.mp <| euler_uniqueness_bounded_slack (g - htFreeEnergy) s hsymm' hconst R hR
    hpole hplanes hodd hint' hcap

end Ising3D
