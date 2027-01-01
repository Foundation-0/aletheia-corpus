import Ising.PaperII.Cubic.Lattices.Definitions

/-!
# Total order, `O_tot` and order in `z` (stage AB, tex 846-854)

`manuscript/cubic_ising_ams.tex`, Section 5, tex 846-854.

* `cubAB_ordTot F`: the smallest total degree of a monomial with nonzero coefficient
  (`∞` for `F = 0`); it is Mathlib's `MvPowerSeries.order` (`cubAB_ordTot_eq_order`).
* `cubAB_IsOTot F m`: `F = O_tot(t^m)`, i.e. `ord_tot F ≥ m`; equivalently every coefficient of
  total degree `< m` vanishes (`cubAB_isOTot_iff`).
* `cubAB_ordZ F`: the smallest exponent with nonzero coefficient of a one-variable series; it is
  Mathlib's `PowerSeries.order` (`cubAB_ordZ_eq_order`).

Also: renaming all variables to one commutes with the expansion `t ↦ t^p`
(`cubAB_rename_expand`), used for `F₃ = expand 2 p`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- `ord_tot F`: the smallest total degree `|α|` of a monomial `t^α` with nonzero coefficient in
`F`, and `∞` for `F = 0` (tex 846-850). -/
def cubAB_ordTot {σ R : Type*} [Semiring R] (F : MvPowerSeries σ R) : ℕ∞ :=
  sInf ((fun α : σ →₀ ℕ ↦ (α.degree : ℕ∞)) '' {α | MvPowerSeries.coeff α F ≠ 0})

/-- `F = O_tot(t^m)`: `ord_tot F ≥ m` (tex 850-851). -/
def cubAB_IsOTot {σ R : Type*} [Semiring R] (F : MvPowerSeries σ R) (m : ℕ) : Prop :=
  (m : ℕ∞) ≤ cubAB_ordTot F

/-- `ord_z F`: the smallest exponent of a one-variable series with nonzero coefficient, and `∞`
for `F = 0` (tex 852-854). -/
def cubAB_ordZ {R : Type*} [Semiring R] (F : PowerSeries R) : ℕ∞ :=
  sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n | PowerSeries.coeff n F ≠ 0})

/-- `ord_tot` is Mathlib's total order `MvPowerSeries.order`. -/
theorem cubAB_ordTot_eq_order {σ R : Type*} [Semiring R] (F : MvPowerSeries σ R) :
    cubAB_ordTot F = F.order := by
  apply le_antisymm
  · by_cases hF : F = 0
    · simp [hF]
    · obtain ⟨d, hd, hdeg⟩ :=
        MvPowerSeries.exists_coeff_ne_zero_and_order (MvPowerSeries.ne_zero_iff_order_finite.mp hF)
      rw [← hdeg]
      exact sInf_le ⟨d, hd, rfl⟩
  · apply le_sInf
    rintro _ ⟨d, hd, rfl⟩
    exact MvPowerSeries.order_le hd

/-- `ord_tot F = ∞` iff `F = 0`. -/
theorem cubAB_ordTot_eq_top_iff {σ R : Type*} [Semiring R] (F : MvPowerSeries σ R) :
    cubAB_ordTot F = ⊤ ↔ F = 0 := by
  rw [cubAB_ordTot_eq_order, MvPowerSeries.order_eq_top_iff]

/-- `F = O_tot(t^m)` iff every coefficient of total degree `< m` vanishes. -/
theorem cubAB_isOTot_iff {σ R : Type*} [Semiring R] (F : MvPowerSeries σ R) (m : ℕ) :
    cubAB_IsOTot F m ↔ ∀ α : σ →₀ ℕ, α.degree < m → MvPowerSeries.coeff α F = 0 := by
  rw [cubAB_IsOTot, cubAB_ordTot_eq_order]
  constructor
  · intro h α hα
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hα) h)
  · intro h
    exact MvPowerSeries.nat_le_order h

/-- `ord_z` is Mathlib's `PowerSeries.order`. -/
theorem cubAB_ordZ_eq_order {R : Type*} [Semiring R] (F : PowerSeries R) :
    cubAB_ordZ F = F.order := by
  apply le_antisymm
  · by_cases hF : F = 0
    · simp [hF]
    · have h1 := PowerSeries.coeff_order hF
      have h2 : ((F.order.toNat : ℕ) : ℕ∞) = F.order :=
        ENat.natCast_toNat (PowerSeries.order_finite_iff_ne_zero.mpr hF).ne
      rw [← h2]
      exact sInf_le ⟨_, h1, rfl⟩
  · apply le_sInf
    rintro _ ⟨d, hd, rfl⟩
    exact PowerSeries.order_le d hd

/-- Renaming all variables to a single one commutes with the expansion `t ↦ t^p`:
`(expand p f)(z, …, z) = expand p (f(z, …, z))`. -/
theorem cubAB_rename_expand {σ R : Type*} [Finite σ] [CommRing R] (p : ℕ) (hp : p ≠ 0)
    (f : MvPowerSeries σ R) :
    MvPowerSeries.rename (fun _ : σ ↦ ()) (MvPowerSeries.expand p hp f) =
      PowerSeries.expand p hp (MvPowerSeries.rename (fun _ : σ ↦ ()) f) := by
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst, PowerSeries.expand_apply,
    PowerSeries.subst_def, MvPowerSeries.expand, MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_pow hp)
      (MvPowerSeries.HasSubst.X_comp _),
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _)
      (PowerSeries.HasSubst.X_pow hp).const]
  congr 1
  funext s
  rw [MvPowerSeries.subst_pow (MvPowerSeries.HasSubst.X_comp _), Function.comp_apply,
    MvPowerSeries.subst_X (MvPowerSeries.HasSubst.X_comp _),
    MvPowerSeries.subst_X (PowerSeries.HasSubst.X_pow hp).const]
  rfl

end

end Ising3D
