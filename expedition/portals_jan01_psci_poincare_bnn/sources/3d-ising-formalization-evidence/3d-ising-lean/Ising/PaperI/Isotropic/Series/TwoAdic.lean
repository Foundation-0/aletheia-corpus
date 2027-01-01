import Ising.Shared.Foundations.CollectedResults

/-!
# The 2-adic power convention of `lem:gauge`

The exponent convention of `lem:gauge` in `manuscript/ising_obstructions_combined.tex`
(l.1606-1621): for `g ∈ 1 + x𝔽₂⟦x⟧` and `α ∈ ℤ₂`, `g^α` is the `x`-adic limit of `g^a` for
integers `a → α`, made precise by `combR_IsTwoAdicPow` (coefficients of `g^a` and `g^α` agree
below `x^{2^k}` whenever `a ≡ α (mod 2^k)`).

* Frobenius in characteristic two gives `g^{2^k} - 1 = (g - 1)^{2^k} ≡ 0 (mod x^{2^k})`, hence
  `g^a ≡ g^b (mod x^{2^k})` for `a ≡ b (mod 2^k)` (`combR_twoAdicRed_zpow_congr`).
* `combR_twoAdicPow_existsUnique`: the power `g^α` exists and is unique.
* `combR_twoAdicPow_laws`: `g^{α+β} = g^α g^β`, `(g^α)^β = g^{αβ}`, and integer exponents give
  the ordinary powers.
* `combR_oddPow_bijective`: for odd `a` the map `h ↦ h^a` is a bijection of `1 + x𝔽₂⟦x⟧`; the
  inverse is `h ↦ h^{1/a}` with `1/a ∈ ℤ₂`.
* `combR_gauge_twoAdic`: with `ψ = E(q₀)^{-3}` (`combI2_psi_spec`) and `-3λ_d = μ_d`
  (`combI_mu_cast`), the power `ψ^{λ_d}` of the convention is the integral power `E(q₀)^{μ_d}`,
  so the library's gauge identity is `eq:Dgauge` with the 2-adic exponent `λ_d`.

Every formal unit of `𝔽₂⟦x⟧` has constant coefficient `1`
(`combR_twoAdic_constantCoeff_unit`), so the hypotheses `g ∈ 1 + x𝔽₂⟦x⟧` hold automatically for
units.
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- `h = g^α` in the sense of `lem:gauge` (l.1612): for every integer `a ≡ α (mod 2^k)` the
coefficients of `g^a` and `h` agree below order `2^k`. -/
def combR_IsTwoAdicPow (g h : ((ZMod 2)⟦X⟧)ˣ) (α : ℤ_[2]) : Prop :=
  ∀ (a : ℤ) (k : ℕ), PadicInt.toZModPow k α = (a : ZMod (2 ^ k)) → ∀ i < 2 ^ k,
    PowerSeries.coeff i ((g ^ a : ((ZMod 2)⟦X⟧)ˣ) : (ZMod 2)⟦X⟧) =
      PowerSeries.coeff i (h : (ZMod 2)⟦X⟧)

/-- Reduction of formal units modulo `x^N`: the unit group of `𝔽₂⟦x⟧` maps to the unit group of
`𝔽₂⟦x⟧ / (x^N)`. -/
def combR_twoAdicRed (N : ℕ) :
    ((ZMod 2)⟦X⟧)ˣ →* ((ZMod 2)⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : (ZMod 2)⟦X⟧) ^ N})ˣ :=
  Units.map (Ideal.Quotient.mk _ : (ZMod 2)⟦X⟧ →+* _).toMonoidHom

/-- Two formal units are congruent modulo `x^N` iff their coefficients below `N` agree. -/
theorem combR_twoAdicRed_eq_iff (N : ℕ) (u v : ((ZMod 2)⟦X⟧)ˣ) :
    combR_twoAdicRed N u = combR_twoAdicRed N v ↔
      ∀ i < N, PowerSeries.coeff i (u : (ZMod 2)⟦X⟧) = PowerSeries.coeff i (v : (ZMod 2)⟦X⟧) := by
  rw [Units.ext_iff]
  simp only [combR_twoAdicRed, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

/-- Every formal unit over `𝔽₂` lies in `1 + x𝔽₂⟦x⟧`: its constant coefficient is a unit of
`𝔽₂`, hence `1`. -/
theorem combR_twoAdic_constantCoeff_unit (u : ((ZMod 2)⟦X⟧)ˣ) :
    PowerSeries.constantCoeff (u : (ZMod 2)⟦X⟧) = 1 := by
  have h : IsUnit (PowerSeries.constantCoeff (u : (ZMod 2)⟦X⟧)) := u.isUnit.map _
  generalize PowerSeries.constantCoeff (u : (ZMod 2)⟦X⟧) = c at h
  fin_cases c
  · exact absurd h not_isUnit_zero
  · rfl

/-- Frobenius in characteristic two: for `g ∈ 1 + x𝔽₂⟦x⟧`, `g^{2^k} ≡ 1 (mod x^{2^k})`, since
`g^{2^k} - 1 = (g - 1)^{2^k}`. -/
theorem combR_twoAdicRed_pow_two_pow (g : ((ZMod 2)⟦X⟧)ˣ)
    (hg : PowerSeries.constantCoeff (g : (ZMod 2)⟦X⟧) = 1) (k : ℕ) :
    combR_twoAdicRed (2 ^ k) (g ^ 2 ^ k) = 1 := by
  have : CharP (ZMod 2)⟦X⟧ 2 := bulkModTwo_charP
  rw [Units.ext_iff]
  simp only [combR_twoAdicRed, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Units.val_one, ← map_one (Ideal.Quotient.mk _)]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Units.val_pow_eq_pow_val,
    ← one_pow (2 ^ k), ← sub_pow_char_pow]
  refine pow_dvd_pow_of_dvd ?_ _
  rw [PowerSeries.X_dvd_iff, map_sub, hg, map_one, sub_self]

/-- Integer exponents congruent modulo `2^k` give powers of `g ∈ 1 + x𝔽₂⟦x⟧` congruent modulo
`x^{2^k}`. -/
theorem combR_twoAdicRed_zpow_congr (g : ((ZMod 2)⟦X⟧)ˣ)
    (hg : PowerSeries.constantCoeff (g : (ZMod 2)⟦X⟧) = 1) (k : ℕ) (a b : ℤ)
    (hab : (a : ZMod (2 ^ k)) = b) :
    combR_twoAdicRed (2 ^ k) (g ^ a) = combR_twoAdicRed (2 ^ k) (g ^ b) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
  obtain ⟨c, hc⟩ := hab
  have hb : b = a + ((2 ^ k : ℕ) : ℤ) * c := by rw [← hc]; ring
  rw [hb, zpow_add, zpow_mul, zpow_natCast, map_mul, map_zpow _ (g ^ 2 ^ k) c,
    combR_twoAdicRed_pow_two_pow g hg k, one_zpow, mul_one]

/-- An integer representative of the residue of `α ∈ ℤ₂` modulo `2^k`. -/
def combR_twoAdicRep (k : ℕ) (α : ℤ_[2]) : ℤ := ZMod.cast (PadicInt.toZModPow k α)

/-- The representative `combR_twoAdicRep k α` reduces to `α` modulo `2^k`. -/
theorem combR_twoAdicRep_spec (k : ℕ) (α : ℤ_[2]) :
    PadicInt.toZModPow k α = (combR_twoAdicRep k α : ZMod (2 ^ k)) :=
  (ZMod.intCast_zmod_cast _).symm

/-- A congruence `α ≡ a (mod 2^k)` implies `α ≡ a (mod 2^m)` for `m ≤ k`. -/
theorem combR_twoAdic_toZModPow_le {α : ℤ_[2]} {a : ℤ} {k m : ℕ} (hmk : m ≤ k)
    (h : PadicInt.toZModPow k α = (a : ZMod (2 ^ k))) :
    PadicInt.toZModPow m α = (a : ZMod (2 ^ m)) := by
  rw [← PadicInt.zmod_cast_comp_toZModPow m k hmk, RingHom.comp_apply, h, map_intCast]

/-- The convention of `lem:gauge` restated with the reduction maps: `h = g^α` iff `g^a ≡ h`
modulo `x^{2^k}` whenever `a ≡ α (mod 2^k)`. -/
theorem combR_isTwoAdicPow_iff (g h : ((ZMod 2)⟦X⟧)ˣ) (α : ℤ_[2]) :
    combR_IsTwoAdicPow g h α ↔ ∀ (a : ℤ) (k : ℕ), PadicInt.toZModPow k α = (a : ZMod (2 ^ k)) →
      combR_twoAdicRed (2 ^ k) (g ^ a) = combR_twoAdicRed (2 ^ k) h := by
  simp only [combR_IsTwoAdicPow, combR_twoAdicRed_eq_iff]

/-- Existence of the `x`-adic limit `g^α`: its `i`-th coefficient is that of `g^a` for any
integer `a ≡ α (mod 2^{i+1})`. -/
theorem combR_twoAdicPow_exists (g : ((ZMod 2)⟦X⟧)ˣ)
    (hg : PowerSeries.constantCoeff (g : (ZMod 2)⟦X⟧) = 1) (α : ℤ_[2]) :
    ∃ h : ((ZMod 2)⟦X⟧)ˣ, combR_IsTwoAdicPow g h α := by
  set f : (ZMod 2)⟦X⟧ := PowerSeries.mk fun i ↦
    PowerSeries.coeff i ((g ^ combR_twoAdicRep (i + 1) α : ((ZMod 2)⟦X⟧)ˣ) : (ZMod 2)⟦X⟧)
    with hf_def
  have hf : IsUnit f := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hf_def, PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      combR_twoAdic_constantCoeff_unit]
    exact isUnit_one
  refine ⟨hf.unit, fun a k hak i hi ↦ ?_⟩
  rw [IsUnit.unit_spec, hf_def, PowerSeries.coeff_mk]
  have hm : i < 2 ^ min k (i + 1) := by
    rcases min_cases k (i + 1) with ⟨h, -⟩ | ⟨h, -⟩
    · rwa [h]
    · rw [h]; exact Nat.lt_two_pow_self.trans' (Nat.lt_succ_self i) |>.trans_le le_rfl
  have h1 := combR_twoAdic_toZModPow_le (min_le_left k (i + 1)) hak
  have h2 := combR_twoAdic_toZModPow_le (min_le_right k (i + 1)) (combR_twoAdicRep_spec (i + 1) α)
  exact (combR_twoAdicRed_eq_iff _ _ _).1
    (combR_twoAdicRed_zpow_congr g hg _ _ _ (h1.symm.trans h2)) i hm

/-- Uniqueness of the `x`-adic limit `g^α`. -/
theorem combR_twoAdicPow_unique {g h₁ h₂ : ((ZMod 2)⟦X⟧)ˣ} {α : ℤ_[2]}
    (h1 : combR_IsTwoAdicPow g h₁ α) (h2 : combR_IsTwoAdicPow g h₂ α) : h₁ = h₂ := by
  ext1
  ext i
  have hi : i < 2 ^ (i + 1) := (Nat.lt_succ_self i).trans Nat.lt_two_pow_self
  rw [← h1 _ (i + 1) (combR_twoAdicRep_spec _ _) i hi,
    h2 _ (i + 1) (combR_twoAdicRep_spec _ _) i hi]

/-- The law `g^{α+β} = g^α g^β`. -/
theorem combR_twoAdicPow_add {g h₁ h₂ : ((ZMod 2)⟦X⟧)ˣ} {α β : ℤ_[2]}
    (h1 : combR_IsTwoAdicPow g h₁ α) (h2 : combR_IsTwoAdicPow g h₂ β) :
    combR_IsTwoAdicPow g (h₁ * h₂) (α + β) := by
  rw [combR_isTwoAdicPow_iff] at h1 h2 ⊢
  intro a k hak
  have hb := combR_twoAdicRep_spec k β
  have ha : PadicInt.toZModPow k α = ((a - combR_twoAdicRep k β : ℤ) : ZMod (2 ^ k)) := by
    rw [map_add, hb] at hak
    push_cast
    rw [← hak, add_sub_cancel_right]
  have he : g ^ a = g ^ (a - combR_twoAdicRep k β) * g ^ combR_twoAdicRep k β := by
    rw [← zpow_add, sub_add_cancel]
  rw [he, map_mul, map_mul, h1 _ _ ha, h2 _ _ hb]

/-- The law `(g^α)^β = g^{αβ}` for `g ∈ 1 + x𝔽₂⟦x⟧`. -/
theorem combR_twoAdicPow_mul {g h₁ h₃ : ((ZMod 2)⟦X⟧)ˣ}
    (hg : PowerSeries.constantCoeff (g : (ZMod 2)⟦X⟧) = 1) {α β : ℤ_[2]}
    (h1 : combR_IsTwoAdicPow g h₁ α) (h3 : combR_IsTwoAdicPow h₁ h₃ β) :
    combR_IsTwoAdicPow g h₃ (α * β) := by
  rw [combR_isTwoAdicPow_iff] at h1 h3 ⊢
  intro a k hak
  have hab : ((combR_twoAdicRep k α * combR_twoAdicRep k β : ℤ) : ZMod (2 ^ k)) = a := by
    rw [← hak, map_mul, combR_twoAdicRep_spec k α, combR_twoAdicRep_spec k β]
    push_cast
    rfl
  rw [← combR_twoAdicRed_zpow_congr g hg k _ _ hab, zpow_mul, map_zpow,
    h1 _ _ (combR_twoAdicRep_spec k α), ← map_zpow, h3 _ _ (combR_twoAdicRep_spec k β)]

/-- For an integer `a`, the `2`-adic power `g^a` is the ordinary power. -/
theorem combR_twoAdicPow_intCast (g : ((ZMod 2)⟦X⟧)ˣ)
    (hg : PowerSeries.constantCoeff (g : (ZMod 2)⟦X⟧) = 1) (a : ℤ) :
    combR_IsTwoAdicPow g (g ^ a) (a : ℤ_[2]) := by
  rw [combR_isTwoAdicPow_iff]
  intro b k h
  rw [map_intCast] at h
  exact combR_twoAdicRed_zpow_congr g hg k b a h.symm

/-- **`lem:gauge`, the 2-adic power is well defined** (l.1612, l.1616-1619): for
`g ∈ 1 + x𝔽₂⟦x⟧` and `α ∈ ℤ₂` the `x`-adic limit `g^α` exists and is unique. -/
theorem combR_twoAdicPow_existsUnique (g : ((ZMod 2)⟦X⟧)ˣ)
    (hg : PowerSeries.constantCoeff (g : (ZMod 2)⟦X⟧) = 1) (α : ℤ_[2]) :
    ∃! h : ((ZMod 2)⟦X⟧)ˣ, combR_IsTwoAdicPow g h α := by
  obtain ⟨h, hh⟩ := combR_twoAdicPow_exists g hg α
  exact ⟨h, hh, fun h' hh' ↦ combR_twoAdicPow_unique hh' hh⟩

/-- **`lem:gauge`, the exponent laws** (l.1620): `g^{α+β} = g^α g^β`, `(g^α)^β = g^{αβ}`, and
`g^a` for integers `a` is the ordinary power. -/
theorem combR_twoAdicPow_laws (g h₁ h₂ h₃ : ((ZMod 2)⟦X⟧)ˣ)
    (hg : PowerSeries.constantCoeff (g : (ZMod 2)⟦X⟧) = 1) (α β : ℤ_[2]) :
    (combR_IsTwoAdicPow g h₁ α → combR_IsTwoAdicPow g h₂ β →
        combR_IsTwoAdicPow g (h₁ * h₂) (α + β)) ∧
      (combR_IsTwoAdicPow g h₁ α → combR_IsTwoAdicPow h₁ h₃ β →
        combR_IsTwoAdicPow g h₃ (α * β)) ∧
      ∀ a : ℤ, combR_IsTwoAdicPow g (g ^ a) (a : ℤ_[2]) := by
  exact ⟨combR_twoAdicPow_add, combR_twoAdicPow_mul hg, combR_twoAdicPow_intCast g hg⟩

/-- **`lem:gauge`, odd powers are automorphisms** (l.1620-1621): for odd `a` the map `h ↦ h^a`
is a bijection of the group `1 + x𝔽₂⟦x⟧`. -/
theorem combR_oddPow_bijective (a : ℤ) (ha : Odd a) (h : ((ZMod 2)⟦X⟧)ˣ)
    (hh : PowerSeries.constantCoeff (h : (ZMod 2)⟦X⟧) = 1) :
    ∃! k : ((ZMod 2)⟦X⟧)ˣ, PowerSeries.constantCoeff (k : (ZMod 2)⟦X⟧) = 1 ∧ k ^ a = h := by
  have hnorm : ‖(a : ℤ_[2])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt ↦ ?_)
    rw [PadicInt.norm_int_lt_one_iff_dvd] at hlt
    exact (Int.not_even_iff_odd.2 ha) (even_iff_two_dvd.2 (by exact_mod_cast hlt))
  have hβ : (a : ℤ_[2]) * (a : ℤ_[2]).inv = 1 := PadicInt.mul_inv hnorm
  have hone (u : ((ZMod 2)⟦X⟧)ˣ) : combR_IsTwoAdicPow u u 1 := by
    simpa using combR_twoAdicPow_intCast u (combR_twoAdic_constantCoeff_unit u) 1
  obtain ⟨k₀, hk₀⟩ := combR_twoAdicPow_exists h hh (a : ℤ_[2]).inv
  have hk₀c := combR_twoAdic_constantCoeff_unit k₀
  refine ⟨k₀, ⟨hk₀c, ?_⟩, fun k₁ ⟨hk₁c, hk₁⟩ ↦ ?_⟩
  · have e1 := combR_twoAdicPow_mul hh hk₀ (combR_twoAdicPow_intCast k₀ hk₀c a)
    rw [mul_comm, hβ] at e1
    exact combR_twoAdicPow_unique e1 (hone h)
  · have e1 : combR_IsTwoAdicPow k₁ h a := hk₁ ▸ combR_twoAdicPow_intCast k₁ hk₁c a
    have e2 := combR_twoAdicPow_mul hk₁c e1 hk₀
    rw [hβ] at e2
    exact combR_twoAdicPow_unique (hone k₁) e2

/-- **`eq:Dgauge` with the 2-adic exponent** (l.1609-1611): `ψ^{λ_d}` in the sense of the
convention is the integral power `E(q₀)^{μ_d}` used by the library (`ψ = E(q₀)^{-3}`,
`λ_d = -(56d⁴ - 20d² - 21)/45 ∈ ℤ₂`, characterised by `45 λ_d = -(56d⁴ - 20d² - 21)`), so the
library's `combI2_gauge_identity` is `D(q₀)⁷ = ψ^{λ_d} V_d W_d^{8d}` verbatim. -/
theorem combR_gauge_twoAdic (n : ℕ) (ψu Eu : ((ZMod 2)⟦X⟧)ˣ)
    (hψ : (ψu : (ZMod 2)⟦X⟧) = combI2_psi)
    (hE : (Eu : (ZMod 2)⟦X⟧) = modTwoComp modTwoEta combI2_q0) (lamd : ℤ_[2])
    (hlam : (45 : ℤ_[2]) * lamd = -(56 * 2 ^ (4 * n) - 20 * 2 ^ (2 * n) - 21)) :
    combR_IsTwoAdicPow ψu (Eu ^ thetaTowerMu n) lamd := by
  have hEc := combR_twoAdic_constantCoeff_unit Eu
  have hψE : ψu = Eu ^ (-3 : ℤ) := by
    have hinv : ((Eu⁻¹ : ((ZMod 2)⟦X⟧)ˣ) : (ZMod 2)⟦X⟧) = (Eu : (ZMod 2)⟦X⟧)⁻¹ :=
      Units.inv_eq_of_mul_eq_one_right
        (PowerSeries.mul_inv_cancel _ (by rw [hEc]; exact one_ne_zero))
    ext1
    rw [hψ, combI2_psi_spec, ← hE, ← hinv, zpow_neg, ← inv_zpow, zpow_ofNat,
      Units.val_pow_eq_pow_val]
  have hZ : (15 : ℤ_[2]) * ((thetaTowerMu n : ℤ) : ℤ_[2]) =
      56 * 2 ^ (4 * n) - 20 * 2 ^ (2 * n) - 21 := by
    have hQ := combI_mu_cast n (2 ^ n) rfl
    rw [← pow_mul, ← pow_mul, mul_comm n 4, mul_comm n 2] at hQ
    have hI : (15 : ℤ) * (thetaTowerMu n : ℤ) = 56 * 2 ^ (4 * n) - 20 * 2 ^ (2 * n) - 21 := by
      exact_mod_cast hQ
    exact_mod_cast congrArg (fun z : ℤ ↦ (z : ℤ_[2])) hI
  have hμ : ((-3 : ℤ) : ℤ_[2]) * lamd = ((thetaTowerMu n : ℤ) : ℤ_[2]) := by
    refine mul_left_cancel₀ (show (15 : ℤ_[2]) ≠ 0 by norm_num) ?_
    push_cast at hZ ⊢
    linear_combination (-1 : ℤ_[2]) * hlam - hZ
  obtain ⟨h, hh⟩ := combR_twoAdicPow_exists ψu (combR_twoAdic_constantCoeff_unit ψu) lamd
  have e1 : combR_IsTwoAdicPow Eu ψu ((-3 : ℤ) : ℤ_[2]) :=
    hψE ▸ combR_twoAdicPow_intCast Eu hEc (-3)
  have e2 := combR_twoAdicPow_mul hEc e1 hh
  rw [hμ] at e2
  have e3 := combR_twoAdicPow_intCast Eu hEc (thetaTowerMu n : ℤ)
  rw [zpow_natCast] at e3
  rw [combR_twoAdicPow_unique e3 e2]
  exact hh

end

end Ising3D
