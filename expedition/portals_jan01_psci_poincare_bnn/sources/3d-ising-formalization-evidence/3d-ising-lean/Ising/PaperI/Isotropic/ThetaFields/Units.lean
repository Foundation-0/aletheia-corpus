import Ising.PaperI.Isotropic.ThetaFields.Galois

/-!
# The theta tower over `𝔽₂(x)`: `Gal(K_d/F₂(x)) ≅ (ℤ/4dℤ)^×/{±1}`

For `d = 2ⁿ`, a unit `c` of `ℤ/2^{n+2}` gives the automorphism `σ_c` of `K_d` acting by
`u_{l,r}(q₀) ↦ u_{l,cr}(q₀)` on all levels `l ≤ n` (theta elements of level `l ≤ n` only depend on
the index modulo `2^{n+2}`). The map `c ↦ σ_c` is a group homomorphism with kernel `{±1}`
(`σ_c(u_{n,1}) = u_{n,c}` and the theta elements of distinct classes up to sign are distinct),
and both groups have order `2ⁿ`, whence the isomorphism `combR_thetaX_units_iso`.
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- The value of a unit of `ℤ/2^{n+2}` is odd. -/
theorem combR_thetaX_unit_odd (n : ℕ) (c : (ZMod (2 ^ (n + 2)))ˣ) :
    Odd (((c : ZMod (2 ^ (n + 2))).val : ℤ)) := by
  have h := ZMod.val_coe_unit_coprime c
  rw [Nat.coprime_pow_right_iff (by omega)] at h
  exact (Int.odd_natCast _).mpr (Nat.Coprime.odd_of_right h)

/-- `(x.val : ℤ)` reduces to `x` modulo `2^{n+2}`. -/
theorem combR_thetaX_val_cast (n : ℕ) (x : ZMod (2 ^ (n + 2))) :
    (((x.val : ℤ)) : ZMod (2 ^ (n + 2))) = x := by
  have : NeZero (2 ^ (n + 2)) := ⟨by positivity⟩
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Theta elements of level `l ≤ n` only depend on the index modulo `2^{n+2}`. -/
theorem combR_thetaX_U_zmod (g : (ZMod 2)⟦X⟧) {n l : ℕ} (hl : l ≤ n) {r r' : ℤ}
    (h : (r : ZMod (2 ^ (n + 2))) = r') : thetaTowerU g l r = thetaTowerU g l r' := by
  refine artTower_U_congr g l (Or.inl ?_)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have h1 : (2 : ℤ) ^ (l + 2) ∣ ((2 ^ (n + 2) : ℕ) : ℤ) := by
    push_cast
    exact pow_dvd_pow 2 (by omega)
  exact dvd_sub_comm.mp (h1.trans h)

/-- The automorphism `σ_c` of `K_d` attached to a unit `c` of `ℤ/2^{n+2}`. -/
noncomputable def combR_thetaX_unitAut (n : ℕ) (c : (ZMod (2 ^ (n + 2)))ˣ) :
    thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n :=
  Classical.choose (combR_thetaX_exists_aut (combR_thetaX_unit_odd n c) n)

/-- `σ_c` acts by `u_{l,r} ↦ u_{l,cr}`. -/
theorem combR_thetaX_unitAut_spec (n : ℕ) (c : (ZMod (2 ^ (n + 2)))ˣ) {l : ℕ} (hl : l ≤ n)
    (r : ℤ) : artTower_ext (combR_thetaX_unitAut n c) (thetaTowerU combI2_q0 l r) =
      thetaTowerU combI2_q0 l (((c : ZMod (2 ^ (n + 2))).val : ℤ) * r) :=
  (Classical.choose_spec (combR_thetaX_exists_aut (combR_thetaX_unit_odd n c) n)).1 l hl r

/-- `c ↦ σ_c` as a group homomorphism `(ℤ/2^{n+2})^× → Aut(K_d/F₂(x))`. -/
noncomputable def combR_thetaX_unitHom (n : ℕ) :
    (ZMod (2 ^ (n + 2)))ˣ →* (thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n) where
  toFun := combR_thetaX_unitAut n
  map_one' := combR_thetaX_aut_ext fun l hl r _ ↦ by
    rw [combR_thetaX_unitAut_spec n 1 hl, combG_ext_one_aut]
    refine combR_thetaX_U_zmod combI2_q0 hl ?_
    rw [Int.cast_mul, combR_thetaX_val_cast, Units.val_one, one_mul]
  map_mul' c d := combR_thetaX_aut_ext fun l hl r _ ↦ by
    rw [combR_thetaX_unitAut_spec n (c * d) hl, combG_ext_mul _ _
      (thetaTower_mono combI2_q0 hl (combR_thetaX_U_mem l r)), combR_thetaX_unitAut_spec n d hl,
      combR_thetaX_unitAut_spec n c hl]
    refine combR_thetaX_U_zmod combI2_q0 hl ?_
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, combR_thetaX_val_cast, combR_thetaX_val_cast,
      combR_thetaX_val_cast, Units.val_mul, mul_assoc]

/-- `σ_{-1} = 1`. -/
theorem combR_thetaX_unitHom_neg_one (n : ℕ) : combR_thetaX_unitHom n (-1) = 1 :=
  combR_thetaX_aut_ext fun l hl r _ ↦ by
    show artTower_ext (combR_thetaX_unitAut n (-1)) _ = _
    rw [combR_thetaX_unitAut_spec n (-1) hl, combG_ext_one_aut,
      combR_thetaX_U_zmod combI2_q0 hl (r' := -(r : ℤ)) (by
        rw [Int.cast_mul, combR_thetaX_val_cast, Units.val_neg, Units.val_one, Int.cast_neg]
        ring)]
    exact artTower_U_congr combI2_q0 l (Or.inr (by simp))

/-- The induced homomorphism on `(ℤ/2^{n+2})^×/{±1}`. -/
noncomputable def combR_thetaX_unitLift (n : ℕ) :
    ((ZMod (2 ^ (n + 2)))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 2)))ˣ)) →*
      (thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n) :=
  QuotientGroup.lift _ (combR_thetaX_unitHom n)
    (Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr (combR_thetaX_unitHom_neg_one n)))

/-- The kernel of `c ↦ σ_c` is `{±1}`. -/
theorem combR_thetaX_unitLift_injective (n : ℕ) : Function.Injective (combR_thetaX_unitLift n) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective a
  rw [combR_thetaX_unitLift, QuotientGroup.lift_mk] at ha
  rw [QuotientGroup.eq_one_iff]
  have e := combR_thetaX_unitAut_spec n c le_rfl 1
  rw [show combR_thetaX_unitAut n c = 1 from ha, combG_ext_one_aut, mul_one] at e
  set a : ℤ := ((c : ZMod (2 ^ (n + 2))).val : ℤ) with ha_def
  obtain ⟨ρ, hρo, hρlt, hdvd⟩ := thetaTowerSibling_rep ((2 : ℤ) ^ (n + 1)) a (by positivity)
    ⟨2 ^ n, by ring⟩ (combR_thetaX_unit_odd n c)
  have hρ : ρ ∈ thetaTowerOdd n :=
    (thetaTowerField_mem_odd n ρ).mpr ⟨by exact_mod_cast hρlt, hρo⟩
  have h2 : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have e2 : thetaTowerU combI2_q0 n a = thetaTowerU combI2_q0 n (ρ : ℤ) :=
    artTower_U_congr _ n (by rw [h2]; exact hdvd)
  have h1 : (1 : ℕ) ∈ thetaTowerOdd n :=
    (thetaTowerField_mem_odd n 1).mpr ⟨Nat.one_lt_two_pow (by omega), odd_one⟩
  have e3 : thetaTowerU combI2_q0 n ((1 : ℕ) : ℤ) = thetaTowerU combI2_q0 n (ρ : ℤ) := by
    rw [Nat.cast_one, e, e2]
  obtain rfl : ρ = 1 := (combR_thetaX_U_inj n h1 hρ e3).symm
  have hN : (((2 ^ (n + 2) : ℕ) : ℤ)) = 2 * 2 ^ (n + 1) := by push_cast; ring
  rcases hdvd with h | h
  · have hc : (c : ZMod (2 ^ (n + 2))) = 1 := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub a 1 (2 ^ (n + 2))).mpr
        (by rw [hN]; exact dvd_sub_comm.mp (by exact_mod_cast h))
      rwa [ha_def, combR_thetaX_val_cast, Int.cast_one] at this
    rw [show c = 1 from Units.ext hc]
    exact one_mem _
  · have hc : (c : ZMod (2 ^ (n + 2))) = -1 := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub a (-1) (2 ^ (n + 2))).mpr
        (by
          rw [hN, show (-1 : ℤ) - a = -(a + ((1 : ℕ) : ℤ)) by push_cast; ring]
          exact (dvd_neg).mpr h)
      rwa [ha_def, combR_thetaX_val_cast, Int.cast_neg, Int.cast_one] at this
    rw [show c = -1 from Units.ext (by rw [hc, Units.val_neg, Units.val_one])]
    exact Subgroup.mem_zpowers _

/-- `|(ℤ/2^{n+2})^×/{±1}| = 2ⁿ`. -/
theorem combR_thetaX_units_card (n : ℕ) :
    Nat.card ((ZMod (2 ^ (n + 2)))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 2)))ˣ)) = 2 ^ n := by
  have : Fact (1 < 2 ^ (n + 2)) := ⟨Nat.one_lt_two_pow (by omega)⟩
  have hU : Nat.card (ZMod (2 ^ (n + 2)))ˣ = 2 ^ (n + 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  have hZ : Nat.card (Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 2)))ˣ)) = 2 := by
    rw [Nat.card_zpowers, ← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one,
      ZMod.ringChar_zmod_n]
    have : 2 ^ (n + 2) ≠ 2 := by
      have : 2 ^ 2 ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    simp [this]
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 2)))ˣ))
  rw [hU, hZ, pow_succ] at h
  omega

/-- **`Gal(K_d/F₂(x)) ≅ (ℤ/4dℤ)^×/{±1}`** with the action `u_{l,r} ↦ u_{l,cr}`. -/
theorem combR_thetaX_units_iso (n : ℕ) :
    ∃ φ : ((ZMod (2 ^ (n + 2)))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ (n + 2)))ˣ)) ≃*
        (thetaTowerField combI2_q0 n ≃ₐ[𝔽] thetaTowerField combI2_q0 n),
      ∀ (c : (ZMod (2 ^ (n + 2)))ˣ) (l : ℕ), l ≤ n → ∀ r : ℤ,
        artTower_ext (φ (QuotientGroup.mk c)) (thetaTowerU combI2_q0 l r) =
          thetaTowerU combI2_q0 l (((c : ZMod (2 ^ (n + 2))).val : ℤ) * r) := by
  have hbij : Function.Bijective (combR_thetaX_unitLift n) := by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨combR_thetaX_unitLift_injective n,
      (combR_thetaX_units_card n).trans (combR_thetaX_card n).symm⟩
  refine ⟨MulEquiv.ofBijective (combR_thetaX_unitLift n) hbij, fun c l hl r ↦ ?_⟩
  show artTower_ext (combR_thetaX_unitLift n (QuotientGroup.mk c)) _ = _
  rw [combR_thetaX_unitLift, QuotientGroup.lift_mk]
  exact combR_thetaX_unitAut_spec n c hl r

end Ising3D
