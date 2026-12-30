import ZilberPink.Siegel.ThetaNullArithmetic.NumberField.LevelFourNulls

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaNullArithmetic
open Matrix SiegelZilberPink.SiegelHeightBound
variable {g : ℕ} {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {ζ : ℤ → F} {u : SymplecticIntVec g → F}

lemma kummer_thetaSystem_one_add_smul_mulVec {R : Type} [CommRing R] {l : ℤ} {ζ : ℤ → R} {u : SymplecticIntVec g → R} (S : Sys (2 * l) ζ u) (C : Mat g ℤ) (a : SymplecticIntVec g) :
    u ((1 + (32 * l) • C) *ᵥ a) = ζ (32 * l * sp (C *ᵥ a) a) * u a := by
  have : (1 + (32 * l) • C) *ᵥ a = a + (4 * (2 * l)) • ((4 : ℤ) • C *ᵥ a) := by
    rw [add_mulVec, one_mulVec, smul_mulVec]; module
  rw [this, sys_add_even_period S, sp_smul_left]; congr 2; ring

lemma fixed_of_fixed_mod_maximalIdeal (L : ℕ) (hL : Odd L) (S : Sys (2 * L) ζ u) (H : NullNonzeroInEachClass (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : Prim L ζ) (G : Good v L u) {A : Mat g ℤ} (hA : CongPlusMinusOne 32 A) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) : v (κ - 1) < 1 ∧ ∀ a, u (A *ᵥ a) = u a := by
  have L0 : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  wlog h1 : Cong 32 A 1 generalizing A
  · have c := cong_neg (hA.resolve_left h1)
    simpa only [neg_mulVec, S.even] using this (.inl c) (by simpa only [neg_mulVec, S.even] using e) c
  have one : Cong 32 (1 : Mat g ℤ) 1 := fun i j => by simp
  have c := cong_32 hL one h1 (cong_of_valuation_sub_lt_one v L hL S H h2 hl hP G one h1 hκ fun a => by
    rw [one_mulVec, Valuation.map_sub_swap]; exact e a)
  obtain ⟨C, hC⟩ := cong_iff.1 c
  have eA : A = 1 + (32 * L : ℤ) • (-C) := by rw [smul_neg, hC]; push_cast; simp
  have k : ∀ a, v (κ * ζ (32 * L * sp (-C *ᵥ a) a) - 1) < 1 := fun a => by
    obtain ⟨m, hm⟩ := (good_all v S H L0 h2 G a).2
    have := e (a + (2 * L : ℤ) • m)
    rw [eA, kummer_thetaSystem_one_add_smul_mulVec S, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one,
      zeta_congr_of_period S (b := 32 * L * sp (-C *ᵥ a) a)
        (2 * (sp (-C *ᵥ a) m + sp (-C *ᵥ m) a + 2 * L * sp (-C *ᵥ m) m)) (by
          simp only [mulVec_add, mulVec_smul, sp_add_left, sp_add_right, sp_smul_left, sp_smul_right]; ring)] at this
    exact this
  have k0 : v (κ - 1) < 1 := by simpa [S.z0] using k 0
  refine ⟨k0, fun a => ?_⟩
  rw [eA, kummer_thetaSystem_one_add_smul_mulVec S, root_one v (ω := ζ _) hl ?_ ?_, one_mul]
  · rw [← zeta_nat_mul S, ← zper S (sp (-C *ᵥ a) a)]; congr 1; ring
  · have : ∀ ω : F, ω - 1 = κ * ω - 1 - (κ - 1) * ω := fun ω => by ring
    rw [this]
    exact v.map_sub_lt (k a) (by rwa [map_mul, v_zeta v S (by omega), mul_one])

end SiegelZilberPink.ThetaNullArithmetic
