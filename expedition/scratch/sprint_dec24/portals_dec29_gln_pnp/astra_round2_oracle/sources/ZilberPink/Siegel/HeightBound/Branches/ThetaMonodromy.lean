import ZilberPink.Siegel.HeightBound.EquationStatements
import ZilberPink.Siegel.GaloisAction.MarkingsExistence
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.R
open Matrix Complex Filter Topology SiegelZilberPink.ThetaGaloisAction
open SiegelZilberPink.AxSchanuelOnArc (UpperHalfPlaneSet₃)
variable {g : ℕ}

theorem thetaNulls_eq_complexTheta (l : ℕ) (τ : Pt g) (a : SymplecticIntVec g) : uC (2 * l) τ a = thC τ (((4 * l : ℕ) : ℂ)⁻¹ • cz a) := by
  rw [← th_div, uC]; congr 1; ext i; push_cast; ring
theorem ev_Hc : ∀ᶠ u in comap im atTop, u ∈ UpperHalfPlaneSet₃ := (eventually_gt_atTop (0 : ℝ)).comap im
theorem ne_top : (comap im atTop).NeBot := Filter.NeBot.comap_of_surj inferInstance im_surjective
theorem exists_int_of_asymptoticExpAtImInfty_shift {f : ℂ → ℂ} {q : ℚ} (h : AsymptoticExpAtImInfty f q) (n : ℕ) {a : ℂ} (H : ∀ u ∈ UpperHalfPlaneSet₃, f u = ex a * f (u + n)) :
    ∃ w : ℤ, a + q * n = w := by
  obtain ⟨c, hc, h⟩ := h
  have := ne_top
  have h1 : Tendsto (fun u : ℂ => u + n) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have h2 := (h.comp h1).const_mul (ex (a + q * n))
  refine ex_eq_one (mul_right_cancel₀ hc ((tendsto_nhds_unique_of_eventuallyEq h2 h ?_).trans (one_mul c).symm))
  filter_upwards [ev_Hc] with u hu
  have := ex_ne (q * n)
  rw [Function.comp, H u hu, mul_add, ex_add, ex_add]; field_simp

theorem kummerThetaBranchMonodromy_of_lieLemmas (l1 : L1) (l2 : L2) : KummerThetaBranchMonodromy := by
  rintro g M ⟨h16, ⟨𝒯, ⟨hM, -⟩, -⟩, -⟩ c₀ τ z R e l s₀ N s hl hMl - - hR hN0 hsp hτ hz hN ha
  obtain ⟨N₀, hR0⟩ : ∃ N₀, R.1 = 1 + N₀ := ⟨R.1 - 1, by abel⟩
  have hχ := chi_cong l1 (N := 2) (Or.inl hR)
  rw [hR0, add_sub_cancel_left] at hN0 hsp ⊢
  have hH : ∀ u ∈ UpperHalfPlaneSet₃, ∀ n : ℕ, u + n ∈ UpperHalfPlaneSet₃ := fun u hu n => by simpa [UpperHalfPlaneSet₃] using hu
  have it : ∀ u ∈ UpperHalfPlaneSet₃, ∀ n : ℕ, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, thC (τ u) y =
      κ * thC (τ (u + (n * e : ℕ))) (y + (n : ℂ) • mc N₀ *ᵥ y) := fun u hu n => by
    induction n with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ n ih =>
      obtain ⟨κ, hκ, h⟩ := ih
      obtain ⟨a, -, b, -⟩ := hτ _ (hH u hu (n * e))
      obtain ⟨κ', hκ', h'⟩ := th_act l1 l2 R a hχ
      refine ⟨κ * κ', mul_ne_zero hκ hκ', fun y => ?_⟩
      rw [h, h', ← b, mul_assoc, hR0, map_add, map_one, add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec,
        ← map_mul, hN0, map_zero, zero_mulVec, smul_zero, add_zero, Nat.cast_succ n, add_smul, one_smul, add_assoc y,
        add_assoc u]
      congr 4; push_cast; ring
  obtain ⟨j, hj⟩ := exists_int_of_asymptoticExpAtImInfty_shift hz e (a := 0) fun u hu => by rw [ex_zero, one_mul, (hτ u hu).2.2.2]
  obtain ⟨M', rfl⟩ : ∃ M', M = 4 * M' := (Dvd.dvd.trans ⟨4, rfl⟩ h16 : 4 ∣ M)
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hM0 : (M' : ℂ) ≠ 0 := by exact_mod_cast (by omega : M' ≠ 0)
  have := Fact.mk hl
  have nz : ∀ n : ℕ, 0 < n → n < l → (n : ZMod l) ≠ 0 := fun n a b h =>
    absurd (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)
  have h2 : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz 2 two_pos (by omega)
  set W := s • N₀ - (-(2 * j)) • N with hW
  have key : ∀ a : SymplecticIntVec g, ((sp (W *ᵥ a) a : ℤ) : ZMod l) = 0 := fun a => by
    obtain ⟨η, D, k, q, hD, hq, hDq, b, t, ht, hQ⟩ := ha a
    set X := (4 : ℤ) • a + (2 * l : ℤ) • η with hX
    obtain ⟨w, hw⟩ := exists_int_of_asymptoticExpAtImInfty_shift hq (2 * (4 * M') ^ 2 * l * e) (a := M' ^ 2 * sp (N₀ *ᵥ X) X / l) fun u hu => by
      obtain ⟨κ, hκ, h⟩ := it u hu (2 * (4 * M') ^ 2 * l)
      have Dt := datum l1 (hτ _ (hH u hu (2 * (4 * M') ^ 2 * l * e))).1
      have hy := lev_mem hM fun j => ((c₀ j : ℕ) : ℤ)
      have e1 : ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • mc N₀ *ᵥ (((4 * l : ℕ) : ℂ)⁻¹ • cz X) =
          (2 : ℂ) • ((4 * M' ^ 2 : ℕ) : ℂ) • cz (N₀ *ᵥ X) := by
        rw [mulVec_smul, mc_mulVec_cz, smul_smul, smul_smul]; congr 1; push_cast; field_simp
      have e2 : ∀ y : SymplecticIndex g → ℂ, ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • y =
          (2 * (4 * M' : ℕ) : ℂ) • (l : ℂ) • ((4 * M' : ℕ) : ℂ) • y := fun y => by
        rw [smul_smul, smul_smul]; congr 1; push_cast; ring
      simp only [un, thetaNulls_eq_complexTheta, thetaNull_eq_complexTheta]
      rw [h, h, mul_div_mul_left _ _ hκ, e1, Dt.law2 (natCast_smul_mem_integralVectors _ (cz_mem_integralVectors _)), e2,
        Dt.per hy (natCast_smul_mem_integralVectors l (smul_intMatrix_mulVec_mem_integralVectors _ hy)), mul_div_assoc, bilinearForm_smul_left, om_smul_right₂, om, mc_mulVec_cz, cz_dotProduct_cz]
      congr 2
      rw [sp]; generalize (N₀ *ᵥ X) ⬝ᵥ _ = p
      push_cast; field_simp
    have hDq' : (D : ℂ) * q = k * s₀ := by exact_mod_cast hDq
    have e1 : D * M' ^ 2 * sp (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j = D * l * w := by
      have : (D * M' ^ 2 * sp (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j : ℂ) = D * l * w := by
        push_cast at hw; field_simp at hw
        linear_combination D * hw - 32 * M' ^ 2 * l ^ 2 * k * hj - 32 * M' ^ 2 * l ^ 2 * e * hDq'
      exact_mod_cast this
    have e2 : t * M' ^ 2 * (s * sp (N₀ *ᵥ X) X + 32 * j * sp (N *ᵥ a) a) = l * (w * t * s - 32 * M' ^ 2 * j * b) :=
      mul_left_cancel₀ (by exact_mod_cast hD.ne' : (D : ℤ) ≠ 0) (by
        linear_combination t * s * e1 - 32 * M' ^ 2 * j * hQ)
    have e3 := congrArg (Int.cast : ℤ → ZMod l) e2
    have e4 : ((sp (N₀ *ᵥ X) X : ℤ) : ZMod l) = 16 * sp (N₀ *ᵥ a) a := by
      simp only [hX, sp, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat]
      ring
    have e5 : sp (W *ᵥ a) a = s * sp (N₀ *ᵥ a) a + 2 * j * sp (N *ᵥ a) a := by
      simp only [hW, sp, sub_mulVec, smul_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat, Int.cast_pow, e4,
      zero_mul] at e3
    have ht' : (t : ZMod l) ≠ 0 := fun h => ht ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht' (pow_ne_zero 2 (nz M' (by omega) (by omega))))
      (pow_ne_zero 4 h2)) ?_
    rw [e5]; push_cast; linear_combination e3
  set S := Wᵀ * J (Fin g) ℤ with hS
  have s1 : ∀ a : SymplecticIntVec g, ((a ⬝ᵥ S *ᵥ a : ℤ) : ZMod l) = 0 := fun a => by
    rw [← key a, sp, hS, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s2 : S - Sᵀ = (2 * j) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) := by
    have : N₀ᵀ * J (Fin g) ℤ = -(J (Fin g) ℤ * N₀) := eq_neg_of_add_eq_zero_left hsp
    simp only [hS, hW, transpose_mul, transpose_transpose, J_transpose, transpose_sub, transpose_smul, sub_mul,
      smul_mul_assoc, neg_mul, mul_neg, neg_neg, transpose_neg, this]
    module
  have s3 : rho l S = 0 := by
    ext i i'
    have a1 := s1 (Pi.single i 1)
    have a2 := s1 (Pi.single i' 1)
    have a3 := s1 (Pi.single i 1 + Pi.single i' 1)
    have a4 := congrArg (Int.cast : ℤ → ZMod l) (congrFun (congrFun s2 i) i')
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hN i i')] at a4
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, one_mul, col_apply,
      Int.cast_add, Matrix.sub_apply, transpose_apply, Int.cast_sub] at a1 a2 a3 a4
    refine mul_left_cancel₀ h2 ?_
    rw [rho_apply, Matrix.zero_apply]
    linear_combination a3 - a1 - a2 + a4
  refine ⟨-(2 * j), fun i i' => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
  have s4 : rho l (S * J (Fin g) ℤ) = 0 := by rw [map_mul, s3, zero_mul]
  rw [hS, mul_assoc, J_squared, mul_neg, mul_one, map_neg, neg_eq_zero] at s4
  exact congrFun (congrFun s4 i') i

end SiegelZilberPink.SiegelHeightBound.R
