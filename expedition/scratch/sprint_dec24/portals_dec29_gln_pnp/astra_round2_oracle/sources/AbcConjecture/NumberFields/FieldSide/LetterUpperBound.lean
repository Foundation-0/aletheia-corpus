import AbcConjecture.NumberFields.FieldSide.LetterMap
import AbcConjecture.NumberFields.UniformInequality.RelationBounds

noncomputable section
namespace AbcNumberFields.F
open NumberField Module AbcNumberFields.UniformInequality
open AbcFoundations.WittJets.PrimeClasses (ex)

theorem szUp_lp_pow (x : ℤ) : ∀ n : ℕ, lp (x ^ n) ≤ n * lp x
  | 0 => by simp [lp]
  | n + 1 => by
    rw [pow_succ]
    have h1 := lp_mul_le (x ^ n) x
    have h2 := szUp_lp_pow x n
    push_cast
    linarith

theorem szUp_lp_eq (n : ℤ) (hn : n ≠ 0) : lp n = Real.log |(n : ℝ)| := by
  unfold lp
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem szUp_one_le_ex (r : ℕ) (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

set_option maxHeartbeats 1000000 in
theorem letterUpperOf : LetterUpperOf := by
  intro hL F _ _ r hr X R hB hh
  obtain ⟨hX, ha, hb, bc, ba, bb, bnc, gcd, rad, ⟨sa1, sa2, sa3⟩, ⟨sb1, sb2, sb3⟩, ⟨sc1, sc2, sc3⟩,
    ⟨nua1, nua2, nua3⟩, ⟨nub1, nub2, nub3⟩, bzM, auxiliaryProperty⟩ := hB
  obtain ⟨hna, hnb, hnc, hsa, hsb, hM0⟩ := R.hn
  have lmul : ∀ x y : 𝓞 F, lh (x * y) ≤ lh x + lh y := fun x y => (hL F x y).1
  have op_add₂ : ∀ x y : 𝓞 F, lh (x + y) ≤ max (lh x) (lh y) + 1 := fun x y => (hL F x y).2.1
  have lneg : ∀ x : 𝓞 F, lh (-x) = lh x := fun x => (hL F x 0).2.2.1
  have lnn : ∀ x : 𝓞 F, 0 ≤ lh x := fun x => (hL F x 0).2.2.2.1
  have ldv : ∀ x y : 𝓞 F, y ≠ 0 → lh x ≤ lh (x * y) + ((finrank ℚ F : ℝ) - 1) * lh y :=
    fun x y hy => (hL F x y).2.2.2.2.1 hy
  have lnm : ∀ x : 𝓞 F, x ≠ 0 → logNorm x ≤ (finrank ℚ F : ℝ) * lh x :=
    fun x hx => ((hL F x x).2.2.2.2.2.1 hx).2
  have lint : ∀ n : ℤ, lh (n : 𝓞 F) = lp n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have lsub : ∀ x y : 𝓞 F, lh (x - y) ≤ max (lh x) (lh y) + 1 := fun x y => by
    have := op_add₂ x (-y)
    rw [lneg y, ← sub_eq_add_neg] at this
    exact this
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL1 : 1 ≤ lD F := one_le_logDiscriminantSize F
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE : ((bezoutConst (finrank ℚ F) : ℕ) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold bezoutConst; push_cast; ring
  have hcF : ((fieldStageConst (finrank ℚ F) r : ℕ) : ℝ) =
      100 * (((bezoutConst (finrank ℚ F) : ℕ) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    unfold fieldStageConst; push_cast; ring
  set L : ℝ := lD F with hLL
  set H : ℝ := AbcVojtaHyperbolicity.ht X with hHH
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((bezoutConst (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) * L := ⟨_, rfl⟩
  have hd0 : 0 ≤ (finrank ℚ F : ℝ) := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) = r * 1 := by ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left hr3 hr0
      _ = r ^ 4 := by ring
  have hr40 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have hd3 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((finrank ℚ F : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    calc (finrank ℚ F : ℝ) + 1 = ((finrank ℚ F : ℝ) + 1) * 1 := by ring
      _ ≤ ((finrank ℚ F : ℝ) + 1) * ((finrank ℚ F : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((finrank ℚ F : ℝ) + 1) ^ 3 := by ring
  have hE1 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (bezoutConst (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hQ : ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 = (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 + (r : ℝ) ^ 4 := by ring
  have hdr4 : 0 ≤ (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 := mul_nonneg hd0 hr40
  have hrd : (r : ℝ) * (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) := mul_le_mul_of_nonneg_right hr4 hd0
  have tof : ∀ c : ℝ, c ≤ (bezoutConst (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 → c * L ≤ T := fun c hc => by
    rw [hT]; exact mul_le_mul_of_nonneg_right hc hL0
  have tL : 1 * L ≤ T := tof 1 (by linarith)
  have tdL : (finrank ℚ F : ℝ) * L ≤ T := tof (finrank ℚ F : ℝ) (by linarith)
  have trL : (r : ℝ) * L ≤ T := tof r (by linarith)
  have trdL : (r : ℝ) * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have tr4L : (r : ℝ) ^ 4 * L ≤ T := tof _ (by linarith)
  have hrankDegreeBound : (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have tEL : (bezoutConst (finrank ℚ F) : ℝ) * L ≤ T := tof (bezoutConst (finrank ℚ F) : ℝ) (by linarith)
  have hdL : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * L := le_mul_of_one_le_right hd0 hL1
  have t1 : 1 ≤ T := by linarith
  have t3d : 3 * (finrank ℚ F : ℝ) + 1 ≤ 4 * T := by linarith
  have T0 : 0 ≤ T := by linarith
  have h100 : 100 * T ≤ H := by
    have : 100 * T = ((fieldStageConst (finrank ℚ F) r : ℕ) : ℝ) * L := by rw [hcF, hT]; ring
    linarith
  have H0 : 0 ≤ H := by linarith
  have dTH : (finrank ℚ F : ℝ) * T ≤ (finrank ℚ F : ℝ) * H / 100 := by
    have := mul_le_mul_of_nonneg_left (show T ≤ H / 100 by linarith) hd0
    linarith [show (finrank ℚ F : ℝ) * (H / 100) = (finrank ℚ F : ℝ) * H / 100 by ring]
  have hdH : H ≤ (finrank ℚ F : ℝ) * H := le_mul_of_one_le_left H0 hd
  have TdT : T ≤ (finrank ℚ F : ℝ) * T := le_mul_of_one_le_left T0 hd
  have hd1 : 0 ≤ (finrank ℚ F : ℝ) - 1 := by linarith
  have dH0 : 0 ≤ (finrank ℚ F : ℝ) * H := mul_nonneg hd0 H0
  have dT0 : 0 ≤ (finrank ℚ F : ℝ) * T := mul_nonneg hd0 T0
  have hla : lh R.a ≤ H + 6 * T := by linarith
  have hlc : lh R.c ≤ H + 6 * T := by linarith
  have hlb : lh (R.c - R.a) ≤ H + 6 * T := by linarith
  have pM0 : lp R.M₀ ≤ 2 * T := by rw [szUp_lp_eq _ hM0]; linarith
  have ppow : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (finrank ℚ F : ℝ) * L → lp (s ^ r) ≤ T := fun s hs h1 => by
    have h2 := szUp_lp_pow s r
    rw [szUp_lp_eq _ hs] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hr0
    linarith
  have psa : lp (R.sa ^ r) ≤ T := ppow _ hsa nua1
  have psb : lp (R.sb ^ r) ≤ T := ppow _ hsb nub1
  have pn : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L → lp s ≤ T := fun s hs h1 => by
    rw [szUp_lp_eq _ hs]; linarith
  have pna : lp R.na ≤ T := pn _ hna sa1
  have pnb : lp R.nb ≤ T := pn _ hnb sb1
  have pnc : lp R.nc ≤ T := pn _ hnc sc1
  have pm := lp_mul_le
  have pM1 : lp R.M₁ ≤ 5 * T := by
    unfold PointElementBounds.M₁
    have := pm (R.sa ^ r * R.sb ^ r * R.na * R.nb) R.nc
    have := pm (R.sa ^ r * R.sb ^ r * R.na) R.nb
    have := pm (R.sa ^ r * R.sb ^ r) R.na
    have := pm (R.sa ^ r) (R.sb ^ r)
    linarith
  have pμ : lp R.μ ≤ 7 * T := by
    unfold PointElementBounds.μ; have := pm R.M₀ R.M₁; linarith
  have cz : ∀ n : ℤ, n ≠ 0 → (n : 𝓞 F) ≠ 0 := fun n hn => Int.cast_ne_zero.mpr hn
  have ea : (R.na : 𝓞 F) * R.a = R.U * R.a₂ := R.ea
  have eb : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.eb
  have ec : (R.nc : 𝓞 F) * R.c = R.W * R.c₂ := R.ec
  have eM : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.eM
  have hc0 : R.c ≠ 0 := R.hc
  have hU : R.U ≠ 0 := fun h0 => mul_ne_zero (cz _ hna) ha (by rw [ea, h0, zero_mul])
  have hV : R.V ≠ 0 := fun h0 => mul_ne_zero (cz _ hnb) hb (by rw [eb, h0, zero_mul])
  have hW : R.W ≠ 0 := fun h0 => mul_ne_zero (cz _ hnc) hc0 (by rw [ec, h0, zero_mul])
  have lU : lh R.U ≤ H + 7 * T := by
    have : lh R.U ≤ lh R.a + (r : ℝ) ^ 4 * L := sa2 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have lV : lh R.V ≤ H + 7 * T := by
    have : lh R.V ≤ lh (R.c - R.a) + (r : ℝ) ^ 4 * L := sb2 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have lW : lh R.W ≤ H + 7 * T := by
    have : lh R.W ≤ lh R.c + (r : ℝ) ^ 4 * L := sc2 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have lgain : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → lh (∏ j, u j ^ k j) ≤ lh y + (r : ℝ) ^ 4 * L) →
      lh y ≤ H + 6 * T → lh (∏ j, u j ^ (ex r j - 1)) ≤ H + 7 * T := fun u y hs hy => by
    have := hs (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have lu : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → lh (∏ j, u j ^ k j) ≤ lh y + (r : ℝ) ^ 4 * L) →
      lh y ≤ H + 6 * T → ∀ j, lh (u j) ≤ H + 7 * T := fun u y hs hy j => by
    have h1 := hs (fun i => if i = j then 1 else 0) (fun i => by
      split_ifs with hij
      · subst hij; exact szUp_one_le_ex r hr i
      · exact Nat.zero_le _)
    have h2 : (∏ i, u i ^ (if i = j then 1 else 0)) = u j := by
      rw [Finset.prod_eq_single j (fun i _ hij => by simp [hij]) (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    rw [h2] at h1
    linarith
  have lAz : lh (R.a * R.ζ ^ r) ≤ H + 7 * T := by
    have h1 : logNorm R.a / (finrank ℚ F : ℝ) ≤ lh R.a := by
      rw [div_le_iff₀ (by linarith)]; have := lnm R.a ha; linarith
    linarith
  have lBz : lh ((R.c - R.a) * R.ξ ^ r) ≤ H + 7 * T := by
    have h1 : logNorm (R.c - R.a) / (finrank ℚ F : ℝ) ≤ lh (R.c - R.a) := by
      rw [div_le_iff₀ (by linarith)]; have := lnm _ hb; linarith
    linarith
  have ldiv : ∀ s : ℝ, 0 ≤ s → (H + s) / r ≤ H / r + s / 2 := fun s hs => by
    rw [add_div]
    have : s / r ≤ s / 2 := div_le_div_of_nonneg_left hs (by norm_num) hr2
    linarith
  have lal : lh (letterMap R FieldLetter.al) ≤ H / r + 4 * T := by
    show lh R.α ≤ _
    have h1 : lh R.a / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hla hr0
    have := ldiv (6 * T) (by linarith)
    linarith
  have lbe : lh (letterMap R FieldLetter.be) ≤ H / r + 4 * T := by
    show lh R.β ≤ _
    have h1 : lh (R.c - R.a) / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hlb hr0
    have := ldiv (6 * T) (by linarith)
    linarith
  have la0 : lh (letterMap R FieldLetter.a0) ≤ H + 18 * T := by
    have e : letterMap R FieldLetter.a0 = ((R.μ * (R.sb ^ r * R.nb * R.nc * R.na) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      show (R.μ : 𝓞 F) * R.U * R.a₁ = _
      unfold PointElementBounds.a₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.sb : 𝓞 F) ^ r * R.nb * R.nc)) * ea
    rw [e]
    have h1 := lmul ((R.μ * (R.sb ^ r * R.nb * R.nc * R.na) : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.sb ^ r * R.nb * R.nc * R.na)
    have := pm (R.sb ^ r * R.nb * R.nc) R.na
    have := pm (R.sb ^ r * R.nb) R.nc
    have := pm (R.sb ^ r) R.nb
    linarith
  have lb0 : lh (letterMap R FieldLetter.b0) ≤ H + 18 * T := by
    have e : letterMap R FieldLetter.b0 = ((R.μ * (R.sa ^ r * R.na * R.nc * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      show (R.μ : 𝓞 F) * R.V * R.b₁ = _
      unfold PointElementBounds.b₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.sa : 𝓞 F) ^ r * R.na * R.nc)) * eb
    rw [e]
    have h1 := lmul ((R.μ * (R.sa ^ r * R.na * R.nc * R.nb) : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.sa ^ r * R.na * R.nc * R.nb)
    have := pm (R.sa ^ r * R.na * R.nc) R.nb
    have := pm (R.sa ^ r * R.na) R.nc
    have := pm (R.sa ^ r) R.na
    linarith
  have labc : ∀ y : 𝓞 F, lh y ≤ H + 6 * T → lh ((R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y) ≤ H + 18 * T := fun y hy => by
    have e : (R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y = ((R.μ * R.M₁ : ℤ) : 𝓞 F) * y := by push_cast; ring
    rw [e]
    have h1 := lmul ((R.μ * R.M₁ : ℤ) : 𝓞 F) y
    rw [lint] at h1
    have := pm R.μ R.M₁
    linarith
  have lA : lh (letterMap R FieldLetter.a) ≤ H + 18 * T := labc _ hla
  have lB : lh (letterMap R FieldLetter.b) ≤ H + 18 * T := labc _ hlb
  have lC : lh (letterMap R FieldLetter.c) ≤ H + 18 * T := labc _ hlc
  have lm : lh (letterMap R FieldLetter.m) ≤ 14 * T := by
    show lh ((R.μ : 𝓞 F) ^ 2) ≤ _
    rw [pow_two]
    have := lmul (R.μ : 𝓞 F) (R.μ : 𝓞 F)
    rw [lint] at this
    linarith
  have la2 : lh (R.ζ ^ r * R.a₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ζ ^ r * R.a₂ * R.U = (R.na : 𝓞 F) * (R.a * R.ζ ^ r) := by
      linear_combination (-(R.ζ ^ r)) * ea
    have h1 := ldv (R.ζ ^ r * R.a₂) R.U hU
    rw [e] at h1
    have h2 := lmul (R.na : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left lU hd1
    linarith
  have lb2 : lh (R.ξ ^ r * R.b₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ξ ^ r * R.b₂ * R.V = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      linear_combination (-(R.ξ ^ r)) * eb
    have h1 := ldv (R.ξ ^ r * R.b₂) R.V hV
    rw [e] at h1
    have h2 := lmul (R.nb : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left lV hd1
    linarith
  have lc2 : lh R.c₂ ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₂ * R.W = (R.nc : 𝓞 F) * R.c := by linear_combination (-1 : 𝓞 F) * ec
    have h1 := ldv R.c₂ R.W hW
    rw [e] at h1
    have h2 := lmul (R.nc : 𝓞 F) R.c
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left lW hd1
    linarith
  have la1 : lh R.a₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.a₁ = ((R.sb ^ r * R.nb * R.nc : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) := by
      unfold PointElementBounds.a₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.sb ^ r * R.nb * R.nc : ℤ) : 𝓞 F) (R.ζ ^ r * R.a₂)
    rw [lint] at h1
    have := pm (R.sb ^ r * R.nb) R.nc
    have := pm (R.sb ^ r) R.nb
    linarith
  have lb1 : lh R.b₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.b₁ = ((R.sa ^ r * R.na * R.nc : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) := by
      unfold PointElementBounds.b₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.sa ^ r * R.na * R.nc : ℤ) : 𝓞 F) (R.ξ ^ r * R.b₂)
    rw [lint] at h1
    have := pm (R.sa ^ r * R.na) R.nc
    have := pm (R.sa ^ r) R.na
    linarith
  have lc1 : lh R.c₁ ≤ (finrank ℚ F : ℝ) * H + 12 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₁ = ((R.sa ^ r * R.sb ^ r * R.na * R.nb : ℤ) : 𝓞 F) * R.c₂ := by
      unfold PointElementBounds.c₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.sa ^ r * R.sb ^ r * R.na * R.nb : ℤ) : 𝓞 F) R.c₂
    rw [lint] at h1
    have := pm (R.sa ^ r * R.sb ^ r * R.na) R.nb
    have := pm (R.sa ^ r * R.sb ^ r) R.na
    have := pm (R.sa ^ r) (R.sb ^ r)
    linarith
  have ls0 : lh R.s₀ ≤ (finrank ℚ F : ℝ) * H + 7 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := mul_le_mul_of_nonneg_left hlc hd0
    linarith only [auxiliaryProperty, h1, tEL, TdT]
  have lt0 : lh R.t₀ ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) := by linear_combination eM
    have h1 := ldv R.t₀ R.c hc0
    rw [e] at h1
    have h2 := op_add₂ (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [lint, lneg] at h2
    have h3 := lmul R.s₀ R.a
    have h4 : max (lp R.M₀) (lh (R.s₀ * R.a)) ≤ lp R.M₀ + lh (R.s₀ * R.a) :=
      max_le (by linarith [lnn (R.s₀ * R.a)]) (by linarith [lp_nonneg R.M₀])
    have h5 := mul_le_mul_of_nonneg_left hlc hd1
    linarith
  have lst : lh (R.s₀ + R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 17 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := op_add₂ R.s₀ R.t₀
    have h2 : max (lh R.s₀) (lh R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) lt0
    linarith
  have lpsi : lh (letterMap R FieldLetter.psi) ≤ 3 * H + 21 * T := by
    show lh R.φ ≤ _
    unfold PointElementBounds.φ
    have h1 := lgain R.ua R.a sa2 hla
    have h2 := lgain R.ub (R.c - R.a) sb2 hlb
    have h3 := lgain R.uc R.c sc2 hlc
    have := lmul ((∏ j, R.ua j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1))) (∏ j, R.uc j ^ (ex r j - 1))
    have := lmul (∏ j, R.ua j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
    linarith
  have lq0 : lh (letterMap R (FieldLetter.q 0)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := by
    show lh (R.t₀ * R.b₁ * R.c₁) ≤ _
    have := lmul (R.t₀ * R.b₁) R.c₁
    have := lmul R.t₀ R.b₁
    linarith
  have lq1 : lh (letterMap R (FieldLetter.q 1)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show lh ((R.s₀ + R.t₀) * R.a₁ * R.c₁) ≤ _
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.c₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    linarith
  have lq2 : lh (letterMap R (FieldLetter.q 2)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show lh (R.t₀ * R.b₁ * R.a₁ - (R.s₀ + R.t₀) * R.a₁ * R.b₁) ≤ _
    have h1 := lsub (R.t₀ * R.b₁ * R.a₁) ((R.s₀ + R.t₀) * R.a₁ * R.b₁)
    have := lmul (R.t₀ * R.b₁) R.a₁
    have := lmul R.t₀ R.b₁
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.b₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    have h2 : max (lh (R.t₀ * R.b₁ * R.a₁)) (lh ((R.s₀ + R.t₀) * R.a₁ * R.b₁)) ≤
        4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) (by linarith)
    linarith
  have lua := lu R.ua R.a sa2 hla
  have lub := lu R.ub (R.c - R.a) sb2 hlb
  have luc := lu R.uc R.c sc2 hlc
  have hHr : H / r ≤ H := div_le_self H0 (by linarith)
  have hcfT : ((fieldStageConst (finrank ℚ F) r : ℕ) : ℝ) * L = 100 * T := by rw [hcF, hT]; ring
  refine ⟨fun x => ?_, fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · rcases x with i | i | ⟨v, j⟩
    · fin_cases i
      · exact le_trans lal (by linarith)
      · exact le_trans lbe (by linarith)
      · exact le_trans la0 (by linarith)
      · exact le_trans lb0 (by linarith)
      · exact le_trans lA (by linarith)
      · exact le_trans lB (by linarith)
      · exact le_trans lC (by linarith)
      · exact le_trans lm (by linarith)
      · exact le_trans (lt0 : lh (letterMap R FieldLetter.s) ≤ _) (by linarith)
      · exact le_trans (lst : lh (letterMap R FieldLetter.t) ≤ _) (by linarith)
      · exact le_trans lpsi (by linarith)
    · fin_cases i
      · exact le_trans lq0 (by linarith)
      · exact le_trans lq1 (by linarith)
      · exact le_trans lq2 (by linarith)
    · fin_cases v
      · exact le_trans (lua j : lh (letterMap R (FieldLetter.u 0 j)) ≤ _) (by linarith)
      · exact le_trans (lub j : lh (letterMap R (FieldLetter.u 1 j)) ≤ _) (by linarith)
      · exact le_trans (luc j : lh (letterMap R (FieldLetter.u 2 j)) ≤ _) (by linarith)
  · rw [hcfT]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rw [hcfT]; linarith
  · rw [hcfT]; linarith
  · rw [hcfT]; linarith

end AbcNumberFields.F
