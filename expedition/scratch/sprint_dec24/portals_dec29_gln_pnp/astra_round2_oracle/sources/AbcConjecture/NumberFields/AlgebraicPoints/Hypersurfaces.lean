import AbcConjecture.NumberFields.AlgebraicPoints.PairStatements

noncomputable section
namespace AbcNumberFields.Points
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open AbcNumberFields.DegreeFree
open AbcNumberFields.DegreeFree.Vojta
private theorem sum_natAbs_coeff_pderiv_le {ι : Type} (P : MvPolynomial ι ℤ) (i : ι) :
    ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs ≤
      P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  have hinj : Function.Injective fun a : ι →₀ ℕ => a + Finsupp.single i 1 :=
    add_left_injective _
  have hmem : ∀ a ∈ (pderiv i P).support, a + Finsupp.single i 1 ∈ P.support := by
    intro a ha
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    intro h
    rw [coeff_pderiv, h, zero_mul] at ha
    exact ha rfl
  calc ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs
      ≤ ∑ a ∈ (pderiv i P).support,
          P.totalDegree * (P.coeff (a + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hdeg := le_totalDegree (hmem a ha)
        set b : ι →₀ ℕ := a + Finsupp.single i 1 with hb
        have hi : b i ≤ b.sum fun _ e => e := by
          by_cases h : i ∈ b.support
          · exact Finset.single_le_sum (f := fun j => b j) (fun _ _ => Nat.zero_le _) h
          · simp [Finsupp.notMem_support_iff.mp h]
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        gcongr
        have : ((a i : ℤ) + 1).natAbs = b i := by simp [hb]; omega
        rw [this]
        exact hi.trans hdeg
    _ = P.totalDegree * ∑ b ∈ (pderiv i P).support.image fun a => a + Finsupp.single i 1,
          (P.coeff b).natAbs := by
        rw [← Finset.mul_sum, Finset.sum_image fun a _ b _ h => hinj h]
    _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        gcongr
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact hmem a ha

private theorem bounded_pderiv {ι : Type} {g N : ℕ} {P : MvPolynomial ι ℤ}
    (hP : P.IsHomogeneous N) (hb : Bounded g P) (i : ι) : Bounded (3 * g) (pderiv i P) := by
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  refine ⟨?_, ?_⟩
  · by_cases h0 : P = 0
    · simp [h0]
    · have := hP.totalDegree h0
      have := hP.pderiv (i := i) |>.totalDegree_le
      have := hb.1
      omega
  · calc _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs :=
          sum_natAbs_coeff_pderiv_le P i
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hb.1.trans hg.le) hb.2
      _ ≤ 2 ^ (3 * g) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem bounded_mono {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e')
    (hH : Bounded e H) : Bounded e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem sixteen_mul_tower_le {k : ℕ} (hk : 1 ≤ k) :
    16 * tower 3 k ≤ tower 3 (k + 1) := by
  have ht : tower 3 k = 2 ^ 2 ^ 2 ^ k := rfl
  have ht' : tower 3 (k + 1) = 2 ^ (2 ^ 2 ^ k) ^ 2 := by
    change 2 ^ 2 ^ 2 ^ (k + 1) = _
    rw [pow_succ, pow_mul]
  set t := 2 ^ 2 ^ k with htdef
  have h4 : 4 ≤ t := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ t := Nat.pow_le_pow_right (by norm_num) this
  rw [ht, ht']
  calc 16 * 2 ^ t = 2 ^ (t + 4) := by rw [pow_add]; ring
    _ ≤ 2 ^ t ^ 2 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem tower_three_mono {k l : ℕ} (h : k ≤ l) : tower 3 k ≤ tower 3 l := by
  change 2 ^ 2 ^ 2 ^ k ≤ 2 ^ 2 ^ 2 ^ l
  exact Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h))

private theorem le_tower_three {k y : ℕ} (h : y ≤ 2 ^ k) : 2 ^ y ≤ tower 3 k := by
  change 2 ^ y ≤ 2 ^ 2 ^ 2 ^ k
  exact Nat.pow_le_pow_right (by norm_num) (h.trans
    (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le))

private theorem arg_le (u : ℕ) (hu : 1 ≤ u) :
    10 ^ 15 * ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 + 1 ≤ 10 ^ 26 * u ^ 30 := by
  have h1 : 4 * u ^ 2 + 1 ≤ 5 * u ^ 2 := by nlinarith [Nat.one_le_pow 2 u hu]
  have h6 : 1 ≤ u ^ 6 := Nat.one_le_pow 6 u hu
  have h2 : (4 * u ^ 2 + 1) ^ 3 + 1 ≤ 126 * u ^ 6 := by
    have := Nat.pow_le_pow_left h1 3
    have e : (5 * u ^ 2) ^ 3 = 125 * u ^ 6 := by ring
    omega
  have h3 : ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 ≤ 126 ^ 5 * u ^ 30 := by
    have := Nat.pow_le_pow_left h2 5
    have e : (126 * u ^ 6) ^ 5 = 126 ^ 5 * u ^ 30 := by ring
    omega
  have h30 : 1 ≤ u ^ 30 := Nat.one_le_pow 30 u hu
  nlinarith

private theorem small_le_arg (u : ℕ) (hu : 1 ≤ u) :
    270 * u ^ 3 + u + 63 ≤ 10 ^ 15 * ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 := by
  have hk : u ≤ (4 * u ^ 2 + 1) ^ 3 + 1 := by
    have : u ≤ 4 * u ^ 2 + 1 := by nlinarith
    have : 4 * u ^ 2 + 1 ≤ (4 * u ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have h5 : u ^ 3 ≤ ((4 * u ^ 2 + 1) ^ 3 + 1) ^ 5 :=
    (Nat.pow_le_pow_left hk 3).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h3 : u ≤ u ^ 3 := Nat.le_self_pow (by norm_num) _
  have h1 : 1 ≤ u ^ 3 := Nat.one_le_pow 3 u hu
  nlinarith

private theorem iterate_fair_le_tower (hlaws : PolyDominatingIterateLaws) {u k : ℕ} (hk : u + 63 ≤ k) :
    (fair 0)^[9] u ≤ tower 3 k := by
  have h : (fair 0)^[9] u ≤ (u + 2) ^ 11 ^ 18 := by
    simpa using (hlaws 0).2.1 9 u
  refine h.trans ?_
  have hu2 : u + 2 ≤ 2 ^ (u + 1) := Nat.lt_two_pow_self
  have h63 : 11 ^ 18 ≤ 2 ^ 63 := by norm_num
  calc (u + 2) ^ 11 ^ 18 ≤ (2 ^ (u + 1)) ^ 11 ^ 18 := Nat.pow_le_pow_left hu2 _
    _ = 2 ^ ((u + 1) * 11 ^ 18) := by rw [← pow_mul]
    _ ≤ tower 3 k := by
        refine le_tower_three ?_
        calc (u + 1) * 11 ^ 18 ≤ 2 ^ u * 2 ^ 63 := Nat.mul_le_mul Nat.lt_two_pow_self h63
          _ = 2 ^ (u + 63) := by rw [pow_add]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

private theorem constants_le (hlaws : PolyDominatingIterateLaws) (g : ℕ) :
    2 * (tower 3 (10 ^ 15 * ((4 * (g + 1) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1 + (fair 0)^[9] (g + 1) + 1 +
      2 ^ (10 * (3 * g + 2) ^ 3)) ≤ tower 3 (10 ^ 26 * (g + 1) ^ 30) := by
  have hA1 := arg_le (g + 1) (by omega)
  have hAs := small_le_arg (g + 1) (by omega)
  have hC : 10 * (3 * g + 2) ^ 3 ≤ 270 * (g + 1) ^ 3 := by
    have := Nat.pow_le_pow_left (by omega : 3 * g + 2 ≤ 3 * (g + 1)) 3
    have e : (3 * (g + 1)) ^ 3 = 27 * (g + 1) ^ 3 := by ring
    omega
  generalize 10 ^ 15 * ((4 * (g + 1) ^ 2 + 1) ^ 3 + 1) ^ 5 = A at hA1 hAs ⊢
  generalize 10 ^ 26 * (g + 1) ^ 30 = B at hA1 ⊢
  generalize 10 * (3 * g + 2) ^ 3 = c at hC ⊢
  have hGu : (fair 0)^[9] (g + 1) ≤ tower 3 A := iterate_fair_le_tower hlaws (by omega)
  have hCE : 2 ^ c ≤ tower 3 A :=
    le_tower_three ((show c ≤ A by omega).trans Nat.lt_two_pow_self.le)
  have hEB : 16 * tower 3 A ≤ tower 3 B :=
    (sixteen_mul_tower_le (by omega)).trans (tower_three_mono (by omega))
  have hE1 : 1 ≤ tower 3 A := Nat.one_le_two_pow
  omega

private theorem two_mul_threshold_add_le (hS : ScaleLossLaws) (F : Type) [Field F] [NumberField F]
    {A C T : ℕ} (h : 2 * (A + C) ≤ T) : 2 * (threshold A F + (C : ℝ)) ≤ threshold T F := by
  obtain ⟨-, hs⟩ := hS F
  obtain ⟨-, hA, hmono⟩ := hs A
  obtain ⟨h1, hT, -⟩ := hs T
  have hAT : scaleLoss A F ≤ scaleLoss T F := hmono T (by omega)
  rw [hA, hT]
  have hcast : 2 * ((A : ℝ) + C) ≤ T := by exact_mod_cast h
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hAT hA0, mul_le_mul_of_nonneg_left h1 hC0,
    mul_le_mul_of_nonneg_right hcast (zero_le_one.trans h1)]

theorem hypersurfaceOf : HypersurfaceOf := by
  intro hS hlaws hplaces hquot hgrad hforms hframes g n N Φ hN hΦ hb hsm F _ _ x hx h0
  classical
  have hΦ0 : Φ ≠ 0 := by
    rintro rfl
    have := congrFun (hsm 1 fun i => by simp) none
    simp at this
  have hNg : N ≤ g := (hΦ.totalDegree hΦ0).symm.le.trans hb.1
  have hstep : Step 0 (fair 0) (fair 0)^[9] := ⟨(hlaws 0).1, fun _ => le_rfl⟩
  have hG : Monotone (fair 0)^[9] := (hlaws 0).1.1.iterate 9
  have hgb := hgrad hS _ _ hG (hplaces 0 _ _ hstep) (hquot hS _ hframes) g n N Φ (by omega)
    hΦ hb F x hx h0
  have hc := constants_le hlaws g
  beta_reduce at hgb ⊢
  generalize tower 3 (10 ^ 15 * ((4 * (g + 1) ^ 2 + 1) ^ 3 + 1) ^ 5) = E at hgb hc
  generalize (fair 0)^[9] (g + 1) = K at hgb hc
  generalize tower 3 (10 ^ 26 * (g + 1) ^ 30) = T at hc ⊢
  rcases hgb with ⟨H, k, hH0, hHk, hHb, hHx⟩ | hgb
  · refine Or.inl ⟨H, k, hH0, hHk, bounded_mono ?_ hHb, hHx⟩
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ two_pos) |>.trans hc
  right
  have hfh := hforms (3 * g) (N - 1) (Option (Fin n)) (Option (Fin n)) (fun i => pderiv i Φ)
    (by simp; omega) (fun i => ⟨hΦ.pderiv, bounded_pderiv hΦ hb i⟩) hsm F x
  beta_reduce at hfh
  have hx0 := logHeight_nonneg x
  have hN1 : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
  have hNh := mul_le_mul_of_nonneg_right hN1 hx0
  generalize 2 ^ (10 * (3 * g + 2) ^ 3) = C at hfh hc
  have hthr := two_mul_threshold_add_le hS F hc
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hdt := mul_le_mul_of_nonneg_left hthr hd
  nlinarith

end AbcNumberFields.Points
