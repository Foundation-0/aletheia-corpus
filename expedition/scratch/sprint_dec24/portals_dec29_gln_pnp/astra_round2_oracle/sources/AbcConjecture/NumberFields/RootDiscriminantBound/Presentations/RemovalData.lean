import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module
open scoped nonZeroDivisors

section Sizes
variable (F : Type) [Field F] [NumberField F]

private lemma house_le_of_places {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma one_le_abs_discr : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma logRootDisc_nonneg : 0 ≤ logRootDisc F :=
  div_nonneg (Real.log_nonneg (one_le_abs_discr F)) (Nat.cast_nonneg _)

private lemma exp_differentSize :
    Real.exp (differentSize F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDisc F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold differentSize coverRadius
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * logRootDisc F = logRootDisc F + logRootDisc F by ring, Real.exp_add]
  ring

private lemma one_le_differentSize : 1 ≤ differentSize F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * logRootDisc F) :=
    Real.one_le_exp (by linarith [logRootDisc_nonneg F])
  have h6 : (6 : ℝ) ≤ Real.exp (differentSize F) := by
    rw [exp_differentSize]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma coverRadius_le_exp : coverRadius F ≤ Real.exp (differentSize F) := by
  rw [exp_differentSize]
  unfold coverRadius
  have h1 : Real.exp (logRootDisc F) ≤ Real.exp (2 * logRootDisc F) :=
    Real.exp_le_exp.mpr (by linarith [logRootDisc_nonneg F])
  have h2 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := by positivity
  nlinarith [Real.exp_pos (logRootDisc F)]

private lemma exists_small_different : ∃ δ : 𝓞 F, δ ≠ 0 ∧ δ ∈ differentIdeal ℤ (𝓞 F) ∧
    house (δ : F) ≤ Real.exp (differentSize F) := by
  classical
  have hne : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot
  set I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 _ hne with hI
  set d := finrank ℚ F with hd_def
  have hd : 0 < d := finrank_pos
  set D : ℝ := |(discr F : ℝ)| with hD_def
  have hD : 1 ≤ D := one_le_abs_discr F
  set t : ℝ := 3 * Real.exp (2 * logRootDisc F) with ht_def
  have ht0 : 0 ≤ t := by positivity
  have htd : t ^ d = 3 ^ d * D ^ 2 := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h2 : (d : ℝ) * (2 * logRootDisc F) = Real.log (D ^ 2) := by
      rw [Real.log_pow]
      unfold logRootDisc
      rw [← hd_def, ← hD_def]
      field_simp
      push_cast
      ring
    rw [ht_def, mul_pow, ← Real.exp_nat_mul, h2, Real.exp_log (by positivity)]
  have hN : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) = D := by
    rw [hI, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F]
    simp [hD_def, Nat.cast_natAbs]
  have hmk : mixedEmbedding.minkowskiBound F I ≤ ENNReal.ofReal (D * D * 2 ^ d) := by
    rw [mixedEmbedding.minkowskiBound,
      mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      mixedEmbedding.volume_fundamentalDomain_latticeBasis, NumberField.mixedEmbedding.finrank,
      hN, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← hd_def]
    gcongr
    calc _ ≤ (1 : ENNReal) * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal) := by
          gcongr
          exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      _ ≤ ENNReal.ofReal D := by
          rw [one_mul, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set tN : NNReal := ⟨t, ht0⟩ with htN
  have hvol : ENNReal.ofReal (t ^ d) ≤
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => tN) := by
    rw [mixedEmbedding.convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← hd_def]
    calc ENNReal.ofReal (t ^ d) = ((tN : ENNReal) ^ d) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
          rfl
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor F)
  have hlt : mixedEmbedding.minkowskiBound F I <
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => tN) := by
    refine lt_of_le_of_lt hmk (lt_of_lt_of_le ?_ hvol)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), htd]
    have h23 : (2 : ℝ) ^ d < 3 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne'
    have hD2 : 0 < D * D := by positivity
    nlinarith
  obtain ⟨a, ha, ha0, hlt'⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt F I hlt
  rw [hI, Units.val_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨δ, hδ, rfl⟩ := ha
  refine ⟨δ, ?_, hδ, ?_⟩
  · rintro rfl
    simp at ha0
  · have h1 : house (algebraMap (𝓞 F) F δ) ≤ t := house_le_of_places F fun w => (hlt' w).le
    refine h1.trans ?_
    rw [exp_differentSize, ht_def]
    have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hd)
    nlinarith [Real.exp_pos (2 * logRootDisc F)]

private lemma finrank_le_two_pow : finrank ℚ F ≤ 2 ^ digits F :=
  (Nat.le_pow_clog one_lt_two _).trans
    (Nat.pow_le_pow_right (by norm_num) (by unfold digits; omega))

private lemma two_le_digits : 2 ≤ digits F := by
  unfold digits; omega

end Sizes

section Bounds

private lemma flag_count_le {m n r g : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (r + 1) ^ m ≤ (10 * g) ^ n :=
    (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) hm)
  have h2 : m ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hm 4
  have h3 : n ≤ (10 * n) ^ n := (by omega : n ≤ 10 * n).trans (Nat.le_self_pow (by omega) _)
  have h4 : (100 * n * g) ^ (n + 3) = (10 * g) ^ n * (10 * n) ^ n * (100 * n * g) ^ 3 := by
    rw [pow_add, show 100 * n * g = 10 * g * (10 * n) by ring, mul_pow]
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have h6 : 400 * n ^ 4 * g ≤ n * (100 * n * g) ^ 3 := by
    calc 400 * n ^ 4 * g ≤ 1000000 * (n ^ 4 * g ^ 3) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) h5
      _ = n * (100 * n * g) ^ 3 := by ring
  rw [h4]
  calc 40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ 40 * n ^ 4 * (10 * g) * (10 * g) ^ n := by
        gcongr; omega
    _ = (10 * g) ^ n * (400 * n ^ 4 * g) := by ring
    _ ≤ (10 * g) ^ n * (n * (100 * n * g) ^ 3) := Nat.mul_le_mul_left _ h6
    _ ≤ (10 * g) ^ n * ((10 * n) ^ n * (100 * n * g) ^ 3) := by gcongr
    _ = _ := by ring

private lemma digits_le_flagLoss {n g : ℕ} (hn : 1 ≤ n) (hg : 2 ≤ g) :
    2 * g + 3 ≤ (100 * n * g) ^ (n + 3) := by
  have h : 100 * g ≤ 100 * n * g := by nlinarith
  exact (by omega : 2 * g + 3 ≤ 100 * g).trans (h.trans (Nat.le_self_pow (by omega) _))

private lemma flagSize_le {m n : ℕ} {g X Λ : ℝ} (hm : m ≤ n) (hn : 1 ≤ n) (hg : 2 ≤ g)
    (hX : 1 ≤ X) (hΛ : Λ = 2 * 10 ^ 6 * g ^ 2 * X) :
    500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ 2 * n := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  have h1 : ((m : ℝ) + 1) ^ 5 ≤ 32 * (n : ℝ) ^ 5 := by
    calc ((m : ℝ) + 1) ^ 5 ≤ (2 * (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hm' 5
      _ = 32 * (n : ℝ) ^ 5 := by ring
  have hY : g ≤ g ^ 2 * X := by nlinarith
  have h2 : Λ + g ≤ (2 * 10 ^ 6 + 1) * (g ^ 2 * X) := by rw [hΛ]; nlinarith
  have h3 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn' (by norm_num)
  have hY0 : 0 ≤ g ^ 2 * X := by positivity
  calc 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g)
      ≤ 500 * (32 * (n : ℝ) ^ 5) * ((2 * 10 ^ 6 + 1) * (g ^ 2 * X)) := by
        gcongr
        rw [hΛ]; positivity
    _ ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (g ^ 2 * X) := by
        nlinarith [mul_le_mul_of_nonneg_right h3 hY0,
          mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 6) hY0]
    _ = _ := by ring

end Bounds

section Flags
variable {F : Type} [Field F] [NumberField F]

private lemma jetFlag_mono {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H E H' E' : ℝ} (hH : H ≤ H') (hE : E ≤ E')
    (f : Nonempty (JetFlag s m ℓ H E)) : Nonempty (JetFlag s m ℓ H' E') := by
  obtain ⟨f⟩ := f
  refine ⟨⟨f.g, f.unit, f.adapted, f.rank, f.rank_inj, f.step,
    fun I => ⟨(f.step_ne I).1, (f.step_ne I).2.trans (Real.exp_le_exp.mpr hH)⟩, f.wt,
    fun I => (f.wt_le I).trans hH, fun I N => ?_, f.total.trans hE⟩⟩
  obtain ⟨c, h0, h1, h2, h3⟩ := f.shift I N
  exact ⟨c, h0, h1, h2, fun J => (h3 J).trans (by gcongr)⟩

end Flags

private lemma exists_value_copies {F : Type} [Field F] {r k : ℕ} (hk : 0 < k) (s : Fin r → 𝓞 F)
    {ℓ B : ℝ} (hB : 0 ≤ B) (c : Finset (Fin r) → ℤ) (hc : WeightLe ℓ c B) :
    ∃ c' : Finset (Fin (r * k)) → ℤ,
      value (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c' = value s c ∧
        WeightLe ℓ c' B := by
  classical
  let e : Fin r ↪ Fin (r * k) := ⟨fun i => finProdFinEquiv (i, ⟨0, hk⟩), fun i j h => by
    simpa using finProdFinEquiv.injective h⟩
  let g : Finset (Fin r) → Finset (Fin (r * k)) := fun J => J.map e
  have hg : Function.Injective g := Finset.map_injective e
  have he : ∀ i, s (finProdFinEquiv.symm (e i)).1 = s i := fun i => by
    change s (finProdFinEquiv.symm (finProdFinEquiv (i, ⟨0, hk⟩))).1 = s i
    rw [Equiv.symm_apply_apply]
  refine ⟨Function.extend g c 0, ?_, ?_⟩
  · unfold value
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨g, hg⟩)) fun J' _ hJ' => ?_,
      Finset.sum_map]
    · refine Finset.sum_congr rfl fun J _ => ?_
      simp only [Function.Embedding.coeFn_mk, hg.extend_apply, jetRow, Finset.empty_subset,
        ite_true, Finset.sdiff_empty, g, Finset.prod_map, he]
    · have h : ¬ ∃ J, g J = J' := fun ⟨J, hJ⟩ => hJ' (Finset.mem_map.mpr ⟨J, Finset.mem_univ _, hJ⟩)
      simp [Function.extend_apply' _ _ _ h]
  · intro J'
    by_cases h : ∃ J, g J = J'
    · obtain ⟨J, rfl⟩ := h
      rw [hg.extend_apply]
      simpa [g] using hc J
    · rw [Function.extend_apply' _ _ _ h]
      simpa using hB


theorem removalDataOf_holds : RemovalDataOf := by
  unfold RemovalDataOf ExistsRemovalData
  intro hPolynomialPresentation hValue hDiff hCyc hFlag hPol F _ _ n K hn
  obtain ⟨δ, hδ0, hδmem, hδle⟩ := exists_small_different F
  obtain ⟨θ, hθle, hθ⟩ := hCyc F δ hδ0
  have hS := one_le_differentSize F
  have hθ' : house (θ : F) ≤ Real.exp (3 * differentSize F) := by
    have h1 := coverRadius_le_exp F
    calc house (θ : F) ≤ coverRadius F * house (δ : F) ^ 2 := hθle
      _ ≤ Real.exp (differentSize F) * Real.exp (differentSize F) ^ 2 := by
          gcongr
          exact house_nonneg _
      _ = Real.exp (3 * differentSize F) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, hi, hsv, hoff, hP⟩ := hPolynomialPresentation F K θ hθ'
  set g : ℕ := digits F with hg_def
  have hg : 2 ≤ g := two_le_digits F
  have hg1 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  set X : ℝ := differentSize F + Real.log ((K : ℝ) + 1) with hX_def
  have hX : 1 ≤ X := by linarith
  set Λ : ℝ := 2 * 10 ^ 6 * (g : ℝ) ^ 2 * X with hΛ_def
  have hgX : 0 ≤ (g : ℝ) ^ 2 * X := by positivity
  have hXΛ : X ≤ Λ := by
    have h4 : (1 : ℝ) ≤ 2 * 10 ^ 6 * (g : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ X)]
  have hΛS : differentSize F ≤ Λ := by linarith
  have hsurj : Function.Surjective (value s) := fun x => (hP.system.lift x).imp fun c hc => hc.1
  have hrel := hDiff F r s ℓ Λ δ hP hδmem (hδle.trans (Real.exp_le_exp.mpr hΛS))
  have hδrel : ∀ i, ∃ P, JetEq 2 (taylorAt s P)
      (MvPolynomial.C δ * (MvPolynomial.X i : MvPolynomial (Fin r) (𝓞 F))) :=
    fun i => (hrel i).imp fun P h => h.1
  have hax := hθ r s i₁ v hsv hsurj hδrel
  have hflag := fun m => hFlag F r m s i₁ i₂ ℓ Λ δ hP hi hδ0 hδle hδrel hax
  have hℓ0 : 0 ≤ ℓ := hP.size.1
  have hℓr : ℓ * r ≤ Λ := hP.size.2.1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Fin.pos i₁
  have hℓΛ : ℓ ≤ Λ := by nlinarith
  have hn1 : 1 ≤ n := hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn6 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hk : 0 < 4 * n := by omega
  have hLift : 4 * n * Λ ≤ liftSize F n K := by
    unfold liftSize
    rw [← hg_def, ← hX_def, hΛ_def]
    nlinarith [mul_le_mul_of_nonneg_right hn6 hgX, mul_nonneg (Nat.cast_nonneg n) hgX]
  have hH2 : 2 * Λ ≤ liftSize F n K := by
    have : 0 ≤ Λ := by positivity
    nlinarith
  have hT : ((2 * g + 3 : ℕ) : ℝ) ≤ flagLoss F n := by
    unfold flagLoss
    rw [← hg_def]
    exact_mod_cast digits_le_flagLoss hn1 hg
  have h8 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp (flagLoss F n) := by
    have hd : (finrank ℚ F : ℝ) ≤ 2 ^ g := by exact_mod_cast finrank_le_two_pow F
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ (2 * g + 3) ≤ Real.exp ((2 * g + 3 : ℕ) : ℝ) := by
      rw [show ((2 * g + 3 : ℕ) : ℝ) = ((2 * g + 3 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h2 _
    calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ 8 * ((2 : ℝ) ^ g) ^ 2 := by gcongr
      _ = 2 ^ (2 * g + 3) := by ring
      _ ≤ _ := hpow.trans (Real.exp_le_exp.mpr hT)
  have hflagData : ∀ m, m ≤ n → Nonempty (JetFlag (fun j : Fin (r * (4 * n)) =>
      s (finProdFinEquiv.symm j).1) m ℓ (liftSize F n K)
        (n ^ 5 * differentSize F + flagLoss F n)) := by
    intro m hm
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    have hm5 : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 5 :=
      (by linarith : (m : ℝ) ≤ m + 1).trans
        (le_self_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by norm_num))
    refine jetFlag_mono ?_ ?_
      (hPol F r m (4 * n) (4 * m) s ℓ _ _ (by omega) (by omega) hℓ0 ?_ (hflag m))
    · unfold liftSize
      rw [← hg_def, ← hX_def]
      exact flagSize_le hm hn1 hg1 hX hΛ_def
    · have h1 : (m : ℝ) ^ 5 * differentSize F ≤ (n : ℝ) ^ 5 * differentSize F := by
        gcongr
      have h2 : 40 * (m : ℝ) ^ 4 * (r + g) * (r + 1) ^ m ≤ flagLoss F n := by
        unfold flagLoss
        rw [← hg_def]
        exact_mod_cast flag_count_le hm hn1 hr hg
      linarith
    · have hA : 0 ≤ ((m : ℝ) + 1) ^ 5 * (Λ + g) := by positivity
      calc ℓ * m ≤ Λ * m := mul_le_mul_of_nonneg_right hℓΛ (Nat.cast_nonneg m)
        _ ≤ (Λ + g) * ((m : ℝ) + 1) ^ 5 :=
          mul_le_mul (by linarith) hm5 (Nat.cast_nonneg _) (by positivity)
        _ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) := by nlinarith
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.house_le _, ?_,
    fun j u hu => hoff _ u hu, ?_, fun m hm => Classical.choice (hflagData m hm)⟩⟩
  · calc r * (4 * n) ≤ 9 * g * (4 * n) := Nat.mul_le_mul_right _ hr
      _ = 36 * (n * g) := by ring
      _ ≤ 40 * (n * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 40 * n * g := by ring
  · refine ⟨hℓ0, ?_⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hℓr (by positivity : (0 : ℝ) ≤ 4 * n)]
  · intro x
    obtain ⟨c, hc, hcw⟩ := hValue F r s ℓ Λ hP x
    obtain ⟨c', hc', hcw'⟩ := exists_value_copies hk s
      (add_nonneg (mul_nonneg (by positivity) (house_nonneg _)) (Real.exp_pos _).le) c hcw
    refine ⟨c', hc'.trans hc, fun J => (hcw' J).trans ?_⟩
    have h0 := house_nonneg ((x : 𝓞 F) : F)
    have := Real.exp_le_exp.mpr hH2
    nlinarith [mul_le_mul_of_nonneg_right h8 h0]

end AbcNumberFields.DegreeFree
