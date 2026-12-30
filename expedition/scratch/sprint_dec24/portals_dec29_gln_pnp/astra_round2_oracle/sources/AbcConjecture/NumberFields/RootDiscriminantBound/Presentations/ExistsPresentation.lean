import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module

private lemma jetRow_empty_eq {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    jetRow s ∅ J = ∏ i ∈ J, s i := by
  simp [jetRow]

private def pushCoeff {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) : ℤ :=
  if (J.preimage f f.injective.injOn).map f = J then c (J.preimage f f.injective.injOn) else 0

private lemma pushCoeff_map {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin a)) : pushCoeff f c (J.map f) = c J := by
  simp [pushCoeff, Finset.preimage_map]

private lemma pushCoeff_eq_zero {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) (hJ : ¬ ∃ J₀ : Finset (Fin a), J₀.map f = J) : pushCoeff f c J = 0 := by
  unfold pushCoeff
  split_ifs with h
  · exact absurd ⟨_, h⟩ hJ
  · rfl

private lemma value_pushCoeff {R : Type} [CommRing R] {a b : ℕ} (f : Fin a ↪ Fin b)
    (s : Fin b → R) (c : Finset (Fin a) → ℤ) : value s (pushCoeff f c) = value (s ∘ f) c := by
  unfold value
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Finset.mapEmbedding f).toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, pushCoeff_map,
      jetRow_empty_eq, Finset.prod_map, Function.comp_apply]
  · intro J _ hJ
    rw [pushCoeff_eq_zero f c J, Int.cast_zero, zero_mul]
    rintro ⟨J₀, rfl⟩
    exact hJ (Finset.mem_map_of_mem _ (Finset.mem_univ J₀))

private lemma weightLe_pushCoeff {a b : ℕ} (f : Fin a ↪ Fin b) {c : Finset (Fin a) → ℤ}
    {ℓ B : ℝ} (hB : 0 ≤ B) (h : WeightLe ℓ c B) : WeightLe ℓ (pushCoeff f c) B := by
  intro J
  by_cases hJ : ∃ J₀ : Finset (Fin a), J₀.map f = J
  · obtain ⟨J₀, rfl⟩ := hJ
    rw [pushCoeff_map, Finset.card_map]
    exact h J₀
  · rw [pushCoeff_eq_zero f c J hJ]
    simpa using hB

private lemma isNumberSystem_mono {F : Type} [Field F] [NumberField F] {r : ℕ}
    {s : Fin r → 𝓞 F} {Λ Λ' : ℝ} (h : IsNumberSystem s Λ) (hΛ : Λ ≤ Λ') :
    IsNumberSystem s Λ' := by
  have he : Real.exp Λ ≤ Real.exp Λ' := Real.exp_le_exp.mpr hΛ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.lift x
    refine ⟨c, hc, fun J => (hle J).trans ?_⟩
    have : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    gcongr
  · obtain ⟨c, hc, hle⟩ := h.near x hx
    exact ⟨c, hc, fun J => (hle J).trans he⟩

private lemma coe_intCast_eq {F : Type} [Field F] (u : ℤ) :
    ((u : 𝓞 F) : F) = (u : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast]

private lemma coe_add_intCast {F : Type} [Field F] (x : 𝓞 F) (u : ℤ) :
    ((x + u : 𝓞 F) : F) = (x : F) + u := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_intCast]

private def offShift {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) : ℤ :=
  K + 1 + ⌈house (x : F)⌉

private lemma add_offShift_ne {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) (u : ℤ)
    (hu : |u| ≤ K) : x + (offShift K x : 𝓞 F) ≠ u := by
  intro h
  have hF : (x : F) = ((u - offShift K x : ℤ) : F) := by
    have := congrArg (fun y : 𝓞 F => (y : F)) h
    rw [coe_add_intCast, coe_intCast_eq] at this
    push_cast
    linear_combination this
  have hh := congrArg house hF
  rw [house_intCast] at hh
  have hc : house (x : F) ≤ (⌈house (x : F)⌉ : ℝ) := Int.le_ceil _
  have hu' : (u : ℝ) ≤ K := by
    have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
    linarith [le_abs_self (u : ℝ)]
  have habs : ((offShift K x : ℤ) : ℝ) - u ≤ |(u : ℝ) - offShift K x| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hh
  simp only [offShift] at habs hh
  push_cast at habs hh
  linarith

private lemma abs_offShift_le {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    |(offShift K x : ℝ)| ≤ house (x : F) + K + 2 := by
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hc0 : (0 : ℝ) ≤ ⌈house (x : F)⌉ := by exact_mod_cast Int.ceil_nonneg h0
  have hc1 : (⌈house (x : F)⌉ : ℝ) < house (x : F) + 1 := Int.ceil_lt_add_one _
  unfold offShift
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma house_add_offShift_le {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    house (((x + (offShift K x : 𝓞 F) : 𝓞 F)) : F) ≤ 2 * house (x : F) + K + 2 := by
  have h := house_add_le (x : F) ((offShift K x : ℤ) : F)
  rw [house_intCast] at h
  have := abs_offShift_le K x
  rw [coe_add_intCast]
  push_cast at h
  linarith

private lemma shift_room {H X Y g : ℝ} (hH : H ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hg : Real.exp 1 * X * Y ≤ g) : 2 * H + Y + 1 ≤ 2 * g := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
    mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ X * Y)]

private lemma logRootDisc_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDisc F := by
  unfold logRootDisc
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma one_le_finrank (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)

private lemma one_le_differentSize (F : Type) [Field F] [NumberField F] :
    1 ≤ differentSize F := by
  have hl := logRootDisc_nonneg F
  have hn := one_le_finrank F
  have h6 : (6 : ℝ) ≤ 3 * coverRadius F := by
    unfold coverRadius
    nlinarith [Real.one_le_exp hl, mul_le_mul hn hn zero_le_one (by linarith)]
  have h1 : (1 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold differentSize
  linarith [Real.log_le_log (by norm_num) h6]

private lemma le_exp_differentSize (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ Real.exp (differentSize F) ∧
      coverRadius F ≤ Real.exp (differentSize F) := by
  have hl := logRootDisc_nonneg F
  have hn := one_le_finrank F
  have hc : 0 < coverRadius F := by unfold coverRadius; positivity
  have he : Real.exp (differentSize F) = 3 * coverRadius F * Real.exp (logRootDisc F) := by
    unfold differentSize
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h1 := Real.one_le_exp hl
  have hcn : (finrank ℚ F : ℝ) ≤ coverRadius F := by
    unfold coverRadius
    nlinarith [mul_le_mul hn hn zero_le_one (by linarith)]
  constructor <;> nlinarith

private lemma one_add_log_le_digits (F : Type) [Field F] [NumberField F] :
    1 + Real.log (finrank ℚ F) ≤ digits F := by
  have hn := one_le_finrank F
  have hp : (finrank ℚ F : ℝ) ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (finrank ℚ F)
  have hl : Real.log (finrank ℚ F) ≤ Nat.clog 2 (finrank ℚ F) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hp
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h0 : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F) := Nat.cast_nonneg _
  unfold digits
  push_cast
  nlinarith

private lemma frame_threshold_le (F : Type) [Field F] [NumberField F] :
    8 * digits F * finrank ℚ F * coverRadius F ≤
      Real.exp (10 * digits F * differentSize F) := by
  obtain ⟨hn, hc⟩ := le_exp_differentSize F
  have hD := one_le_differentSize F
  have hd : (2 : ℝ) ≤ digits F := by
    have : 2 ≤ digits F := Nat.le_add_left 2 _
    exact_mod_cast this
  have h8 : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have hdd : (digits F : ℝ) ≤ Real.exp (digits F * differentSize F) := by
    have := Real.add_one_le_exp ((digits F : ℝ) * differentSize F)
    nlinarith
  calc 8 * (digits F : ℝ) * finrank ℚ F * coverRadius F
      ≤ Real.exp 7 * Real.exp (digits F * differentSize F) * Real.exp (differentSize F) *
          Real.exp (differentSize F) := by
        gcongr
        unfold coverRadius
        have := logRootDisc_nonneg F
        positivity
    _ = Real.exp (7 + digits F * differentSize F + differentSize F + differentSize F) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (10 * digits F * differentSize F) := by
        apply Real.exp_le_exp.mpr
        nlinarith

private lemma scale_bounds {d D L : ℝ} (hd : 2 ≤ d) (hD : 1 ≤ D) (hDL : D ≤ L) :
    1 + 200 * d * D + (L - D) ≤ 300 * d * L ∧ 10 * d * D ≤ 300 * d * L ∧
      3 * D ≤ 200 * d * D ∧ 1 ≤ 300 * d * L ∧
      (300 * d * L + 2) * (9 * d) ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 ^ 5 * d ^ 2 * D ≤ 10 ^ 5 * d ^ 2 * L ∧
      10 * (10 ^ 5 * d ^ 2 * L) + 5 ≤ 2 * 10 ^ 6 * d ^ 2 * L ∧
      D + 4 * d ^ 2 + 9 * d ≤ 2 * 10 ^ 6 * d ^ 2 * L := by
  have h1 : 2 ≤ d * D := by nlinarith
  have h3 : d * D ≤ d * L := mul_le_mul_of_nonneg_left hDL (by linarith)
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h5 : d ≤ d ^ 2 := by nlinarith
  have h6 : d ^ 2 ≤ d ^ 2 * L := le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : d ^ 2 * D ≤ d ^ 2 * L := mul_le_mul_of_nonneg_left hDL (by positivity)
  have h8 : d ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have h9 : d ^ 2 * L = d * (d * L) := by ring
  have h10 : d * L ≤ d * (d * L) := le_mul_of_one_le_left (by linarith) (by linarith)
  have h11 : L ≤ d * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have h12 : D ≤ d * D := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith,
    by linarith⟩
  nlinarith

theorem existsPresentationOf : ExistsPresentationOf := by
  intro hNS hCF hSE F _ _ K θ hθ
  obtain ⟨r₀, s₀, hr₀, hs₀, hsys₀⟩ := hNS F
  have hd2 : 2 ≤ digits F := Nat.le_add_left 2 _
  have hd : (2 : ℝ) ≤ digits F := by exact_mod_cast hd2
  have hD := one_le_differentSize F
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  set L : ℝ := differentSize F + Real.log ((K : ℝ) + 1) with hL
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨sb1, sb2, sb3, sb4, sb5, sb6, sb7, sb8⟩ :=
    scale_bounds (d := (digits F : ℝ)) (D := differentSize F) (L := L) hd hD (by linarith)
  set A : ℝ := 300 * digits F * L with hA
  set g : ℕ := ⌈Real.exp A⌉₊ with hg
  have hgA : Real.exp A ≤ g := Nat.le_ceil _
  have hgA' : (g : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have norms_le_uniformBound : Real.exp 1 * Real.exp (200 * digits F * differentSize F) * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hgA
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (K : ℝ) + 1), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hX1 : 1 ≤ Real.exp (200 * digits F * differentSize F) := Real.one_le_exp (by positivity)
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXY : 1 ≤ Real.exp (200 * digits F * differentSize F) * ((K : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hX1 hK1
  have he1 : Real.exp 1 ≤ g := by
    refine le_trans ?_ norms_le_uniformBound
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hXY
  have h2K : 2 * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ norms_le_uniformBound
    have h2X : 2 ≤ Real.exp 1 * Real.exp (200 * digits F * differentSize F) := by
      have := mul_le_mul he2 hX1 zero_le_one (Real.exp_pos 1).le
      linarith
    exact mul_le_mul_of_nonneg_right h2X (by linarith)
  have hgK : 2 * (K : ℝ) < g := by linarith
  have hg1 : (1 : ℝ) ≤ g := by linarith
  have hthr : 8 * digits F * finrank ℚ F * coverRadius F ≤ (g : ℝ) := by
    refine (frame_threshold_le F).trans (le_trans ?_ hgA)
    apply Real.exp_le_exp.mpr
    linarith
  obtain ⟨t, c, ht, hframe, hweight⟩ := hCF F g hthr
  set ℓ : ℝ := Real.log (2 * (g : ℝ)) with hℓ
  have hexpℓ : Real.exp ℓ = 2 * g := Real.exp_log (by positivity)
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hℓA : ℓ ≤ A + 2 := by
    rw [hℓ, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hA2 : (2 : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le
    linarith
  let v₀ : Fin r₀ → ℤ := fun i => offShift K (s₀ i)
  let s' : Fin (r₀ + (digits F + 1) + 1) → 𝓞 F :=
    Fin.append (Fin.append (fun i => s₀ i + (v₀ i : 𝓞 F)) t)
      (fun _ : Fin 1 => θ + (offShift K θ : 𝓞 F))
  let e₀ : Fin r₀ ↪ Fin (r₀ + (digits F + 1) + 1) :=
    ⟨fun i => Fin.castAdd 1 (Fin.castAdd (digits F + 1) i), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  let e₁ : Fin (digits F + 1) ↪ Fin (r₀ + (digits F + 1) + 1) :=
    ⟨fun j => Fin.castAdd 1 (Fin.natAdd r₀ j), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  have hs'₀ : ∀ i, s' (Fin.castAdd 1 (Fin.castAdd (digits F + 1) i)) = s₀ i + (v₀ i : 𝓞 F) :=
    fun i => by simp only [s', Fin.append_left]
  have hs'₁ : ∀ j, s' (Fin.castAdd 1 (Fin.natAdd r₀ j)) = t j := fun j => by
    simp only [s', Fin.append_left, Fin.append_right]
  have hs'₂ : s' (Fin.natAdd (r₀ + (digits F + 1)) 0) = θ + (offShift K θ : 𝓞 F) := by
    simp [s', Fin.append_right]
  have hθ' : house ((θ : 𝓞 F) : F) ≤ Real.exp (200 * digits F * differentSize F) :=
    hθ.trans (Real.exp_le_exp.mpr (by linarith))
  have hroom : ∀ x : 𝓞 F, house (x : F) ≤ Real.exp (200 * digits F * differentSize F) →
      2 * house (x : F) + K + 2 ≤ 2 * g := fun x hx => by
    have := shift_room hx hX1 hK1 norms_le_uniformBound
    linarith
  have hhouse : ∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ := by
    intro i
    rw [hexpℓ]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact (house_add_offShift_le K (s₀ i)).trans (hroom _ (hs₀ i))
      · rw [hs'₁ j]
        exact (ht j).1
    · rw [Subsingleton.elim j 0, hs'₂]
      exact (house_add_offShift_le K θ).trans (hroom _ hθ')
  set Λ₁ : ℝ := 10 ^ 5 * (digits F : ℝ) ^ 2 * L with hΛ₁
  have hr' : ((r₀ + (digits F + 1) + 1 : ℕ) : ℝ) ≤ 9 * digits F := by
    have : r₀ + (digits F + 1) + 1 ≤ 9 * digits F := by omega
    exact_mod_cast this
  have hℓr : ℓ * ((r₀ + (digits F + 1) + 1 : ℕ) : ℝ) ≤ Λ₁ := by
    have h0 : (0 : ℝ) ≤ ((r₀ + (digits F + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ℓ * ((r₀ + (digits F + 1) + 1 : ℕ) : ℝ) ≤ (A + 2) * (9 * digits F) := by
          gcongr
      _ ≤ Λ₁ := by rw [hA, hΛ₁]; exact sb5
  have hsys₁ : IsNumberSystem s₀ Λ₁ := isNumberSystem_mono hsys₀ (by rw [hΛ₁]; exact sb6)
  have hsys' : IsNumberSystem s' (10 * Λ₁ + 5) :=
    hSE F r₀ _ s₀ s' e₀ v₀ Λ₁ ℓ hsys₁ (fun i => hs'₀ i) hℓ1 hℓr
      (fun i => by
        rw [hexpℓ]
        have := abs_offShift_le K (s₀ i)
        have := hroom _ (hs₀ i)
        have := house_nonneg ((s₀ i : 𝓞 F) : F)
        simp only [v₀]
        linarith)
      hhouse
  have hΛ : 10 * Λ₁ + 5 ≤ 2 * 10 ^ 6 * (digits F : ℝ) ^ 2 * L := by rw [hΛ₁]; exact sb7
  have hG : (0 : ℝ) < (2 * g) ^ digits F * g := by positivity
  refine ⟨r₀ + (digits F + 1) + 1, s', Fin.natAdd (r₀ + (digits F + 1)) 0,
    Fin.castAdd 1 (Fin.natAdd r₀ 0), offShift K θ, ℓ, ?_, ?_, hs'₂, ?_, ?_⟩
  · omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at h'
    omega
  · intro i u hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact add_offShift_ne K (s₀ i) u hu
      · rw [hs'₁ j]
        intro h
        obtain w : InfinitePlace F := Classical.arbitrary _
        have hw := (ht j).2 w
        have hu' : w ((t j : 𝓞 F) : F) = |(u : ℝ)| := by
          rw [h, ← InfinitePlace.norm_embedding_eq]
          simp
        have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
        rw [hu'] at hw
        linarith
    · rw [Subsingleton.elim j 0, hs'₂]
      exact add_offShift_ne K θ u hu
  · refine ⟨isNumberSystem_mono hsys' hΛ, hhouse, ⟨by linarith, ?_, ?_⟩, ?_⟩
    · linarith
    · have hb := one_add_log_le_digits F
      have hb0 : 0 ≤ 1 + Real.log (finrank ℚ F) := by
        linarith [Real.log_natCast_nonneg (finrank ℚ F)]
      have hsq : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (digits F : ℝ) ^ 2 := by gcongr
      unfold basisLoss
      rw [Real.log_exp]
      linarith
    · refine ⟨fun i => pushCoeff e₁ (c i), (2 * g) ^ digits F * g, hG, ?_, fun i => ?_⟩
      · have : (fun i => value s' (pushCoeff e₁ (c i))) = fun i => value t (c i) :=
          funext fun i => by rw [value_pushCoeff, show s' ∘ e₁ = t from funext hs'₁]
        rw [this]
        exact hframe
      · exact weightLe_pushCoeff e₁ (by positivity) (hweight i)

theorem existsPresentationOf_holds : ExistsPresentationOf := existsPresentationOf

end AbcNumberFields.DegreeFree
