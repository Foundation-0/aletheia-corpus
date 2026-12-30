import AbcConjecture.NumberFields.RootDiscriminantBound.RemovalStages
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.IdealCovering

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Finset

variable {F : Type} [Field F] [NumberField F]

private lemma house_le_of_forall (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  change ‖canonicalEmbedding F x‖ ≤ B
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma trace_eq_sum_mult (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) =
      ∑ w : InfinitePlace F, (mult w : ℝ) * (w.embedding x).re := by
  classical
  have h := congr_arg Complex.re (trace_eq_sum_embeddings (E := ℂ) (K := ℚ) (L := F) (x := x))
  rw [eq_ratCast, Complex.ratCast_re] at h
  rw [h, Complex.re_sum, ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun f => (f x).re)
      (fun φ => (φ x).re) fun _ => by simp [RingHom.equivRatAlgHom_apply]]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ => (φ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have key : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (F →+* ℂ)),
      (φ x).re = (w.embedding x).re := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rcases embedding_mk_eq φ with h | h <;> rw [h]
    simp [NumberField.ComplexEmbedding.conjugate_coe_eq]
  rw [Finset.sum_congr rfl key, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]

omit [NumberField F] in
private lemma embedding_im_of_isReal {w : InfinitePlace F} (hw : IsReal w) (x : F) :
    (w.embedding x).im = 0 := by
  rw [← embedding_of_isReal_apply hw x, Complex.ofReal_im]

private lemma exists_near (τ : InfinitePlace F → ℂ) (hτ : ∀ w, IsReal w → (τ w).im = 0) :
    ∃ a : 𝓞 F, ∀ w : InfinitePlace F, ‖w.embedding (a : F) - τ w‖ ≤ coverRadius F := by
  obtain ⟨u, hu, hclose⟩ := idealCovering F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) (((fun w => (τ w.1).re), fun w => τ w.1) : mixedSpace F)
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
  refine ⟨a, fun w => ?_⟩
  have h := hclose w
  rw [mul_one] at h
  by_cases hw : IsReal w
  · rw [normAtPlace_apply_of_isReal hw] at h
    have e1 : τ w = ((τ w).re : ℂ) := Complex.ext (by simp) (by simp [hτ w hw])
    rw [e1, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real,
      norm_sub_rev]
    simpa [mixedEmbedding_apply_isReal] using h
  · have hc := not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hc] at h
    rw [norm_sub_rev]
    simpa [mixedEmbedding_apply_isComplex] using h

private def placeSign (w : InfinitePlace F) (j : ℕ) : ℤ :=
  if ((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit j then -1 else 1

private lemma placeSign_mul_self (w : InfinitePlace F) (j : ℕ) :
    placeSign w j * placeSign w j = 1 := by
  unfold placeSign; split_ifs <;> norm_num

private lemma norm_placeSign (w : InfinitePlace F) (j : ℕ) : ‖((placeSign w j : ℤ) : ℂ)‖ = 1 := by
  unfold placeSign; split_ifs <;> simp

private lemma card_places_lt : Fintype.card (InfinitePlace F) < 2 ^ digits F := by
  have h1 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← sum_mult_eq]
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun w _ => mult_pos
  have h2 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  calc _ ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := h1.trans h2
    _ < 2 ^ digits F := Nat.pow_lt_pow_right (by norm_num) (by unfold digits; omega)

private lemma exists_placeSign_ne {w v : InfinitePlace F} (h : w ≠ v) :
    ∃ i : Fin (digits F), placeSign w i ≠ placeSign v i := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  apply h
  apply (Fintype.equivFin (InfinitePlace F)).injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < digits F
  · have := hne ⟨i, hi⟩
    simp only [placeSign] at this
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit i)
      with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) v : ℕ).testBit i)
      with h2 | h2 <;> simp_all
  · have h2 : 2 ^ digits F ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) w).2.trans card_places_lt) h2),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) v).2.trans card_places_lt) h2)]

private lemma one_add_pow_le {t : ℝ} (n : ℕ) (ht : 0 ≤ t) (hnt : n * t ≤ 1) :
    (1 + t) ^ n ≤ 1 + 2 * n * t := by
  have h1 : (1 + t) ^ n ≤ Real.exp (n * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) n
  have h0 : (0 : ℝ) ≤ n * t := by positivity
  have h2 := Real.abs_exp_sub_one_le (x := n * t) (by rw [abs_of_nonneg h0]; exact hnt)
  rw [abs_of_nonneg h0] at h2
  linarith [le_abs_self (Real.exp (n * t) - 1)]

private lemma norm_prod_sub_prod_le {n : ℕ} (z c : Fin n → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ j, ‖c j‖ ≤ 1) (hz : ∀ j, ‖z j - c j‖ ≤ a) :
    ‖∏ j, z j - ∏ j, c j‖ ≤ (1 + a) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h1 := ih (fun j => z j.succ) (fun j => c j.succ) (fun j => hc _) (fun j => hz _)
    have hc1 : ‖∏ j : Fin n, c j.succ‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hc _)
    have h2 : ‖∏ j : Fin n, z j.succ‖ ≤ (1 + a) ^ n := by
      have := norm_sub_norm_le (∏ j : Fin n, z j.succ) (∏ j : Fin n, c j.succ)
      linarith
    have e : z 0 * ∏ j : Fin n, z j.succ - c 0 * ∏ j : Fin n, c j.succ =
        (z 0 - c 0) * ∏ j : Fin n, z j.succ +
          c 0 * (∏ j : Fin n, z j.succ - ∏ j : Fin n, c j.succ) := by ring
    rw [e]
    calc _ ≤ ‖z 0 - c 0‖ * ‖∏ j : Fin n, z j.succ‖ +
          ‖c 0‖ * ‖∏ j : Fin n, z j.succ - ∏ j : Fin n, c j.succ‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ a * (1 + a) ^ n + 1 * ((1 + a) ^ n - 1) :=
          add_le_add (mul_le_mul (hz 0) h2 (norm_nonneg _) ha)
            (mul_le_mul (hc 0) h1 (norm_nonneg _) zero_le_one)
      _ = (1 + a) ^ (n + 1) - 1 := by ring

private lemma value_prod_add {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (a b : Fin r → ℤ) :
    value s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) = ∏ j, ((a j : R) * s j + b j) := by
  unfold value jetRow
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Finset.empty_subset, ↓reduceIte, Finset.sdiff_empty, Finset.compl_eq_univ_sdiff]
  push_cast
  rw [Finset.prod_mul_distrib]
  ring

open Classical in
private def frameTarget (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) : ℂ :=
  if v = k.1 then (if (k.2 : ℕ) = 0 then 1 else Complex.I) else 0

private lemma dual_lower (b : (Σ w : InfinitePlace F, Fin (mult w)) → F) {G : ℝ} (hG : 0 < G)
    (herr : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k) - G * frameTarget k v‖ ≤ 3 / 4 * G) (x : F) :
    G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤
      ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
  set S := ∑ w : InfinitePlace F, (mult w : ℝ) * w x with hSdef
  set M : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ :=
    fun k => (mult k.1 : ℝ) * (k.1.embedding x * frameTarget k k.1).re with hMdef
  set R : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ := fun k => ∑ v, (mult v : ℝ) *
    (v.embedding x * (v.embedding (b k) - G * frameTarget k v)).re with hRdef
  have htr : ∀ k, ((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ) = G * M k + R k := by
    intro k
    rw [trace_eq_sum_mult]
    have hGM : G * M k = ∑ v, (mult v : ℝ) * (v.embedding x * (G * frameTarget k v)).re := by
      rw [Finset.sum_eq_single k.1]
      · simp only [hMdef]
        rw [mul_left_comm _ (G : ℂ), Complex.re_ofReal_mul]; ring
      · intro v _ hv; simp [frameTarget, hv]
      · simp
    rw [hGM, hRdef, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, show v.embedding x * v.embedding (b k) = v.embedding x * (G * frameTarget k v) +
      v.embedding x * (v.embedding (b k) - G * frameTarget k v) by ring, Complex.add_re]
    ring
  have hmain : S ≤ ∑ k, |M k| := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun w _ => ?_
    have hM : ∀ t : Fin (mult w), |M ⟨w, t⟩| = (fun n : ℕ => |(mult w : ℝ) *
        (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) t := fun t => by
      simp only [hMdef, frameTarget, ite_true]
    rw [Finset.sum_congr rfl fun t _ => hM t, Fin.sum_univ_eq_sum_range (fun n : ℕ =>
        |(mult w : ℝ) * (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) (mult w),
      ← norm_embedding_eq]
    by_cases hw : IsReal w
    · have hm : mult w = 1 := mult_isReal ⟨w, hw⟩
      rw [hm]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, mul_one, Nat.cast_one,
        one_mul]
      exact le_of_eq (Complex.abs_re_eq_norm.2 (embedding_im_of_isReal hw x)).symm
    · have hm : mult w = 2 := mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hw⟩
      rw [hm]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte, mul_one,
        one_ne_zero, zero_add, Complex.mul_I_re, Nat.cast_ofNat, abs_mul, abs_neg]
      have := Complex.norm_le_abs_re_add_abs_im (w.embedding x)
      norm_num
      linarith
  have hR : ∀ k, |R k| ≤ ∑ v, (mult v : ℝ) * (v x * ‖v.embedding (b k) - G * frameTarget k v‖) := by
    intro k
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, Nat.abs_cast, ← norm_embedding_eq v x, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
  have herr' : ∑ k, |R k| ≤ 3 / 4 * G * S := by
    refine (Finset.sum_le_sum fun k _ => hR k).trans ?_
    rw [Finset.sum_comm, hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    have h0 : (0 : ℝ) ≤ (mult v : ℝ) * v x := by positivity
    calc (mult v : ℝ) * v x * ∑ k, ‖v.embedding (b k) - G * frameTarget k v‖
        ≤ (mult v : ℝ) * v x * (3 / 4 * G) := mul_le_mul_of_nonneg_left (herr v) h0
      _ = 3 / 4 * G * (mult v : ℝ) * v x := by ring
  have hk : ∀ k, G * |M k| - |R k| ≤ |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
    intro k
    rw [htr, ← abs_of_pos hG, ← abs_mul, abs_of_pos hG]
    have := abs_sub (G * M k + R k) (R k)
    rw [add_sub_cancel_right] at this
    linarith
  calc G / 4 * S = G * S - 3 / 4 * G * S := by ring
    _ ≤ G * ∑ k, |M k| - ∑ k, |R k| := by
        have := mul_le_mul_of_nonneg_left hmain hG.le
        linarith
    _ = ∑ k, (G * |M k| - |R k|) := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hk k

private lemma house_le_sum_mult (x : F) : house x ≤ ∑ w : InfinitePlace F, (mult w : ℝ) * w x :=
  house_le_of_forall x (Finset.sum_nonneg fun w _ => by positivity) fun w =>
    calc w x ≤ (mult w : ℝ) * w x := le_mul_of_one_le_left (apply_nonneg w x) one_le_mult
      _ ≤ _ := Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x)
          (fun w _ => by positivity) (Finset.mem_univ w)

private lemma isEvenFrame_of_near (b : (Σ w : InfinitePlace F, Fin (mult w)) → 𝓞 F) {G : ℝ}
    (hG : 0 < G) (hhouse : ∀ k, house ((b k : 𝓞 F) : F) ≤ 2 * G)
    (herr : ∀ v : InfinitePlace F,
      ∑ k, ‖v.embedding (b k : F) - G * frameTarget k v‖ ≤ 3 / 4 * G)
    (κ : Fin (finrank ℚ F) ≃ (Σ w : InfinitePlace F, Fin (mult w))) :
    IsEvenFrame (fun i => b (κ i)) G := by
  refine ⟨fun i => hhouse _, ?_⟩
  have hlow := dual_lower (fun k => (b k : F)) hG herr
  let Φ : F →ₗ[ℚ] (Fin (finrank ℚ F) → ℚ) :=
    { toFun := fun x i => Algebra.trace ℚ F (x * b (κ i))
      map_add' := fun x y => by ext i; simp [add_mul]
      map_smul' := fun c x => by ext i; simp }
  have hsum : ∀ x : F, ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| =
      ∑ i, |((Φ x i : ℚ) : ℝ)| := fun x =>
    (Fintype.sum_equiv κ _ _ fun i => rfl).symm
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 := hlow x
    rw [hsum, hx] at h0
    simp only [Pi.zero_apply, Rat.cast_zero, abs_zero, Finset.sum_const_zero] at h0
    have hS : ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤ 0 := by
      by_contra hneg
      have : 0 < G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x := by
        have := not_le.1 hneg; positivity
      linarith
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    have hw : InfinitePlace.mk φ x ≤ 0 :=
      (le_mul_of_one_le_left (apply_nonneg _ x) one_le_mult).trans
        ((Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x) (fun w _ => by positivity)
          (Finset.mem_univ (InfinitePlace.mk φ))).trans hS)
    rw [InfinitePlace.apply] at hw
    exact (map_eq_zero φ).1 (norm_le_zero_iff.1 hw)
  have hdim : finrank ℚ F = finrank ℚ (Fin (finrank ℚ F) → ℚ) := by simp
  let e := LinearMap.linearEquivOfInjective Φ hinj hdim
  have he : ∀ y, Φ (e.symm y) = y := fun y => e.apply_symm_apply y
  refine ⟨fun i => e.symm (Pi.single i 1), fun i j => ?_, fun i => ?_⟩
  · have := congr_fun (he (Pi.single i 1)) j
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, Pi.single_apply]
    simp [eq_comm]
  · have h := hlow (e.symm (Pi.single i 1))
    rw [hsum, he] at h
    have h1 : ∑ j, |(((Pi.single i (1 : ℚ) : Fin (finrank ℚ F) → ℚ) j : ℚ) : ℝ)| = 1 := by
      simp only [Pi.single_apply, apply_ite (fun q : ℚ => |(q : ℝ)|), Rat.cast_one, abs_one,
        Rat.cast_zero, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1] at h
    calc house (e.symm (Pi.single i 1)) * G ≤
        (∑ w : InfinitePlace F, (mult w : ℝ) * w (e.symm (Pi.single i 1))) * G :=
          mul_le_mul_of_nonneg_right (house_le_sum_mult _) hG.le
      _ ≤ 4 := by nlinarith

private lemma placeSign_mul_eq_neg_one {w v : InfinitePlace F} {j : ℕ}
    (h : placeSign w j ≠ placeSign v j) : placeSign w j * placeSign v j = -1 := by
  unfold placeSign at *; split_ifs at * <;> simp_all

private lemma norm_placeSign_half_le (w v : InfinitePlace F) (j : ℕ) :
    ‖(((placeSign w j * placeSign v j : ℤ) : ℂ) + 1) / 2‖ ≤ 1 := by
  unfold placeSign; split_ifs <;> norm_num

private def frameSlope (k : Σ w : InfinitePlace F, Fin (mult w)) : Fin (digits F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then 0 else 1) (fun j => placeSign k.1 j)

private def frameConst (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Fin (digits F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then (g : ℤ) else 0) (fun _ => (g : ℤ))

private def frameCoeff (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Finset (Fin (digits F + 1)) → ℤ :=
  fun J => (∏ j ∈ J, frameSlope k j) * ∏ j ∈ Jᶜ, frameConst g k j

open Classical in
private def pointTarget (g : ℕ) (j : Fin (digits F + 1)) (v : InfinitePlace F) : ℂ :=
  Fin.lastCases (motive := fun _ => ℂ) (if IsReal v then (g : ℂ) else g * Complex.I)
    (fun i => (placeSign v i : ℂ) * g) j

private lemma norm_pointTarget (g : ℕ) (j : Fin (digits F + 1)) (v : InfinitePlace F) :
    ‖pointTarget g j v‖ = g := by
  induction j using Fin.lastCases with
  | last => simp only [pointTarget, Fin.lastCases_last]; split_ifs <;> simp
  | cast i =>
    have : |((placeSign v i : ℤ) : ℝ)| = 1 := by unfold placeSign; split_ifs <;> simp
    simp [pointTarget, this]

private lemma embedding_value {r : ℕ} (s : Fin r → 𝓞 F) (a b : Fin r → ℤ) (φ : F →+* ℂ) :
    φ ((value s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) : 𝓞 F) : F) =
      ∏ j, ((a j : ℂ) * φ (s j) + b j) := by
  rw [value_prod_add]; simp [map_prod]

private lemma frame_near {g : ℕ} (hg : 0 < g) (s : Fin (digits F + 1) → 𝓞 F)
    (hs : ∀ j v, ‖v.embedding (s j : F) - pointTarget g j v‖ ≤ coverRadius F)
    (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) :
    ‖v.embedding ((value s (frameCoeff g k) : 𝓞 F) : F) -
        (((2 * g) ^ digits F * g : ℝ) : ℂ) * frameTarget k v‖ ≤
      ((2 * g) ^ digits F * g : ℝ) * ((1 + coverRadius F / g) ^ (digits F + 1) - 1) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hμ : 0 ≤ coverRadius F := (norm_nonneg _).trans (hs 0 v)
  let sc : Fin (digits F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ) (g : ℂ)
    (fun _ => 2 * (g : ℂ))
  have hsc : ∀ j, sc j ≠ 0 := by
    intro j; induction j using Fin.lastCases with
    | last => simpa [sc] using hgc
    | cast i => simpa [sc] using hgc
  let Z : Fin (digits F + 1) → ℂ := fun j =>
    ((frameSlope k j : ℂ) * v.embedding (s j) + frameConst g k j) / sc j
  let C : Fin (digits F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ)
    (if (k.2 : ℕ) = 0 then 1 else pointTarget g (Fin.last _) v / g)
    (fun i => (((placeSign k.1 i * placeSign v i : ℤ) : ℂ) + 1) / 2)
  have hemb : v.embedding ((value s (frameCoeff g k) : 𝓞 F) : F) =
      (((2 * g) ^ digits F * g : ℝ) : ℂ) * ∏ j, Z j := by
    unfold frameCoeff
    rw [embedding_value]
    have h1 : ∀ j, (frameSlope k j : ℂ) * v.embedding (s j) + frameConst g k j = sc j * Z j :=
      fun j => (mul_div_cancel₀ _ (hsc j)).symm
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
    simp [sc]
  have hT : frameTarget k v = ∏ j, C j := by
    by_cases hv : v = k.1
    · rw [frameTarget, Fin.prod_univ_castSucc]
      simp only [hv, ↓reduceIte]
      have h1 : ∀ i : Fin (digits F), C i.castSucc = 1 := by
        intro i
        simp only [C, Fin.lastCases_castSucc, hv, placeSign_mul_self]
        norm_num
      simp only [h1, Finset.prod_const_one, one_mul, C, Fin.lastCases_last]
      split_ifs with ht
      · rfl
      · have hnr : ¬ IsReal v := by
          intro hr
          have hm : mult k.1 = 1 := mult_isReal ⟨k.1, hv ▸ hr⟩
          have := k.2.2
          omega
        simp only [pointTarget, Fin.lastCases_last, hnr, ↓reduceIte]
        field_simp
    · obtain ⟨i, hi⟩ := exists_placeSign_ne (Ne.symm hv)
      rw [frameTarget]
      simp only [hv, ↓reduceIte]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i.castSucc)
      have h' : ((placeSign k.1 i : ℂ) * placeSign v i) = -1 := by
        exact_mod_cast placeSign_mul_eq_neg_one hi
      simp only [C, Fin.lastCases_castSucc, Int.cast_mul, h']
      ring
  have hC : ∀ j, ‖C j‖ ≤ 1 := by
    intro j; induction j using Fin.lastCases with
    | last =>
      simp only [C, Fin.lastCases_last]
      split_ifs with ht
      · simp
      · rw [norm_div, norm_pointTarget, Complex.norm_natCast, div_self hg'.ne']
    | cast i =>
      simp only [C, Fin.lastCases_castSucc]
      exact norm_placeSign_half_le _ _ _
  have hZ : ∀ j, ‖Z j - C j‖ ≤ coverRadius F / g := by
    intro j; induction j using Fin.lastCases with
    | last =>
      have h := hs (Fin.last _) v
      simp only [Z, C, sc, frameSlope, frameConst, Fin.lastCases_last]
      split_ifs with ht
      · simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_natCast, div_self hgc, sub_self,
          norm_zero]
        positivity
      · simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero]
        rw [← sub_div, norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right h hg'.le
    | cast i =>
      have h := hs i.castSucc v
      simp only [pointTarget, Fin.lastCases_castSucc] at h
      simp only [Z, C, sc, frameSlope, frameConst, Fin.lastCases_castSucc]
      have e : ((placeSign k.1 i : ℂ) * v.embedding (s i.castSucc) + ((g : ℤ) : ℂ)) / (2 * g) -
          (((placeSign k.1 i * placeSign v i : ℤ) : ℂ) + 1) / 2 = (placeSign k.1 i : ℂ) *
            (v.embedding (s i.castSucc) - (placeSign v i : ℂ) * g) / (2 * g) := by
        field_simp; push_cast; ring
      rw [e, norm_div, norm_mul, norm_placeSign, one_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_ofNat]
      calc _ ≤ coverRadius F / (2 * g) := div_le_div_of_nonneg_right h (by positivity)
        _ ≤ coverRadius F / g := div_le_div_of_nonneg_left hμ hg' (by linarith)
  rw [hemb, hT, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_prod_sub_prod_le Z C (by positivity) hC hZ)
    (by positivity)

private lemma abs_frameSlope_le (k : Σ w : InfinitePlace F, Fin (mult w)) (j : Fin (digits F + 1)) :
    |(frameSlope k j : ℝ)| ≤ 1 := by
  induction j using Fin.lastCases with
  | last => simp only [frameSlope, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp only [frameSlope, Fin.lastCases_castSucc]; unfold placeSign; split_ifs <;> simp

private lemma abs_frameConst_le (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w))
    (j : Fin (digits F + 1)) : |(frameConst g k j : ℝ)| ≤ g := by
  induction j using Fin.lastCases with
  | last => simp only [frameConst, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp [frameConst]

theorem codeFrame : CodeFrame := by
  intro F _ _ g hg
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (2 : ℝ) ≤ digits F := by
    have : 2 ≤ digits F := by unfold digits; omega
    exact_mod_cast this
  have hμ : 0 < coverRadius F := by unfold coverRadius; positivity
  have hg0 : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) hg
  have hgN : 0 < g := by exact_mod_cast hg0
  have hDd : 2 ≤ (digits F : ℝ) * finrank ℚ F := by nlinarith
  have hμg : 16 * coverRadius F ≤ g := by nlinarith [mul_le_mul_of_nonneg_right hDd hμ.le]
  set t := coverRadius F / g with ht
  have ht0 : 0 ≤ t := by positivity
  have htg : 8 * digits F * finrank ℚ F * t ≤ 1 := by
    have : 8 * (digits F : ℝ) * finrank ℚ F * t =
        8 * digits F * finrank ℚ F * coverRadius F / g := by
      rw [ht]; ring
    rw [this, div_le_one hg0]
    exact hg
  have hpow : (1 + t) ^ (digits F + 1) - 1 ≤ 3 / (8 * finrank ℚ F) := by
    have hdt : 0 ≤ (finrank ℚ F : ℝ) * t := by positivity
    have h1 := one_add_pow_le (digits F + 1) ht0 (by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt, mul_nonneg (sub_nonneg.2 hd) ht0])
    push_cast at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt]
  have hex : ∀ j, ∃ a : 𝓞 F, ∀ v : InfinitePlace F,
      ‖v.embedding (a : F) - pointTarget g j v‖ ≤ coverRadius F := by
    intro j
    apply exists_near
    intro w hw
    induction j using Fin.lastCases with
    | last => simp [pointTarget, hw]
    | cast i => simp [pointTarget]
  choose s hs using hex
  have hcard : Fintype.card (Σ w : InfinitePlace F, Fin (mult w)) = finrank ℚ F := by
    simp [Fintype.card_sigma, sum_mult_eq]
  let κ := (Fintype.equivFinOfCardEq hcard).symm
  have hnear := frame_near hgN s hs
  set G : ℝ := (2 * g) ^ digits F * g with hG
  have hG0 : 0 < G := by positivity
  have hX : G * ((1 + t) ^ (digits F + 1) - 1) ≤ 3 / 8 * G / finrank ℚ F := by
    rw [mul_comm, div_eq_mul_inv]
    calc ((1 + t) ^ (digits F + 1) - 1) * G ≤ 3 / (8 * finrank ℚ F) * G :=
          mul_le_mul_of_nonneg_right hpow hG0.le
      _ = 3 / 8 * G * (finrank ℚ F : ℝ)⁻¹ := by field_simp
  have hX1 : G * ((1 + t) ^ (digits F + 1) - 1) ≤ G := by
    refine hX.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨s, fun i => frameCoeff g (κ i), fun i => ⟨?_, fun w => ?_⟩, ?_, fun i J => ?_⟩
  · refine house_le_of_forall _ (by positivity) fun w => ?_
    rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (w.embedding (s i : F)) (pointTarget g i w)
    rw [norm_pointTarget] at h1
    linarith [hs i w]
  · rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (pointTarget g i w) (w.embedding (s i : F))
    rw [norm_sub_rev, norm_pointTarget] at h1
    linarith [hs i w]
  · apply isEvenFrame_of_near (fun k => value s (frameCoeff g k)) hG0 _ _ κ
    · intro k
      refine house_le_of_forall _ (by positivity) fun v => ?_
      rw [← norm_embedding_eq]
      have h1 := hnear k v
      have h2 : ‖frameTarget k v‖ ≤ 1 := by unfold frameTarget; split_ifs <;> simp
      have h3 := norm_sub_norm_le (v.embedding ((value s (frameCoeff g k) : 𝓞 F) : F))
        ((G : ℂ) * frameTarget k v)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG0.le] at h3
      nlinarith
    · intro v
      calc ∑ k, ‖v.embedding ((value s (frameCoeff g k) : 𝓞 F) : F) - (G : ℂ) * frameTarget k v‖
          ≤ ∑ _k : (Σ w : InfinitePlace F, Fin (mult w)), G * ((1 + t) ^ (digits F + 1) - 1) :=
            Finset.sum_le_sum fun k _ => hnear k v
        _ = finrank ℚ F * (G * ((1 + t) ^ (digits F + 1) - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        _ ≤ finrank ℚ F * (3 / 8 * G / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ ≤ 3 / 4 * G := by
            rw [mul_div_cancel₀ _ (by positivity)]
            linarith
  · have e1 : Real.exp (Real.log (2 * g) * J.card) = (2 * g) ^ J.card := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (2 * (g : ℝ)) ^ J.card = ∏ _j ∈ J, (2 * (g : ℝ)) := (Finset.prod_const _).symm
    rw [e1]
    simp only [frameCoeff]
    push_cast
    rw [e2, abs_mul, Finset.abs_prod, Finset.abs_prod]
    calc (∏ j ∈ J, |(frameSlope (κ i) j : ℝ)|) * (∏ j ∈ Jᶜ, |(frameConst g (κ i) j : ℝ)|) *
          ∏ _j ∈ J, (2 * (g : ℝ))
        = (∏ j ∈ J, (|(frameSlope (κ i) j : ℝ)| * (2 * g))) *
            ∏ j ∈ Jᶜ, |(frameConst g (κ i) j : ℝ)| := by
          rw [Finset.prod_mul_distrib (s := J) (f := fun j => |(frameSlope (κ i) j : ℝ)|)
            (g := fun _ => 2 * (g : ℝ))]
          ring
      _ ≤ (∏ _j ∈ J, (2 * (g : ℝ))) * ∏ _j ∈ Jᶜ, (2 * (g : ℝ)) := by
          refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_)
            (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
          · nlinarith [abs_frameSlope_le (κ i) j]
          · linarith [abs_frameConst_le g (κ i) j]
      _ = 2 * ((2 * g) ^ digits F * g) := by
          rw [Finset.prod_mul_prod_compl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring

end AbcNumberFields.DegreeFree
