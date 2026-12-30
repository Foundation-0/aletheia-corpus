import AbcConjecture.NumberFields.RootDiscriminantBound.RemovalStages

noncomputable section
namespace AbcNumberFields.DegreeFree.NumberSystemOfParts
open NumberField Module AbcNumberFields.DegreeFree

variable {F : Type} [Field F] [NumberField F]

theorem jetRow_empty {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    jetRow s ∅ J = ∏ i ∈ J, s i := by
  simp [jetRow]

theorem abs_trace_le (z : F) :
    |((Algebra.trace ℚ F z : ℚ) : ℝ)| ≤ finrank ℚ F * house z := by
  have h : ((Algebra.trace ℚ F z : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ z := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ z) (fun σ => σ z) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h2 : |((Algebra.trace ℚ F z : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F z : ℚ) : ℂ)‖ := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h2, h]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun φ _ => norm_embedding_le_house z φ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]

theorem dual_expand_left {b b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (z : F) :
    z = ∑ i, Algebra.trace ℚ F (b' i * z) • b i := by
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro α hα j
    have := congrArg (fun x => Algebra.trace ℚ F (b' j * x)) hα
    simpa [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hb, Finset.sum_ite_eq] using this
  have hsp : Submodule.span ℚ (Set.range b) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hz : z ∈ Submodule.span ℚ (Set.range b) := hsp ▸ Submodule.mem_top
  obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hz
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [Finset.mul_sum, map_sum, map_smul, hb, Finset.sum_ite_eq]

theorem dual_expand_right {b b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (z : F) :
    z = ∑ i, Algebra.trace ℚ F (z * b i) • b' i := by
  have hb2 : ∀ i j, Algebra.trace ℚ F (b i * b' j) = if i = j then 1 else 0 := fun i j => by
    rw [mul_comm, hb j i]; simp [eq_comm]
  simpa [mul_comm] using dual_expand_left hb2 z

theorem jetRow_map {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (hse : ∀ j, s (e j) = sc j) (J : Finset (Fin a)) :
    ((jetRow s ∅ (J.map e) : 𝓞 F) : F) = ((jetRow sc ∅ J : 𝓞 F) : F) := by
  simp [jetRow_empty, Finset.prod_map, hse]

theorem value_coe {r : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    ((value s c : 𝓞 F) : F) = ∑ J, (c J : F) * ((jetRow s ∅ J : 𝓞 F) : F) := by
  simp [value]

theorem lin_intCast_mul (Y : F →ₗ[ℚ] ℝ) (k : ℤ) (v : F) : Y ((k : F) * v) = k * Y v := by
  rw [show ((k : F) * v) = (k : ℚ) • v by simp [Rat.smul_def], map_smul, Rat.smul_def]
  simp

theorem frame_approx {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (hse : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ) (G : ℝ) (hG : 0 < G)
    (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((value sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ) (hη : 0 ≤ η)
    (hξ : ∀ J, |(ξ J : ℝ) - Y ((jetRow s ∅ J : 𝓞 F) : F)| ≤ η) :
    ∃ g : F, InDual (fun i => value sc (c i)) g ∧
      ∀ x : F, |Y x - (Algebra.trace ℚ F (g * x) : ℝ)| ≤
        η * (finrank ℚ F ^ 2 * 2 ^ a * 8) * house x := by
  classical
  let n : Fin (finrank ℚ F) → ℤ := fun i => ∑ J, c i J * ξ (J.map e)
  refine ⟨∑ i, (n i : ℚ) • b' i, fun j => ⟨n j, ?_⟩, fun x => ?_⟩
  · simp [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hb, Finset.sum_ite_eq']
  have hYb : ∀ i, |Y ((value sc (c i) : 𝓞 F) : F) - n i| ≤ 2 ^ a * (2 * G) * η := by
    intro i
    have h1 : Y ((value sc (c i) : 𝓞 F) : F) - n i =
        ∑ J, (c i J : ℝ) * (Y ((jetRow s ∅ (J.map e) : 𝓞 F) : F) - ξ (J.map e)) := by
      rw [value_coe, map_sum]
      simp only [n, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib, jetRow_map s sc e hse]
      congr 1
      exact Finset.sum_congr rfl fun J _ => lin_intCast_mul Y _ _
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ J, |(c i J : ℝ) * (Y ((jetRow s ∅ (J.map e) : 𝓞 F) : F) - ξ (J.map e))|
        ≤ ∑ _J : Finset (Fin a), 2 * G * η := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hc i J) (hξ _) (abs_nonneg _) (by linarith)
      _ = 2 ^ a * (2 * G) * η := by simp [Finset.card_univ]; ring
  have hx := dual_expand_left hb x
  have hYx : Y x = ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * Y ((value sc (c i) : 𝓞 F) : F) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Rat.smul_def]
  have htx : ((Algebra.trace ℚ F ((∑ i, (n i : ℚ) • b' i) * x) : ℚ) : ℝ) =
      ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * n i := by
    rw [Finset.sum_mul, map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_intCast, mul_comm]
  have hdiff : Y x - (Algebra.trace ℚ F ((∑ i, (n i : ℚ) • b' i) * x) : ℝ) =
      ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * (Y ((value sc (c i) : 𝓞 F) : F) - n i) := by
    rw [hYx, htx, ← Finset.sum_sub_distrib]
    simp [mul_sub]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i, |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * (Y ((value sc (c i) : 𝓞 F) : F) - n i)| ≤
      η * (finrank ℚ F * 2 ^ a * 8) * house x := by
    intro i
    rw [abs_mul]
    have ht := (abs_trace_le (b' i * x)).trans
      (mul_le_mul_of_nonneg_left (house_mul_le _ _) (Nat.cast_nonneg _))
    have hbi : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    have hhx := house_nonneg x
    have hhb := house_nonneg (b' i)
    calc |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)| * |Y ((value sc (c i) : 𝓞 F) : F) - n i|
        ≤ (finrank ℚ F * (4 / G * house x)) * (2 ^ a * (2 * G) * η) :=
          mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hbi hhx) (Nat.cast_nonneg _))) (hYb i) (abs_nonneg _)
            (by positivity)
      _ = η * (finrank ℚ F * 2 ^ a * 8) * house x := by field_simp; ring
  calc ∑ i, |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * (Y ((value sc (c i) : 𝓞 F) : F) - n i)|
      ≤ ∑ _i : Fin (finrank ℚ F), η * (finrank ℚ F * 2 ^ a * 8) * house x := Finset.sum_le_sum fun i _ => hterm i
    _ = η * (finrank ℚ F ^ 2 * 2 ^ a * 8) * house x := by simp [Finset.card_univ]; ring

theorem trace_intCast_mul (k : ℤ) (v : F) :
    Algebra.trace ℚ F ((k : F) * v) = k * Algebra.trace ℚ F v := by
  rw [show ((k : F) * v) = (k : ℚ) • v by simp [Rat.smul_def], map_smul, smul_eq_mul]

theorem inDual_of_near (g : F)
    (h : ∀ x : 𝓞 F, ∃ m : ℤ, |((Algebra.trace ℚ F (g * x) : ℚ) : ℝ) - m| ≤ 1 / 4) :
    InDual (id : 𝓞 F → 𝓞 F) g := by
  let t : 𝓞 F → ℝ := fun y => ((Algebra.trace ℚ F (g * y) : ℚ) : ℝ)
  have h0 : ∀ y, |t y - round (t y)| ≤ 1 / 4 := fun y => by
    obtain ⟨m, hm⟩ := h y
    exact (round_le _ m).trans hm
  have h2 : ∀ y : 𝓞 F, t (2 * y) = 2 * t y := fun y => by
    simp only [t]
    rw [show g * ((2 * y : 𝓞 F) : F) = ((2 : ℤ) : F) * (g * y) by
      rw [show ((2 * y : 𝓞 F) : F) = ((2 : ℤ) : F) * (y : F) by
        simp only [map_mul, RingOfIntegers.coe_eq_algebraMap, map_ofNat, Int.cast_ofNat]]; ring,
      trace_intCast_mul]
    push_cast; ring
  have key : ∀ n : ℕ, ∀ y, |t y - round (t y)| ≤ 1 / 4 / 2 ^ n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      intro y
      have hA := ih (2 * y)
      have hB := h0 y
      rw [h2] at hA
      have hgap : round (2 * t y) = 2 * round (t y) := by
        have hlt : |((round (2 * t y) : ℤ) : ℝ) - ((2 * round (t y) : ℤ) : ℝ)| < 1 := by
          have : (1 : ℝ) / 4 / 2 ^ n ≤ 1 / 4 := by
            apply div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
          push_cast
          calc |((round (2 * t y) : ℤ) : ℝ) - 2 * round (t y)|
              = |(2 * t y - 2 * round (t y)) - (2 * t y - round (2 * t y))| := by ring_nf
            _ ≤ |2 * t y - 2 * round (t y)| + |2 * t y - round (2 * t y)| := abs_sub _ _
            _ = 2 * |t y - round (t y)| + |2 * t y - round (2 * t y)| := by
                rw [← mul_sub, abs_mul, abs_two]
            _ < 1 := by linarith
        have h' : |round (2 * t y) - 2 * round (t y)| < 1 := by exact_mod_cast hlt
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h')
      rw [hgap] at hA
      push_cast at hA
      rw [← mul_sub, abs_mul, abs_two] at hA
      rw [pow_succ, ← div_div]
      linarith
  intro x
  refine ⟨round (t x), ?_⟩
  have hz : |t x - round (t x)| = 0 := by
    by_contra hne
    have hpos : 0 < |t x - round (t x)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 : ℝ) / 2 < 1)
    have := key n x
    have h4 : (1 : ℝ) / 4 / 2 ^ n ≤ (1 / 2) ^ n := by
      rw [one_div_pow, div_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num)])
    linarith
  have : t x = round (t x) := by linarith [abs_eq_zero.1 hz]
  have h5 : ((Algebra.trace ℚ F (g * x) : ℚ) : ℝ) = ((round (t x) : ℤ) : ℝ) := this
  exact_mod_cast h5

theorem trace_comb_near {r : ℕ} (s : Fin r → 𝓞 F) (g : F) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (g * (jetRow s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    {κ : Type} [Fintype κ] (n : κ → ℤ) (K : κ → Finset (Fin r)) :
    |((Algebra.trace ℚ F (g * ∑ k, (n k : F) * (jetRow s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) -
      ((∑ k, n k * ξ (K k) : ℤ) : ℝ)| ≤ (∑ k, |(n k : ℝ)|) * η := by
  have he : ((Algebra.trace ℚ F (g * ∑ k, (n k : F) * (jetRow s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) -
      ((∑ k, n k * ξ (K k) : ℤ) : ℝ) = ∑ k, (n k : ℝ) *
        (((Algebra.trace ℚ F (g * (jetRow s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) - ξ (K k)) := by
    rw [Finset.mul_sum, map_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, trace_intCast_mul]
    push_cast
    ring
  rw [he, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hξ _) (abs_nonneg _)

theorem inDual_comb {b : Fin (finrank ℚ F) → 𝓞 F} {b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0)
    (m : Fin (finrank ℚ F) → ℤ) : InDual b (∑ i, (m i : ℚ) • b' i) := fun j =>
  ⟨m j, by simp [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hb, Finset.sum_ite_eq']⟩

theorem house_ratCast (q : ℚ) : house (q : F) = |(q : ℝ)| := by
  have h : canonicalEmbedding F (q : F) = fun _ => ((q : ℝ) : ℂ) :=
    funext fun φ => by simp [canonicalEmbedding.apply_at]
  rw [house, h, pi_norm_const, Complex.norm_real, Real.norm_eq_abs]

theorem house_ratSmul_le (q : ℚ) (x : F) : house (q • x) ≤ |(q : ℝ)| * house x := by
  rw [Rat.smul_def]
  exact (house_mul_le _ _).trans (by rw [house_ratCast])

theorem nearDual_mul {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (hse : ∀ j, s (e j) = sc j) (k : Fin r) (hk : ∀ j, e j ≠ k)
    (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ) (G : ℝ) (hG : 0 < G)
    (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((value sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (hbh : ∀ i, house ((value sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η C : ℝ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hξ : ∀ J, |(ξ J : ℝ) - Y ((jetRow s ∅ J : 𝓞 F) : F)| ≤ η) (h : F)
    (hh : ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x) :
    NearDual (fun i => value sc (c i)) ((s k : F) * h)
      (η * (8 * finrank ℚ F * (2 ^ a + C * house ((s k : 𝓞 F) : F)))) := by
  classical
  let m : Fin (finrank ℚ F) → ℤ := fun i => ∑ J, c i J * ξ (insert k (J.map e))
  refine ⟨∑ i, (m i : ℚ) • b' i, inDual_comb hb m, ?_⟩
  have hsk := house_nonneg ((s k : 𝓞 F) : F)
  have hmono : ∀ J : Finset (Fin a), ((jetRow s ∅ (insert k (J.map e)) : 𝓞 F) : F) =
      (s k : F) * ((jetRow sc ∅ J : 𝓞 F) : F) := by
    intro J
    have hkJ : k ∉ J.map e := by
      simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hk j hj
    simp [jetRow_empty, Finset.prod_insert hkJ, Finset.prod_map, hse]
  have hYm : ∀ i, |Y ((s k : F) * ((value sc (c i) : 𝓞 F) : F)) - m i| ≤ 2 ^ a * (2 * G) * η := by
    intro i
    have h1 : Y ((s k : F) * ((value sc (c i) : 𝓞 F) : F)) - m i = ∑ J, (c i J : ℝ) *
        (Y ((jetRow s ∅ (insert k (J.map e)) : 𝓞 F) : F) - ξ (insert k (J.map e))) := by
      rw [value_coe, Finset.mul_sum, map_sum]
      simp only [m, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib, hmono]
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_left_comm, lin_intCast_mul]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ J, |(c i J : ℝ) * (Y ((jetRow s ∅ (insert k (J.map e)) : 𝓞 F) : F) -
          ξ (insert k (J.map e)))|
        ≤ ∑ _J : Finset (Fin a), 2 * G * η := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hc i J) (hξ _) (abs_nonneg _) (by linarith)
      _ = 2 ^ a * (2 * G) * η := by simp [Finset.card_univ]; ring
  have hT : ∀ i, |((Algebra.trace ℚ F ((s k : F) * h * ((value sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) - m i|
      ≤ 2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F)) := by
    intro i
    have h2 := hh ((s k : F) * ((value sc (c i) : 𝓞 F) : F))
    have h3 : house ((s k : F) * ((value sc (c i) : 𝓞 F) : F)) ≤ house ((s k : 𝓞 F) : F) * (2 * G) :=
      (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hbh i) hsk)
    rw [show (s k : F) * h * ((value sc (c i) : 𝓞 F) : F) =
      h * ((s k : F) * ((value sc (c i) : 𝓞 F) : F)) by ring]
    calc _ ≤ |((Algebra.trace ℚ F (h * ((s k : F) * ((value sc (c i) : 𝓞 F) : F))) : ℚ) : ℝ) -
            Y ((s k : F) * ((value sc (c i) : 𝓞 F) : F))| +
          |Y ((s k : F) * ((value sc (c i) : 𝓞 F) : F)) - m i| := abs_sub_le _ _ _
      _ ≤ η * C * (house ((s k : 𝓞 F) : F) * (2 * G)) + 2 ^ a * (2 * G) * η := by
          rw [abs_sub_comm]
          exact add_le_add (h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hη hC))) (hYm i)
      _ = 2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F)) := by ring
  have hexp := dual_expand_right hb ((s k : F) * h)
  have hdiff : (s k : F) * h - ∑ i, (m i : ℚ) • b' i =
      ∑ i, (Algebra.trace ℚ F ((s k : F) * h * ((value sc (c i) : 𝓞 F) : F)) - m i) • b' i := by
    conv_lhs => rw [hexp]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [hdiff]
  refine (house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ i, house ((Algebra.trace ℚ F ((s k : F) * h * ((value sc (c i) : 𝓞 F) : F)) - m i) •
      b' i) ≤ η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) := by
    intro i
    refine (house_ratSmul_le _ _).trans ?_
    rw [show (((Algebra.trace ℚ F ((s k : F) * h * ((value sc (c i) : 𝓞 F) : F)) - m i : ℚ) : ℝ)) =
      ((Algebra.trace ℚ F ((s k : F) * h * ((value sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) - m i by push_cast; rfl]
    have hbi : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    calc _ ≤ (2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F))) * (4 / G) :=
          mul_le_mul (hT i) hbi (house_nonneg _) (by positivity)
      _ = η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) := by field_simp; ring
  calc ∑ i, house ((Algebra.trace ℚ F ((s k : F) * h * ((value sc (c i) : 𝓞 F) : F)) - m i) • b' i)
      ≤ ∑ _i : Fin (finrank ℚ F), η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by simp [Finset.card_univ]; ring

theorem nearDual_mono {ι : Type} {b : ι → 𝓞 F} {x : F} {ε ε' : ℝ} (h : NearDual b x ε)
    (hε : ε ≤ ε') : NearDual b x ε' := by
  obtain ⟨g, hg, hx⟩ := h
  exact ⟨g, hg, hx.trans hε⟩

theorem nearDual_sum {ι : Type} {b : ι → 𝓞 F} (s' : F) (ε : ℝ) (t : Finset F)
    (ht : ∀ g ∈ t, InDual b g ∧ NearDual b (s' * g) ε) :
    InDual b (∑ g ∈ t, g) ∧ NearDual b (s' * ∑ g ∈ t, g) (t.card * ε) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun i => ⟨0, by simp⟩, 0, fun i => ⟨0, by simp⟩, by simpa using (house_intCast (K := F) 0).le⟩
  | insert g t hgt ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
    obtain ⟨hg1, hg2⟩ := ht g (Finset.mem_insert_self g t)
    rw [Finset.sum_insert hgt, Finset.card_insert_of_notMem hgt]
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hg1 i
      obtain ⟨m', hm'⟩ := h1 i
      exact ⟨m + m', by rw [add_mul, map_add, hm, hm']; push_cast; ring⟩
    · obtain ⟨u, hu, hu'⟩ := hg2
      obtain ⟨u', hu2, hu2'⟩ := h2
      refine ⟨u + u', fun i => ?_, ?_⟩
      · obtain ⟨m, hm⟩ := hu i
        obtain ⟨m', hm'⟩ := hu2 i
        exact ⟨m + m', by rw [add_mul, map_add, hm, hm']; push_cast; ring⟩
      · rw [show s' * (g + ∑ x ∈ t, x) - (u + u') = (s' * g - u) + (s' * ∑ x ∈ t, x - u') by ring]
        refine (house_add_le _ _).trans ?_
        push_cast
        linarith

theorem house_jetRow_le {m : ℕ} (t : Fin m → 𝓞 F) (B : ℝ) (hB : 1 ≤ B)
    (ht : ∀ i, house ((t i : 𝓞 F) : F) ≤ B) (J : Finset (Fin m)) :
    house ((jetRow t ∅ J : 𝓞 F) : F) ≤ B ^ m := by
  classical
  have h1 : house ((jetRow t ∅ J : 𝓞 F) : F) ≤ B ^ J.card := by
    rw [jetRow_empty]
    induction J using Finset.induction_on with
    | empty => simpa using (house_intCast (K := F) 1).le
    | insert i J hiJ ih =>
      rw [Finset.prod_insert hiJ, Finset.card_insert_of_notMem hiJ, pow_succ']
      push_cast
      exact (house_mul_le _ _).trans (mul_le_mul (ht i) (by simpa using ih) (house_nonneg _)
        (by linarith))
  exact h1.trans (pow_le_pow_right₀ hB (by simpa using J.card_le_univ))

end AbcNumberFields.DegreeFree.NumberSystemOfParts
