import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.NumberSystemDualFrames

noncomputable section
namespace AbcNumberFields.DegreeFree.NumberSystemOfParts
open NumberField Module AbcNumberFields.DegreeFree

variable {F : Type} [Field F] [NumberField F]

theorem coord_relation {r : ℕ} (s : Fin r → 𝓞 F) (x : Finset (Fin r) → ℝ)
    (hx : ∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * jetRow (fun i => φ (s i)) ∅ J = 0)
    (i : Free.ChooseBasisIndex ℤ (𝓞 F)) :
    ∑ J, ((RingOfIntegers.basis F).repr (jetRow s ∅ J) i : ℝ) * x J = 0 := by
  classical
  set ω := RingOfIntegers.basis F
  set bQ := integralBasis F
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, ← Module.finrank_eq_card_basis bQ]
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let E := Algebra.embeddingsMatrixReindex ℚ ℂ bQ e
  have hE : E.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ bQ
    have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ e
    rw [h0, zero_pow two_ne_zero] at this
    exact (map_eq_zero _).1 this
  let v : Free.ChooseBasisIndex ℤ (𝓞 F) → ℂ :=
    fun k => ∑ J, ((ω.repr (jetRow s ∅ J) k : ℤ) : ℂ) * (x J : ℂ)
  have hv : Matrix.vecMul v E = 0 := by
    funext j
    have hφ := hx ((e j : F →ₐ[ℚ] ℂ) : F →+* ℂ)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, E, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_symm, v]
    rw [← hφ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hJ : ((jetRow s ∅ J : 𝓞 F) : F) = ∑ k, ((ω.repr (jetRow s ∅ J) k : ℤ) : F) * (bQ k) := by
      conv_lhs => rw [← ω.sum_repr (jetRow s ∅ J)]
      simp [bQ, integralBasis_apply, zsmul_eq_mul]
      rfl
    have hφJ : jetRow (fun i => (e j : F →ₐ[ℚ] ℂ) (s i : F)) ∅ J =
        (e j : F →ₐ[ℚ] ℂ) ((jetRow s ∅ J : 𝓞 F) : F) := by
      simp [jetRow_empty, map_prod]
    simp only [RingHom.coe_coe] at hφJ ⊢
    rw [hφJ, hJ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_intCast, Equiv.refl_symm, Equiv.refl_apply]
    ring
  have hv0 := Matrix.eq_zero_of_vecMul_eq_zero hE hv
  have hvi : v i = 0 := congrFun hv0 i
  have : ((∑ J, ((ω.repr (jetRow s ∅ J) i : ℤ) : ℝ) * x J : ℝ) : ℂ) = 0 := by
    rw [← hvi]; push_cast; rfl
  exact_mod_cast this

theorem exists_functional_basis (y : Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) :
    ∃ Y : F →ₗ[ℚ] ℝ, ∀ x : 𝓞 F, Y (x : F) = ∑ i, y i * ((RingOfIntegers.basis F).repr x i : ℝ) := by
  refine ⟨∑ i, y i • ((Algebra.linearMap ℚ ℝ).comp ((integralBasis F).coord i)), fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, smul_eq_mul,
    RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]
  simp

theorem exists_functional_of_not_mem (I : AddSubgroup (𝓞 F)) (x₀ : 𝓞 F) (hx₀ : x₀ ∉ I) :
    ∃ Y : F →ₗ[ℚ] ℝ, (∀ x ∈ I, ∃ m : ℤ, Y (x : F) = m) ∧ ¬ ∃ m : ℤ, Y (x₀ : F) = m := by
  classical
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x₀ : 𝓞 F ⧸ I)) (mt (QuotientAddGroup.eq_zero_iff x₀).1 hx₀)
  let ψ : 𝓞 F →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' I)
  choose q hq using fun i => QuotientAddGroup.mk_surjective (ψ (RingOfIntegers.basis F i))
  obtain ⟨Y, hY⟩ := exists_functional_basis (F := F) (fun i => (q i : ℝ))
  let v : 𝓞 F → ℚ := fun x => ∑ i, q i * ((RingOfIntegers.basis F).repr x i : ℚ)
  have hYv : ∀ x : 𝓞 F, Y (x : F) = (v x : ℝ) := fun x => by
    rw [hY]; simp [v]
  have key : ∀ x : 𝓞 F, ψ x = (QuotientAddGroup.mk' _ : ℚ →+ AddCircle (1 : ℚ)) (v x) := by
    intro x
    conv_lhs => rw [← (RingOfIntegers.basis F).sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← hq i, mul_comm, ← zsmul_eq_mul, map_zsmul]
    rfl
  have hint : ∀ x : 𝓞 F, ψ x = 0 ↔ ∃ m : ℤ, Y (x : F) = m := by
    intro x
    rw [key, hYv]
    change ((v x : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← hn]; simp⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : (v x : ℝ) = ((m : ℚ) : ℝ) := by rw [hm]; simp
      rw [Rat.cast_injective this]; simp
  refine ⟨Y, fun x hx => (hint x).1 ?_, fun h => hχ ((hint x₀).2 h)⟩
  change χ (QuotientAddGroup.mk' I x) = 0
  rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]

theorem isNumberSystem_of_core {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F)
    (e : Fin a ↪ Fin r) (hse : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ)
    (G : ℝ) (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((value sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (εK C HM Λ : ℝ) (hεK : 0 < εK) (hC : 0 ≤ C)
    (hHM : ∀ J, house ((jetRow s ∅ J : 𝓞 F) : F) ≤ HM)
    (hcore : ∀ (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ), 0 ≤ η → η ≤ εK →
      (∀ J, |(ξ J : ℝ) - Y ((jetRow s ∅ J : 𝓞 F) : F)| ≤ η) →
      ∃ h : F, InDual (id : 𝓞 F → 𝓞 F) h ∧
        ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x)
    (hsmall : εK * (1 + C * HM) < 1) (hKC : KernelCovering)
    (hΛ1 : ((2 : ℝ) ^ r) ^ 2 / εK ≤ Real.exp Λ) (hΛ2 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ) :
    IsNumberSystem s Λ := by
  classical
  set ω := RingOfIntegers.basis F with hω
  have hrepr : ∀ (c : Finset (Fin r) → ℤ) i,
      ω.repr (value s c) i = ∑ J, c J * ω.repr (jetRow s ∅ J) i := by
    intro c i
    simp only [value, jetRow_empty, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  have hzero : ∀ c : Finset (Fin r) → ℤ, (∀ i, ∑ J, c J * ω.repr (jetRow s ∅ J) i = 0) →
      value s c = 0 := by
    intro c h
    refine (LinearEquiv.map_eq_zero_iff ω.repr).1 (Finsupp.ext fun i => ?_)
    rw [hrepr, h i, Finsupp.coe_zero, Pi.zero_apply]
  have htrv : ∀ (h : F) (c : Finset (Fin r) → ℤ), Algebra.trace ℚ F (h * ((value s c : 𝓞 F) : F)) =
      ∑ J, (c J : ℚ) * Algebra.trace ℚ F (h * (jetRow s ∅ J : 𝓞 F)) := by
    intro h c
    rw [value_coe, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, trace_intCast_mul]
  let eN : Finset (Fin r) ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq (by simp)
  let eι := Fintype.equivFin (Free.ChooseBasisIndex ℤ (𝓞 F))
  let M : Matrix (Fin (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)))) (Fin (2 ^ r)) ℤ :=
    Matrix.of fun i j => ω.repr (jetRow s ∅ (eN.symm j)) (eι.symm i)
  have hmul : ∀ k : Fin (2 ^ r) → ℤ, M.mulVec k = 0 → value s (k ∘ eN) = 0 := by
    intro k hk
    refine hzero _ fun i => ?_
    have h1 := congrFun hk (eι i)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Equiv.symm_apply_apply,
      Pi.zero_apply] at h1
    rw [← h1, ← Equiv.sum_comp eN]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [mul_comm]
  have hK := hKC (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F))) (2 ^ r) M εK hεK (by
    intro ξ y hξy k hk
    obtain ⟨Y, hY⟩ := exists_functional_basis (fun i => y (eι i))
    have hYJ : ∀ J, Y ((jetRow s ∅ J : 𝓞 F) : F) = ∑ i', y i' * (M i' (eN J) : ℝ) := by
      intro J
      rw [hY, ← Equiv.sum_comp eι]
      simp [M, hω]
    obtain ⟨h, hhI, hhY⟩ := hcore Y (ξ ∘ eN) εK hεK.le le_rfl (fun J => by
      rw [hYJ]; exact hξy (eN J))
    choose m hm using fun J => hhI (jetRow s ∅ J)
    have heq : ∀ J, ξ (eN J) = m J := by
      intro J
      have h1 := hhY ((jetRow s ∅ J : 𝓞 F) : F)
      have h2 : |(ξ (eN J) : ℝ) - Y ((jetRow s ∅ J : 𝓞 F) : F)| ≤ εK := by
        rw [hYJ]; exact hξy (eN J)
      have h3 : ((Algebra.trace ℚ F (h * ((jetRow s ∅ J : 𝓞 F) : F)) : ℚ) : ℝ) = (m J : ℝ) := by
        have := hm J; simp only [id] at this; rw [this]; simp
      rw [h3] at h1
      have h4 : εK * C * house ((jetRow s ∅ J : 𝓞 F) : F) ≤ εK * C * HM :=
        mul_le_mul_of_nonneg_left (hHM J) (by positivity)
      have h5 : |((ξ (eN J) - m J : ℤ) : ℝ)| < 1 := by
        push_cast
        calc |(ξ (eN J) : ℝ) - m J|
            = |((ξ (eN J) : ℝ) - Y ((jetRow s ∅ J : 𝓞 F) : F)) +
                (Y ((jetRow s ∅ J : 𝓞 F) : F) - m J)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ < 1 := by nlinarith
      have h6 : |ξ (eN J) - m J| < 1 := by exact_mod_cast h5
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h6)
    have hv := hmul k hk
    have ht := htrv h (k ∘ eN)
    rw [hv] at ht
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h0, mul_zero, map_zero] at ht
    have h7 : ((∑ J, m J * (k ∘ eN) J : ℤ) : ℚ) = 0 := by
      push_cast
      rw [ht]
      refine Finset.sum_congr rfl fun J _ => ?_
      have := hm J; simp only [id] at this; rw [this]; ring
    have h8 : ∑ J, m J * (k ∘ eN) J = 0 := by exact_mod_cast h7
    rw [dotProduct, ← Equiv.sum_comp eN, ← h8]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [heq]; rfl)
  have hnear : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ,
      ∑ J, (x J : ℂ) * jetRow (fun i => φ (s i)) ∅ J = 0) →
      ∃ c, value s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ := by
    intro x hx
    obtain ⟨k, hk0, hkd⟩ := hK (x ∘ eN.symm) (fun i => by
      have h1 := coord_relation s x hx (eι.symm i)
      rw [← h1, ← Equiv.sum_comp eN]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp [M, mul_comm, hω])
    refine ⟨k ∘ eN, hmul k hk0, fun J => ?_⟩
    have h1 := hkd (eN J)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
    refine h1.trans (le_trans ?_ hΛ1)
    push_cast
    rfl
  have hvadd : ∀ c c' : Finset (Fin r) → ℤ, value s (c + c') = value s c + value s c' := by
    intro c c'
    simp [value, add_mul, Finset.sum_add_distrib]
  have honto : ∀ x : 𝓞 F, ∃ c, value s c = x := by
    let V : (Finset (Fin r) → ℤ) →+ 𝓞 F :=
      { toFun := fun c => value s c
        map_zero' := by simp [value]
        map_add' := hvadd }
    intro x₀
    by_contra hno
    have hx₀ : x₀ ∉ V.range := fun ⟨c, hc⟩ => hno ⟨c, hc⟩
    obtain ⟨Y, hYI, hYx⟩ := exists_functional_of_not_mem V.range x₀ hx₀
    have hmono : ∀ J, jetRow s ∅ J ∈ V.range := fun J => ⟨Pi.single J 1, by
      simp [V, value, Pi.single_apply]⟩
    choose ξ hξ using fun J => hYI _ (hmono J)
    obtain ⟨h, hhI, hhY⟩ := hcore Y ξ 0 le_rfl hεK.le (fun J => by rw [hξ J]; simp)
    obtain ⟨m, hm⟩ := hhI x₀
    refine hYx ⟨m, ?_⟩
    have h1 := hhY (x₀ : F)
    rw [zero_mul, zero_mul] at h1
    have h2 := abs_nonpos_iff.1 h1
    simp only [id] at hm
    rw [hm] at h2
    push_cast at h2
    linarith
  refine ⟨fun x => ?_, hnear⟩
  let q : Fin (finrank ℚ F) → ℝ := fun i => ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)
  let P : Fin (finrank ℚ F) → Finset (Fin r) → ℝ :=
    fun i J => ∑ J', if J'.map e = J then (c i J' : ℝ) else 0
  let X : Finset (Fin r) → ℝ := fun J => ∑ i, q i * P i J
  have hPc : ∀ i J, ((P i J : ℝ) : ℂ) = ∑ J', if J'.map e = J then (c i J' : ℂ) else 0 := by
    intro i J
    simp only [P]
    push_cast
    refine Finset.sum_congr rfl fun J' _ => ?_
    split_ifs <;> simp
  have hPsum : ∀ i (w : Finset (Fin r) → ℂ),
      ∑ J, ((P i J : ℝ) : ℂ) * w J = ∑ J', (c i J' : ℂ) * w (J'.map e) := by
    intro i w
    simp_rw [hPc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]
  have hPle : ∀ i J, |P i J| ≤ 2 * G := by
    intro i J
    by_cases hJ : ∃ J' : Finset (Fin a), J'.map e = J
    · obtain ⟨J', rfl⟩ := hJ
      have : P i (J'.map e) = c i J' := by
        simp only [P]
        rw [Finset.sum_eq_single J']
        · simp
        · intro J'' _ hne; simp [Finset.map_inj, hne]
        · simp
      rw [this]; exact hc i J'
    · push_neg at hJ
      have : P i J = 0 := Finset.sum_eq_zero fun J' _ => by simp [hJ J']
      rw [this, abs_zero]; linarith
  obtain ⟨c₀, hc₀⟩ := honto x
  have hφJ : ∀ (φ : F →+* ℂ) J, jetRow (fun i => φ (s i)) ∅ J = φ ((jetRow s ∅ J : 𝓞 F) : F) := by
    intro φ J; simp [jetRow_empty, map_prod]
  have hrel : ∀ φ : F →+* ℂ,
      ∑ J, (((X J - c₀ J : ℝ)) : ℂ) * jetRow (fun i => φ (s i)) ∅ J = 0 := by
    intro φ
    simp_rw [hφJ]
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h1 : ∑ J, (c₀ J : ℂ) * φ ((jetRow s ∅ J : 𝓞 F) : F) = φ (x : F) := by
      rw [← hc₀, value_coe, map_sum]; simp
    rw [h1]
    have h2 : ∀ i, ∑ J, (q i : ℂ) * (((P i J : ℝ) : ℂ) * φ ((jetRow s ∅ J : 𝓞 F) : F)) =
        (q i : ℂ) * φ ((value sc (c i) : 𝓞 F) : F) := by
      intro i
      rw [← Finset.mul_sum, hPsum i (fun J => φ ((jetRow s ∅ J : 𝓞 F) : F))]
      congr 1
      rw [value_coe, map_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [jetRow_map s sc e hse]; simp
    have h3 : ∑ J, ((X J : ℝ) : ℂ) * φ ((jetRow s ∅ J : 𝓞 F) : F) =
        ∑ i, (q i : ℂ) * φ ((value sc (c i) : 𝓞 F) : F) := by
      simp only [X]
      push_cast
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h2 i
    rw [h3]
    conv_rhs => rw [dual_expand_left hb (x : F)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Rat.smul_def, q]
  obtain ⟨c₁, hc₁0, hc₁⟩ := hnear (fun J => X J - c₀ J) hrel
  refine ⟨c₀ + c₁, by rw [hvadd, hc₀, hc₁0, add_zero], fun J => ?_⟩
  have hq : ∀ i, |q i| ≤ finrank ℚ F * (4 / G * house (x : F)) := by
    intro i
    have hbi : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    refine (abs_trace_le _).trans (mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hbi (house_nonneg _))) (Nat.cast_nonneg _))
  have hX : |X J| ≤ Real.exp Λ * house (x : F) := by
    have hhx := house_nonneg (x : F)
    calc |X J| ≤ ∑ i, |q i * P i J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), finrank ℚ F * (4 / G * house (x : F)) * (2 * G) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hq i) (hPle i J) (abs_nonneg _) (by positivity)
      _ = 8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) := by
          simp [Finset.card_univ]; field_simp; ring
      _ ≤ Real.exp Λ * house (x : F) := mul_le_mul_of_nonneg_right hΛ2 hhx
  have h1 := hc₁ J
  simp only [Pi.add_apply, Int.cast_add]
  calc |(c₀ J : ℝ) + c₁ J| = |X J - (X J - c₀ J - c₁ J)| := by ring_nf
    _ ≤ |X J| + |X J - c₀ J - c₁ J| := abs_sub _ _
    _ ≤ Real.exp Λ * house (x : F) + Real.exp Λ := add_le_add hX h1
    _ = Real.exp Λ * (1 + house (x : F)) := by ring

theorem jetRow_union {r : ℕ} (s : Fin r → 𝓞 F) {A B : Finset (Fin r)} (hAB : Disjoint A B) :
    ((jetRow s ∅ (A ∪ B) : 𝓞 F) : F) = ((jetRow s ∅ A : 𝓞 F) : F) * ((jetRow s ∅ B : 𝓞 F) : F) := by
  simp [jetRow_empty, Finset.prod_union hAB]

theorem house_value_le {r : ℕ} (t : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    house ((value t c : 𝓞 F) : F) ≤ ∑ J, |(c J : ℝ)| * house ((jetRow t ∅ J : 𝓞 F) : F) := by
  rw [value_coe]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs]

theorem near_integral_of_digits {r a₁ a₃ a₄ : ℕ} (s : Fin r → 𝓞 F)
    (sc : Fin a₁ → 𝓞 F) (e₁ : Fin a₁ ↪ Fin r) (hse₁ : ∀ j, s (e₁ j) = sc j)
    (tf : Fin a₃ → 𝓞 F) (e₃ : Fin a₃ ↪ Fin r) (hse₃ : ∀ j, s (e₃ j) = tf j)
    (ti : Fin a₄ → 𝓞 F) (e₄ : Fin a₄ ↪ Fin r) (hse₄ : ∀ j, s (e₄ j) = ti j)
    (hdisj : ∀ i j, e₁ i ≠ e₄ j) (c : Fin (finrank ℚ F) → Finset (Fin a₁) → ℤ) (G : ℝ)
    (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((value sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hbh : ∀ i, house ((value sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (h : F) (hh : InDual (fun i => value sc (c i)) h) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (h * (jetRow s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    (a : 𝓞 F) (ε : ℝ) (hah : NearDual (id : 𝓞 F → 𝓞 F) ((a : F) * h) ε) (Bf HT Bz : ℝ)
    (hfin : ∀ x : 𝓞 F, ∃ cf, a ∣ x - value tf cf ∧ ∀ J, |(cf J : ℝ)| ≤ Bf)
    (hHT : ∀ J, house ((jetRow tf ∅ J : 𝓞 F) : F) ≤ HT)
    (hinf : ∀ x : 𝓞 F, ∃ (ci : Fin (finrank ℚ F) → Finset (Fin a₄) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, value ti (ci i) * value sc (c i) + a * x₁ ∧ house (x₁ : F) ≤ Bz ∧
      ∀ i J, |(ci i J : ℝ)| ≤ Bz * (1 + house ((a * x : 𝓞 F) : F)))
    (x : 𝓞 F) : ∃ m : ℤ, |((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) - m| ≤
      2 ^ a₃ * Bf * η + finrank ℚ F * 2 ^ a₄ *
        (Bz * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * Bf * HT))) * 2 ^ a₁ * (2 * G) * η +
      finrank ℚ F * ε * Bz := by
  classical
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ ∅)
  have hBz : 0 ≤ Bz := by
    obtain ⟨_, x₁, _, hx₁, _⟩ := hinf 0
    exact (house_nonneg _).trans hx₁
  have hBf : 0 ≤ Bf := by
    obtain ⟨cf, _, hcf⟩ := hfin 0
    exact (abs_nonneg _).trans (hcf ∅)
  have hHT0 : 0 ≤ HT := (house_nonneg _).trans (hHT ∅)
  let q : Fin (finrank ℚ F) → ℚ := fun i => Algebra.trace ℚ F (b' i * (x : F))
  let x' : 𝓞 F := x - ∑ i, ⌊q i⌋ • value sc (c i)
  have hx'F0 : ((x' : 𝓞 F) : F) = (x : F) - ∑ i, ((⌊q i⌋ : ℤ) : ℚ) • ((value sc (c i) : 𝓞 F) : F) := by
    simp [x', Rat.smul_def]
  have hx'F : ((x' : 𝓞 F) : F) = ∑ i, (q i - ⌊q i⌋ : ℚ) • ((value sc (c i) : 𝓞 F) : F) := by
    rw [hx'F0]
    conv_lhs => enter [1]; rw [dual_expand_left hb (x : F)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  have hx'h : house ((x' : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) := by
    rw [hx'F]
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ i, house ((q i - ⌊q i⌋ : ℚ) • ((value sc (c i) : 𝓞 F) : F))
        ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := by
          refine Finset.sum_le_sum fun i _ => (house_ratSmul_le _ _).trans ?_
          have h0 : (q i - ⌊q i⌋ : ℚ) = Int.fract (q i) := rfl
          have h1 : |((q i - ⌊q i⌋ : ℚ) : ℝ)| ≤ 1 := by
            rw [h0, abs_le]
            constructor
            · have : (0 : ℝ) ≤ ((Int.fract (q i) : ℚ) : ℝ) := Rat.cast_nonneg.2 (Int.fract_nonneg _)
              linarith
            · exact_mod_cast (Int.fract_lt_one (q i)).le
          calc |((q i - ⌊q i⌋ : ℚ) : ℝ)| * house ((value sc (c i) : 𝓞 F) : F) ≤ 1 * (2 * G) :=
                mul_le_mul h1 (hbh i) (house_nonneg _) zero_le_one
            _ = 2 * G := one_mul _
      _ = finrank ℚ F * (2 * G) := by simp [Finset.card_univ]
  choose n hn using hh
  have htrx : ((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) =
      ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) + ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) := by
    have : (x : F) = (x' : F) + ∑ i, ((⌊q i⌋ : ℤ) : F) * ((value sc (c i) : 𝓞 F) : F) := by
      rw [hx'F0]; simp [Rat.smul_def]
    rw [this, mul_add, map_add, Finset.mul_sum, map_sum]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, trace_intCast_mul, hn i]
    push_cast; ring
  obtain ⟨cf, ⟨z, hz⟩, hcf⟩ := hfin x'
  obtain ⟨ci, z₁, hz₁, hz₁h, hci⟩ := hinf z
  obtain ⟨δ, hδ, hδh⟩ := hah
  have hvh : house ((value tf cf : 𝓞 F) : F) ≤ 2 ^ a₃ * Bf * HT := by
    refine (house_value_le tf cf).trans ?_
    calc ∑ J, |(cf J : ℝ)| * house ((jetRow tf ∅ J : 𝓞 F) : F) ≤ ∑ _J : Finset (Fin a₃), Bf * HT :=
          Finset.sum_le_sum fun J _ => mul_le_mul (hcf J) (hHT J) (house_nonneg _) hBf
      _ = 2 ^ a₃ * Bf * HT := by simp [Finset.card_univ]; ring
  have haz : house ((a * z : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) + 2 ^ a₃ * Bf * HT := by
    rw [← hz]
    have e1 : ((x' - value tf cf : 𝓞 F) : F) = (x' : F) + ((-1 : ℤ) : F) * ((value tf cf : 𝓞 F) : F) := by
      push_cast; ring
    rw [e1]
    refine (house_add_le _ _).trans (add_le_add hx'h ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    simpa using hvh
  set Bci := Bz * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * Bf * HT)) with hBci
  have hci' : ∀ i J, |(ci i J : ℝ)| ≤ Bci := fun i J =>
    (hci i J).trans (mul_le_mul_of_nonneg_left (by linarith) hBz)
  have hBci0 : 0 ≤ Bci := (abs_nonneg _).trans (hci' ⟨0, Module.finrank_pos⟩ ∅)
  have hx'eq : x' = value tf cf + (∑ i, value ti (ci i) * value sc (c i) + a * z₁) := by
    rw [← hz₁, ← hz]; ring
  have hT1 : ((value tf cf : 𝓞 F) : F) = ∑ J, (cf J : F) * ((jetRow s ∅ (J.map e₃) : 𝓞 F) : F) := by
    rw [value_coe]
    simp_rw [jetRow_map s tf e₃ hse₃]
  have hT2 : ((∑ i, value ti (ci i) * value sc (c i) : 𝓞 F) : F) =
      ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
        ((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : F) * ((jetRow s ∅ (k.2.1.map e₄ ∪ k.2.2.map e₁) : 𝓞 F) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap, Int.cast_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, value_coe, value_coe, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
    have hd : Disjoint (J.map e₄) (J'.map e₁) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map]
      rintro _ ⟨j, _, rfl⟩ ⟨j', _, hj'⟩
      exact hdisj j' j hj'
    rw [jetRow_union s hd, jetRow_map s ti e₄ hse₄, jetRow_map s sc e₁ hse₁]
    ring
  obtain ⟨m3, hm3⟩ := hδ z₁
  simp only [id] at hm3
  have E1 := trace_comb_near s h ξ η hξ cf (fun J => J.map e₃)
  have E2 := trace_comb_near s h ξ η hξ (fun k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁) =>
    ci k.1 k.2.1 * c k.1 k.2.2) (fun k => k.2.1.map e₄ ∪ k.2.2.map e₁)
  rw [← hT1] at E1
  rw [← hT2] at E2
  have E3 : |((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)| ≤ finrank ℚ F * ε * Bz := by
    refine (abs_trace_le _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul hδh hz₁h (house_nonneg _) ((house_nonneg _).trans hδh)
  have hS1 : ∑ J, |(cf J : ℝ)| ≤ 2 ^ a₃ * Bf := by
    calc ∑ J, |(cf J : ℝ)| ≤ ∑ _J : Finset (Fin a₃), Bf := Finset.sum_le_sum fun J _ => hcf J
      _ = 2 ^ a₃ * Bf := by simp [Finset.card_univ]
  have hS2 : ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      |((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : ℝ)| ≤ finrank ℚ F * 2 ^ a₄ * Bci * 2 ^ a₁ * (2 * G) := by
    calc _ ≤ ∑ _k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁), Bci * (2 * G) := by
          refine Finset.sum_le_sum fun k _ => ?_
          push_cast
          rw [abs_mul]
          exact mul_le_mul (hci' _ _) (hc _ _) (abs_nonneg _) hBci0
      _ = _ := by simp [Finset.card_univ]; ring
  have htr' : ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) =
      ((Algebra.trace ℚ F (h * ((value tf cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, value ti (ci i) * value sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      (((Algebra.trace ℚ F (δ * (z₁ : F)) : ℚ) : ℝ) +
        ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)) := by
    rw [hx'eq]
    push_cast
    rw [← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_add, ← map_add, ← map_add, ← map_add]
    congr 2
    ring
  refine ⟨(∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
    (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + m3, ?_⟩
  rw [htrx, htr', hm3]
  have eq : ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) +
      (((Algebra.trace ℚ F (h * ((value tf cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, value ti (ci i) * value sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((((m3 : ℤ) : ℚ) : ℝ) + ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ))) -
      ((((∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
        (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + m3 : ℤ)) : ℝ) =
      (((Algebra.trace ℚ F (h * ((value tf cf : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ J, cf J * ξ (J.map e₃) : ℤ) : ℝ)) +
      (((Algebra.trace ℚ F (h * ((∑ i, value ti (ci i) * value sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁) : ℤ) : ℝ)) +
      ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ) := by
    push_cast; ring
  rw [eq]
  refine (abs_add_three _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hS1 hη
  have := mul_le_mul_of_nonneg_right hS2 hη
  linarith

end AbcNumberFields.DegreeFree.NumberSystemOfParts
