module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.DescentLemmas
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Shear

@[expose] public section

namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas.Descent
open MvPolynomial IntermediateField

def descentB1 (b : ℕ) : ℕ := b + b * (b + 1)

def descentB3 (b : ℕ) : ℕ := descentB1 b + b * descentB1 b + 1

def descentB5 (b : ℕ) : ℕ := (b * b + 1) * descentB3 b + (b * b + 1) + 1

def descentB0 (b : ℕ) : ℕ := descentB1 b * b + b + descentB3 b

def descentBound (b : ℕ) : ℕ :=
  b * (b * b * (descentB0 b + descentB5 b) + b * b) + 3 * b + (descentB1 b * b + b)

theorem descentB1_le_descentB3 (b : ℕ) : descentB1 b ≤ descentB3 b :=
  (Nat.le_add_right (descentB1 b) (b * descentB1 b)).trans (Nat.le_succ _)

theorem succ_le_pow {X : ℕ} (hX : 2 ≤ X) : ∀ b : ℕ, b + 1 ≤ X ^ b
  | 0 => by simp
  | b + 1 => by
    have := succ_le_pow hX b
    rw [pow_succ]; nlinarith

theorem natAbs_sub_mul_le {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 := Nat.mul_le_mul_right (X ^ b) (succ_le_pow hX b)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith

theorem natAbs_add_sum_le {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ} (hX : 2 ≤ X) (hs : s ≤ b)
    (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b) (hy : ∀ i, (y i).natAbs ≤ X ^ b) :
    (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hy' : ∀ i, |y i| ≤ (X : ℤ) ^ b := fun i => by have := hy i; zify at this; exact this
  have hx' : |x| ≤ (X : ℤ) ^ b := by zify at hx; exact hx
  have hP : (b : ℤ) + 1 ≤ (X : ℤ) ^ b := by exact_mod_cast succ_le_pow hX b
  have hs' : (s : ℤ) ≤ b := by exact_mod_cast hs
  have hP0 : (0 : ℤ) ≤ (X : ℤ) ^ b := by positivity
  have hsum : |∑ i, (e i : ℤ) * y i| ≤ s * (b * (X : ℤ) ^ b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.univ, |(e i : ℤ) * y i| ≤ b * (X : ℤ) ^ b := fun i _ => by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul (by exact_mod_cast he i) (hy' i) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp
  zify
  have h3 : (X : ℤ) ^ (3 * b) = (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := by
    rw [show 3 * b = b + b + b by ring, pow_add, pow_add]
  rw [h3]
  have hsq : 1 + (b : ℤ) * b ≤ (X : ℤ) ^ b * (X : ℤ) ^ b := by nlinarith
  have hsb : (s : ℤ) * (b * (X : ℤ) ^ b) ≤ b * (b * (X : ℤ) ^ b) :=
    mul_le_mul_of_nonneg_right hs' (by positivity)
  calc |x + ∑ i, (e i : ℤ) * y i| ≤ |x| + |∑ i, (e i : ℤ) * y i| := abs_add_le _ _
    _ ≤ (X : ℤ) ^ b + b * (b * (X : ℤ) ^ b) := add_le_add hx' (hsum.trans hsb)
    _ = (1 + (b : ℤ) * b) * (X : ℤ) ^ b := by ring
    _ ≤ (X : ℤ) ^ b * (X : ℤ) ^ b * (X : ℤ) ^ b := mul_le_mul_of_nonneg_right hsq hP0

theorem natAbs_pow_mul_le {X B m b' : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b') (hm : m ≤ b') : (h ^ m * c).natAbs ≤ X ^ (B * b' + b') := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add]
  refine Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans ?_) hc
  rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hm)

theorem natDegree_integralNormalization_le {R : Type} [CommRing R] (p : Polynomial R) :
    (Polynomial.integralNormalization p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rw [Polynomial.integralNormalization_coeff, ite_eq_right, Polynomial.coeff_eq_zero_of_natDegree_lt hN, zero_mul]
  intro h
  have := Polynomial.natDegree_eq_of_degree_eq_some h
  omega

theorem coeff_X_pow_add_sum {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases h1 : j = n <;> by_cases h2 : j < n <;> first | omega | simp [h1, h2, Finset.mem_range]

theorem eval₂_minpoly_eq_zero {s : ℕ} (χ : IntMvPolynomialIntegralClosure s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp toInt = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : IntMvPolynomialIntegralClosure s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (IntMvPolynomial s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem nonempty_state_descent (hSC : SmallCalculus) (hHC : HouseCalculus) (hCP : ComplexPoint) (hHR : HouseRoot)
    (hRL : RootLift) (hHM : HouseMinpoly) {G : ℕ → ℕ} (hG : ∀ b, descentBound b ≤ G b) {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : State X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : HasRelation X b S.coords) : Nonempty (State X (G b) s (r + 1) a) := by
  obtain ⟨H, hH0, hHs, hHt⟩ := hrel
  have hb : 1 ≤ b := by omega
  have hsb : s + 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have hGb := hG b
  have h3b : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans hGb
  have hscaleG : descentB1 b * b + b ≤ G b := (Nat.le_add_left _ _).trans hGb
  have hbound : ∀ β, β ≤ descentB0 b + descentB5 b → (s + 1) * (b * b * β + b * b) ≤ G b := fun β hβ =>
    (Nat.mul_le_mul hsb (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hGb)
  obtain ⟨e, h₀, he, hh₀, hlc⟩ := exists_shear_leadingCoeff_eq_C H hH0
  have he' : ∀ i, e i ≤ b := fun i => (he i).trans hHs.1
  obtain ⟨hshS, hshD⟩ := smallPoly_shear hSC e H hX he' hHs
  have hshe := shear_eval₂ e H S.coords
  rw [hHt] at hshe
  set t' : Fin s → ℚ := fun i => S.coords i.succ - e i * S.coords 0 with ht'
  have hh₀X : h₀.natAbs ≤ X ^ descentB1 b := by
    have h := hshS.2 (shear e H).natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact natAbs_le_of_small_C h
  have hD : 1 ≤ (shear e H).natDegree := by
    by_contra h0
    have h0' : (shear e H).natDegree = 0 := by omega
    have hc0 : (shear e H).coeff 0 = C h₀ := by rw [← h0', Polynomial.coeff_natDegree, hlc]
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0', hc0, Polynomial.eval₂_C] at hshe
    simp at hshe
    exact hh₀ hshe
  obtain ⟨χ, hχX⟩ := hCP s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp toInt = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp toInt).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [hχX]
  have hχP : ∀ P : IntMvPolynomial s, χ (toInt P) = algebraMap ℚ ℂ (aeval t' P) := fun P => RingHom.congr_fun hχ P
  have hχC : ∀ c : ℤ, χ (toInt (C c)) = (c : ℂ) := fun c => by rw [hχP]; simp
  have hsh0 : shear e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (shear e H)).map toInt).Monic :=
    (Polynomial.monic_integralNormalization hsh0).map _
  have hlcχ : (χ.comp toInt) (shear e H).leadingCoeff = (h₀ : ℂ) := by rw [hlc, RingHom.comp_apply, hχC]
  have hroot : (((Polynomial.integralNormalization (shear e H)).map toInt).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.coords 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← hlcχ,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂, hshe, map_zero,
      mul_zero]
  obtain ⟨τ, hτroot, hχτ⟩ := hRL s _ χ _ hqm hroot
  have hτH : House X (descentB3 b) τ := by
    refine hHR X (descentB1 b + b * descentB1 b) s _ τ hX hqm (fun j => ?_) hτroot
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]; exact house_mono hHC hX (house_one hHC hX) (Nat.zero_le _)
    · rw [hlc, map_mul, map_pow]
      refine house_mono hHC hX (house_mul hHC hX (house_of_small hHC hX (hshS.2 j))
        (house_pow hHC hX (house_of_small hHC hX (small_C (σ := Fin s) hh₀X)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hqdeg : (((Polynomial.integralNormalization (shear e H)).map toInt).map (IntMvPolynomialIntegralClosure s).val.toRingHom).natDegree
      ≤ b := le_trans (by apply Polynomial.natDegree_map_le) (le_trans (by apply Polynomial.natDegree_map_le)
        ((natDegree_integralNormalization_le _).trans hshD))
  have hval : ∀ y : IntMvPolynomialIntegralClosure s, (IntMvPolynomialIntegralClosure s).val.toRingHom y = (y : ClosureZ s) := fun _ => rfl
  obtain ⟨Eτ, -, hτE, hEτfd, hEτ⟩ := exists_finrank_adjoin_le (⊥ : IntermediateField (IntMvPolynomialFractionRing s) (ClosureZ s)) b
    (τ : ClosureZ s) _ (hqm.map _) hqdeg
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, hval, coe_toInt]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map hτroot)
  rw [IntermediateField.finrank_bot, one_mul] at hEτ
  have hy0H : House X (descentB0 b) (toInt (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    house_mul hHC hX (house_of_small hHC hX (small_C (natAbs_pow_mul_le hX hh₀X S.scale_spec.2 (by omega)))) hτH
  have hy0E : ((toInt (C (h₀ ^ (b - 1) * S.scale)) * τ : IntMvPolynomialIntegralClosure s) : ClosureZ s) ∈ Eτ := by
    have hc : ((toInt (C (h₀ ^ (b - 1) * S.scale)) : IntMvPolynomialIntegralClosure s) : ClosureZ s) ∈ Eτ := by
      rw [coe_toInt]; exact IntermediateField.algebraMap_mem _ _
    rw [MulMemClass.coe_mul]; exact mul_mem hc hτE
  have hpow : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by rw [← pow_succ, Nat.sub_add_cancel hb]
  have hy0χ : χ (toInt (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.coords 0) := by
    rw [map_mul, hχC, hχτ, map_mul, map_mul, map_pow, map_intCast, map_intCast, hpow]
    push_cast; ring
  have hform : ∀ j : Fin r, ∃ y : IntMvPolynomialIntegralClosure s, House X (descentB5 b) y ∧
      (∃ E : IntermediateField (IntMvPolynomialFractionRing s) (ClosureZ s), (y : ClosureZ s) ∈ E ∧ FiniteDimensional (IntMvPolynomialFractionRing s) E ∧
        Module.finrank (IntMvPolynomialFractionRing s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨hMm, hMs, hMe⟩ := S.eqn_spec j
    generalize S.eqn j = M at hMm hMs hMe
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at hMe ⊢
    have hMe' : M.eval₂ (aeval S.coords).toRingHom (S.scale * u) = 0 := hMe
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hMm.coeff_natDegree, map_one, one_mul] at hMe'
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hMe'
    have hz : ∀ k : ℕ, ∃ z : IntMvPolynomialIntegralClosure s,
        House X ((b * (M.natDegree - k) + 1) * descentB3 b + (b * (M.natDegree - k) + 1)) z ∧
        (z : ClosureZ s) ∈ (IntMvPolynomialFractionRing s)⟮(τ : ClosureZ s)⟯ ∧
        ∀ (χ' : IntMvPolynomialIntegralClosure s →+* ℂ) (c : ℂ), χ' τ = h₀ * c →
          χ' z = h₀ ^ (b * (M.natDegree - k)) * (shear e (M.coeff k)).eval₂ (χ'.comp toInt) c := by
      intro k
      obtain ⟨hqS, hqD⟩ := smallPoly_shear hSC e (M.coeff k) hX he' (hMs.2 k)
      refine exists_house_scaled hHC hX _ (hqS.mono hX1 le_rfl (descentB1_le_descentB3 b)) ?_ h₀
        (hh₀X.trans (Nat.pow_le_pow_right hX1 (descentB1_le_descentB3 b))) τ hτH
      rcases lt_or_ge k M.natDegree with hk | hk
      · exact hqD.trans (Nat.le_mul_of_pos_right b (by omega))
      · rcases eq_or_lt_of_le hk with hk' | hk'
        · rw [← hk', hMm.coeff_natDegree]; simp [shear]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']; simp [shear]
    choose z hzH hzK hzχ using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at hMe' hzH hzχ hnb
    have hzχ' : ∀ k, χ (z k) = algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.coords (M.coeff k)) := by
      intro k
      rw [hzχ k χ _ hχτ, hχ, ← Polynomial.hom_eval₂, ht', shear_eval₂, map_mul, map_pow, map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.coords (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.coords (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k = (h₀ : ℚ) ^ (b * n) * (aeval S.coords (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        have hk' : k ≤ n := (Finset.mem_range.mp hk).le
        have : (h₀ : ℚ) ^ (b * n) = (h₀ : ℚ) ^ (b * (n - k)) * (h₀ : ℚ) ^ (b * k) := by
          rw [← pow_add, ← mul_add, Nat.sub_add_cancel hk']
        rw [this]; ring
      have h2 : ((h₀ : ℚ) ^ b * S.scale * u) ^ n = (h₀ : ℚ) ^ (b * n) * (S.scale * u) ^ n := by ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, h2, ← mul_add, add_comm, hMe', mul_zero]
    set Q : Polynomial (IntMvPolynomialIntegralClosure s) := Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k
      with hQ
    have hQc : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 := coeff_X_pow_add_sum n z
    have hQdeg : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [hQc, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hQm : Q.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hQdeg (by rw [hQc, ite_eq_left rfl])
    have hQroot : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, hzχ']
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, hyroot, hyχ⟩ := hRL s Q χ _ hQm hQroot
    refine ⟨y, ?_, ?_, hyχ⟩
    · refine hHR X ((b * b + 1) * descentB3 b + (b * b + 1)) s Q y hX hQm (fun k => ?_) hyroot
      rw [hQc]
      split_ifs with h1 h2
      · exact house_mono hHC hX (house_one hHC hX) (Nat.zero_le _)
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact house_mono hHC hX (hzH k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact house_zero hHC hX _
    · have hle : (IntMvPolynomialFractionRing s)⟮(τ : ClosureZ s)⟯ ≤ Eτ := IntermediateField.adjoin_simple_le_iff.mpr hτE
      obtain ⟨E, -, hyE, hEfd, hE⟩ := exists_finrank_adjoin_le Eτ n (y : ClosureZ s) (Q.map (IntMvPolynomialIntegralClosure s).val.toRingHom)
        (hQm.map _) (le_trans (by apply Polynomial.natDegree_map_le) hQdeg)
        (fun k => by
          rw [Polynomial.coeff_map, hQc]
          split_ifs
          · rw [map_one]; exact one_mem _
          · rw [hval]; exact hle (hzK k)
          · rw [map_zero]; exact zero_mem _)
        (Polynomial.IsRoot.map hyroot)
      exact ⟨E, hyE, hEfd, hE.trans (Nat.mul_le_mul hEτ hnb)⟩
  choose yf hyfH hyfE hyfχ using hform
  have hcoords : (fun j : Fin s => ∑ l, (((shearRows (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [shearRows_mul_inl, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    rfl
  have hform0 : ∑ l, (((shearRows (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l = S.coords 0 := by
    simp only [shearRows_mul_inr, Fin.cons_zero]; rfl
  have hformj : ∀ j : Fin r, ∑ l, (((shearRows (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
      ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by simp only [shearRows_mul_inr, Fin.cons_succ]
  refine ⟨{
    left := shearRows (r := r) e * S.left
    right := S.right * shearCols (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    scale_spec := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.scale_spec.1,
      (natAbs_pow_mul_le hX hh₀X S.scale_spec.2 le_rfl).trans (Nat.pow_le_pow_right hX1 hscaleG)⟩
    eqn := Fin.cons (minpoly (IntMvPolynomial s) (toInt (C (h₀ ^ (b - 1) * S.scale)) * τ)) fun j => minpoly (IntMvPolynomial s) (yf j)
    eqn_spec := fun i => ?_ }⟩
  · show shearRows (r := r) e * S.left * (S.right * shearCols (r := r) e) = 1
    calc shearRows (r := r) e * S.left * (S.right * shearCols (r := r) e) = shearRows (r := r) e * (S.left * S.right) * shearCols (r := r) e := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [S.inv.1, Matrix.mul_one, shearRows_mul_shearCols]
  · show S.right * shearCols (r := r) e * (shearRows (r := r) e * S.left) = 1
    calc S.right * shearCols (r := r) e * (shearRows (r := r) e * S.left) = S.right * (shearCols (r := r) e * shearRows (r := r) e) * S.left := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [shearCols_mul_shearRows, Matrix.mul_one, S.inv.2.1]
  · intro x l
    rcases x with i | j
    · rw [shearRows_mul_inl]
      exact (natAbs_sub_mul_le hX (he' i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [shearRows_mul_inr]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · intro l x
    rcases x with i | j
    · rw [mul_shearCols_inl]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [mul_shearCols_inr_zero]
        exact (natAbs_add_sum_le hX (by omega) he' (S.inv.2.2.2 _ _) (fun _ => S.inv.2.2.2 _ _)).trans
          (Nat.pow_le_pow_right hX1 h3b)
      · rw [mul_shearCols_inr_succ]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · exact (@hHM X (descentB0 b) (b * b) s Eτ hEτfd _ hy0E hX (hEτ.trans (Nat.le_mul_of_pos_left b hb))
          hy0H).1.mono hX1 le_rfl (hbound _ (Nat.le_add_right _ _))
      · simp only [Fin.cons_zero]
        rw [hcoords, hform0, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.coords 0 =
          (h₀ : ℚ) ^ b * S.scale * S.coords 0 by push_cast; ring]
        exact eval₂_minpoly_eq_zero χ t' hχ _ _ hy0χ
    · refine ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      · obtain ⟨E, hyE, hEfd, hE⟩ := hyfE j
        exact (@hHM X (descentB5 b) (b * b) s E hEfd _ hyE hX hE (hyfH j)).1.mono hX1 le_rfl
          (hbound _ (Nat.le_add_left _ _))
      · simp only [Fin.cons_succ]
        rw [hcoords, hformj, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
          (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
        exact eval₂_minpoly_eq_zero χ t' hχ _ _ (hyfχ j)

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas.Descent

namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open Descent

theorem stateDescentOf : StateDescentOf := by
  intro hSC hHC hCP hHR _ hRL _ hHM
  exact ⟨descentBound, fun G _ hG X b s r d a S hd hX hdb hrel =>
    nonempty_state_descent hSC hHC hCP hHR hRL hHM hG S hd hX hdb hrel⟩

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas
