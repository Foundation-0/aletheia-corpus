/- Reading edition
Combines height, degree, and growth estimates to rule out the stated large-parameter
configuration and derive a Galois image bound from explicit auxiliary bounds.
-/

module
public import P.AdditionalResults.H.HeightBoundsAndRadicalExtensions
public import P.AdditionalResults.F.FrameTranslationsAndInertia

@[expose] public section

open ArithmeticResults StatementData UpperHalfPlane Matrix Real NumberField Module
open scoped Classical

namespace LargeGaloisImages.J
open H

theorem large_parameter_bounds_contradiction {B A p k d h ϖ l : ℝ} {E D : ℕ} (hB : 10 ^ 80 ≤ B) (hANonneg25 : 0 ≤ A) (AB : A ≤ B) (EB : E ≤ B)
    (hp : B ^ (10 ^ 10 * (E + 4)) ≤ p) (hRootLe2 : p ^ (1 / 4 : ℝ) ≤ k) (hkSqLe : k ^ 2 ≤ p) (hd : B ^ 3 * d ≤ k) (hDPos18 : 0 < D)
    (hDLe30 : D ≤ 360 * d) (h0 : 0 ≤ h) (hVarpiNonneg : 0 ≤ ϖ) (hϖ : p * ϖ ≤ 120 * d * h)
    (h1 : D ≤ p → l ≤ 10 ^ 50 * (D / k + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) * (h + log p ^ 3 + ϖ) +
      10 * log p ^ 2 * (1 + ϖ)) (h2 : h ≤ 12 / 11 * (log p + 7 / 8 * h + ϖ) + A * (l + (1 + log D) ^ E) + 10 ^ 4)
    (h3 : k ^ 2 ≤ 10 ^ 50 * (D + k * √D) * (h + log p ^ 3 + ϖ) + 100 * l) : False := by
  obtain ⟨L1, t1, t2⟩ := log_bounds_of_large_prime hB (by omega) (by push_cast; linarith) hp
  have hOneLeB11 : 1 ≤ B := by linarith
  have p1 := (one_le_pow₀ hOneLeB11).trans hp
  have hOneLe := (one_le_rpow p1 (by norm_num)).trans hRootLe2
  have D1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 hDPos18
  have d0 : 0 < d := by linarith
  have hOneLePow : 1 ≤ (1 + log p) ^ (E + 4) := one_le_pow₀ (by linarith)
  have e : p ^ (1 / 80 : ℝ) = (p ^ (1 / 160 : ℝ)) ^ 2 := by rw [← rpow_mul_natCast (by linarith)]; norm_num
  have hRpowLe := (rpow_le_rpow_of_exponent_le p1 (by norm_num : (1 / 80 : ℝ) ≤ 1 / 4)).trans hRootLe2
  rw [e] at hRpowLe h1
  generalize p ^ (1 / 160 : ℝ) = T at *
  have hBLeSq : B ≤ B ^ 2 := le_self_pow₀ hOneLeB11 two_ne_zero
  have a1 : B ^ 2 * D ≤ k := le_trans (by
    rw [pow_succ B 2, mul_assoc]; gcongr; exact hDLe30.trans (by gcongr; linarith)) hd
  have a2 : D ≤ k := (le_mul_of_one_le_left (by linarith) (by linarith)).trans a1
  have a3 : D ≤ p := a2.trans ((le_self_pow₀ hOneLe two_ne_zero).trans hkSqLe)
  have hSqLeT : B ^ 2 ≤ T := le_trans (by rw [sq]; gcongr; exact le_mul_of_one_le_right (by linarith) hOneLePow) t1
  have T1 : 1 ≤ T := by linarith
  have s := sq_sqrt (zero_le_one.trans hOneLe)
  refine false_of_numeric_bounds (r := √k) (D := D) hB hANonneg25 AB L1 ((pow_le_pow_left₀ (by linarith) (by linarith) 3).trans
    (pow_le_pow_right₀ (by linarith) (by omega))) ((pow_le_pow_left₀ (by positivity)
      (add_le_add_right (log_le_log (by linarith) a3) 1) E).trans (pow_le_pow_right₀ (by linarith) (by omega)))
    (t1.trans (le_sqrt_of_sq_le hRpowLe)) h0 hVarpiNonneg (by positivity) ?_ ?_ (s.symm ▸ a2) (h1 a3) h2
    (by rwa [show 4 = 2 * 2 from rfl, pow_mul, s])
  · have hDivLe10 : D / k ≤ 1 / B ^ 2 := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hRatioBound17 : exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / T ^ 2 ≤ 1 / B ^ 2 := by
      rw [div_le_div_iff₀ (by positivity)   (by linarith), one_mul, sq T]; gcongr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hDivLe10 hRatioBound17) (by norm_num))
      (by linarith)).trans ?_
    rw [show B * (10 ^ 50 * (1 / B ^ 2      + 1 / B ^ 2)) = 2 * 10 ^ 50 / B by field_simp; norm_num,
      div_le_iff₀ (by linarith)]
    linarith
  · have hDivLe10 : B * (1 + log p) ^ (E + 4) ≤ k := (le_mul_of_one_le_left (by positivity) hOneLeB11).trans
      (t1.trans ((le_self_pow₀ T1 two_ne_zero).trans hRpowLe))
    have hRatioBound17 : 10 ^ 80 * d ≤ k := le_trans (by gcongr; exact hB.trans (le_self_pow₀ hOneLeB11 three_ne_zero)) hd
    have hMulLe := mul_le_mul_of_nonneg_right hRatioBound17 h0
    have hMulLeRight := mul_le_mul_of_nonneg_right hkSqLe hVarpiNonneg
    refine (mul_le_mul_of_nonneg_right hDivLe10 hVarpiNonneg).trans (le_of_mul_le_mul_left ?_ (one_pos.trans_le hOneLe))
    linarith [mul_nonneg d0.le h0]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {τ : ℍ} {φ : ModMatrix p}

theorem exists_j_preimage_of_interpretation (hE : Ext) (S : TracelessNonCMWitness ι τ φ) : ∃ j, ι j = modularJ τ := (hE K ι).2 _ fun σ h => by
  obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
  rw [conjugate_j_of_translation r, a]

theorem false_of_height_bound (hW : FinitePlaceFacts2) (hE : Ext) (hS : TorsionIntegralDistinct) (hC : GaloisConjugateTorsion) (hA : QuadraticLogRootDiscriminantBound) (hI : NonCMPrimeWeightBound) {A E d : ℕ}
    (H : GaloisImages2.ArithBounds A E) (hPLarge4 : 37 ≤ p) (hp : (A + E + 10 ^ 80 : ℝ) ^ (10 ^ 10 * (E + 4)) ≤ p)
    (hd : (A + E + 10 ^ 80) ^ 3 * d ≤ primeWeight2 φ) (hK : finrank ℚ K ≤ 60 * d) (S : TracelessNonCMWitness ι τ φ) (ce : IsogenyDegreeCompatible p τ) {j : K}
    (hj : ι j = modularJ τ) (hϖ : p * badReductionHeight p j ≤ finrank ℚ K * (ht j + ht j)) : False := by
  obtain ⟨P, rfl⟩ := exists_frame_tau_eq τ
  obtain ⟨K₁, _, _, ι₁, f₁, a, ha, e₁, d₁⟩ := exists_nth_root_extension_degree_le ι (a := j) three_ne_zero ((modularJ_eq P).symm.trans hj.symm)
  obtain ⟨K₂, _, _, ι₂, f₂, b, hb, e₂, d₂⟩ := exists_nth_root_extension_degree_le ι₁ (a := f₁ j - 1728) two_ne_zero
    ((j_sub_1728_eq_c6_sq2 P).symm.trans (by rw [map_sub, e₁, hj, map_ofNat]))
  obtain ⟨L, hL⟩ := exists_subfield_fixing_iff ι₂ hE (fun σ => GaloisNormalizes σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) (fun σ ρ u v => by
    obtain ⟨M, r, -⟩ := ((hC σ P).2 P S.cm u.2.1 u.2.2).2 p Fact.out
    obtain ⟨M', r', -⟩ := ((hC ρ P).2 P S.cm v.2.1 v.2.2).2 p Fact.out
    obtain ⟨c, k⟩ := plane_norm_of_fixed_cell hS S.cm u.1 r
    obtain ⟨c', k'⟩ := plane_norm_of_fixed_cell hS S.cm v.1 r'
    have t := translation_trans r r'
    exact ⟨⟨P, P, _, c * c', rfl, rfl, t, by rw [Matrix.mul_assoc, k, Matrix.mul_smul, ← Matrix.mul_assoc, k',
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]⟩, t.1, t.2.1⟩)
    fun σ h => ⟨S.fix σ fun x => by rw [← e₁, ← e₂, h], by rw [← ha, ← e₂, h], by rw [← hb, h]⟩
  have S' : TracelessNonCMWitness (ι₂.comp L.subtype) P.τ φ := ⟨S.cm, S.ne, S.tr, fun σ h => ((hL σ).1 h).1⟩
  obtain ⟨i, hi⟩ := exists_j_preimage_of_interpretation hE S'
  obtain ⟨u, hu⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₄ fun σ h => ((hL σ).1 h).2.1
  obtain ⟨v, hV⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₆ fun σ h => ((hL σ).1 h).2.2
  have inj := (ι₂.comp L.subtype).injective
  have hICube : i = u ^ 3 := inj (by rw [map_pow, hi, hu, modularJ_eq])
  have hISubSq : i - 1728 = v ^ 2 := inj (by rw [map_pow, map_sub, hi, hV, ← j_sub_1728_eq_c6_sq2, map_ofNat])
  have e : L.subtype i = f₂.comp f₁ j := ι₂.injective (hi.trans (by rw [RingHom.comp_apply, e₂, e₁, hj]))
  rw [← (hW K₂).2.2.1 K (f₂.comp f₁), ← height_map3 (f₂.comp f₁), ← e, (hW K₂).2.2.1, height_map3] at hϖ
  have hFinrankLe := LinearMap.finrank_le_finrank_of_injective (f := L.subtype.toRatAlgHom.toLinearMap) L.subtype.injective
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (by omega)
  have h0 := ht_nonneg i
  refine large_parameter_bounds_contradiction (d := d) (k := primeWeight2 φ) (le_add_of_nonneg_left (by positivity)) A.cast_nonneg
    (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))
    (by rw [add_right_comm]; exact le_add_of_nonneg_left (by positivity)) hp
    (rpow_le_rpow_of_exponent_le p1 (by split_ifs <;> norm_num)) ?_ hd finrank_pos (by norm_cast; omega) h0
    (heightBridge_nonneg_and_bound hW p 1 i).1 (hϖ.trans ?_) (fun h => hA p L _ P φ i hPLarge4 hi S' ce (Nat.cast_le.1 h) hL)
    (j_height_bound_of_cube_and_square hW H (by omega) hICube hISubSq (hICube ▸ pow_ne_zero _ fun z => (c4_ne_zero_and_c6_ne_zero S.cm).1 (by rw [← hu, z, map_zero]))
      (sub_ne_zero.1 (hISubSq ▸ pow_ne_zero _ fun z => (c4_ne_zero_and_c6_ne_zero S.cm).2 (by rw [← hV, z, map_zero]))))
    (hI p L _ _ φ i hPLarge4 hi S' ce)
  · rw [primeWeight2, ← rpow_mul_natCast (by positivity)]
    exact rpow_le_self_of_one_le p1 (by split_ifs <;> norm_num)
  · have : (finrank ℚ K : ℝ) ≤ 60 * d := by exact_mod_cast hK
    nlinarith

theorem uniform_galois_image_bound_of_arith_bounds (hW : FinitePlaceFacts2) (hE : Ext) (hS : TorsionIntegralDistinct) (hC : GaloisConjugateTorsion) (hT : NonCMGaloisImageReduction) (hM : CompatibleNonCMWitnessExists) (hD : Dual) (hP : BadReductionHeightBound2)
    (hA : QuadraticLogRootDiscriminantBound) (hI : NonCMPrimeWeightBound) : GaloisImages2.UniformBoundStatement5 := fun A E H F _ _ W _ cm p hp => by
  have := Fact.mk hp
  have d1 : 1 ≤ finrank ℚ F := finrank_pos
  have hOneLeB11 : 1 ≤ A + E + 10 ^ 80 := by omega
  have key : ∀ n, 2 ≤ n → n ≤ 4 → (A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)) * finrank ℚ F ^ n < p → 37 ≤ p ∧
      ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : ModMatrix p), finrank ℚ K ≤ 60 * finrank ℚ F →
        TracelessNonCMWitness ι τ φ → φ.det = 0 ∧ n ≠ 4 := fun n hArg hBound h => by
    have c := (Nat.le_mul_of_pos_right _ (by positivity)).trans h.le
    have hPLarge4 : 37 ≤ p := le_trans (by omega) ((Nat.le_self_pow (by omega) _).trans c)
    refine ⟨hPLarge4, fun K _ _ ι τ ψ hK S₀ => by_contra fun z => ?_⟩
    obtain ⟨τ, φ, S, e, ce⟩ := hM p K ι τ ψ hPLarge4 S₀
    have k : ∀ φ : ModMatrix p, φ.det = ψ.det → (A + E + 10 ^ 80) ^ 3 * finrank ℚ F ≤ primeWeight2 φ := fun φ e => by
      have : ((A + E + 10 ^ 80) ^ 3 * finrank ℚ F) ^ n ≤ p := le_trans (by
        rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hOneLeB11 (by omega))) h.le
      refine le_of_pow_le_pow_left₀ (n := n) (by omega) (by unfold primeWeight2; positivity)
        (le_trans (b := (p : ℝ)) (by exact_mod_cast this) ?_)
      rw [primeWeight2, ← rpow_mul_natCast (by positivity), e]
      refine self_le_rpow_of_one_le (Nat.one_le_cast.2 hp.pos) ?_
      have : (2 : ℝ) ≤ n := by exact_mod_cast hArg
      split_ifs with y
      · rw [not_not.1 fun w => z ⟨y, w⟩]; norm_num
      · linarith
    have q := fun τ φ e => @false_of_height_bound p _ K _ _ ι τ φ hW hE hS hC hA hI A E _ H hPLarge4 (by exact_mod_cast c) (k φ e) hK
    obtain ⟨j, hj⟩ := exists_j_preimage_of_interpretation hE S
    by_cases y : φ.det = 0
    · obtain ⟨τ', φ', X, S', e', hESpec, x, d⟩ := hD p K ι τ φ hPLarge4 S y ce
      obtain ⟨j', hj'⟩ := exists_j_preimage_of_interpretation hE S'
      rcases le_total (ht j') (ht j) with l | l
      · exact q τ φ e S ce hj (((hP p K ι τ j hPLarge4 hj).2 τ' j' X hj' x d).trans (by gcongr))
      · exact q τ' φ' (e'.trans (y.symm.trans e)) S' hESpec hj' (((hP p K ι τ' j' hPLarge4 hj').2 τ j _ hj (affineCompatible_adjugate2 x)
          (by simpa [det_adjugate] using d)).trans (by gcongr))
    · exact q τ φ e S ce hj (((hP p K ι τ j hPLarge4 hj).1 φ S y).trans (by gcongr; linarith [ht_nonneg j]))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hPLarge4, k⟩ := key 4 (by norm_num) le_rfl h
    obtain ⟨a, b⟩ := hT F W p hPLarge4 cm
    have : GaloisImages2.ContainsSpecialLinear2 W p := by_contra fun z =>
      let ⟨K, _, _, ι, τ, φ, u, v, _⟩ := b (.inl z); (k K ι τ φ u v).2 rfl
    exact ⟨this, a this⟩
  · obtain ⟨hPLarge4, k⟩ := key 2 le_rfl (by norm_num) h
    have := fun z => let ⟨K, _, _, ι, τ, φ, u, v, w⟩ := (hT F W p hPLarge4 cm).2 z
      show GaloisImages2.hasStableCyclicSubgroup W p ∧ ¬GaloisImages2.HasNormalizerImage W p from w (k K ι τ φ u v).1
    tauto

end LargeGaloisImages.J
