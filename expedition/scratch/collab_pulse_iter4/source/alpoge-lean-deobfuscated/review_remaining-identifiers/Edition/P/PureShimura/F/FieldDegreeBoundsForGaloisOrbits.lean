/- Reading edition
Bounds the degree of number field extensions over which Galois conjugates of a period
point fall into a finite set, ensuring level-three trivial congruence and eventual
triviality at larger levels.
-/

import P.PureShimura.G.GaloisConjugatesAndFieldDegreeBounds
import P.Siegel.S.SubfoliationAssembly
import P.Siegel.T.ThetaLevelCongruences

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex Siegel2 Siegel2.ThetaAndLieBounds IntermediateField
variable {g : ℕ}

open Siegel2.ThetaAndLieBounds.T in
theorem exists_field_ext_bound_of_finite_orbit (h2 : GramDeterminantBounds) (d1 : ThetaStandardAndRational) (f1 : ThetaMatrixArithmetic.pairedRowProduct) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) :
    ∃ C : ℕ, ∀ (τ : CoordinateFamily g) (k : ComplexSubfield) (S : Finset (CoordinateFamily g)), FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
      (∀ σ, Invariant2 k σ → ∃ (τ' : CoordinateFamily g) (u : _) (γ : SubFamily g), GaloisCompatibleData σ τ τ' u ∧ act2 γ.1 τ' ∈ S) →
        ∃ k₁, k ≤ k₁ ∧ Support2 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card) := by
  classical
  have hMPos : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (LayeredIndex g M → LayeredIndex g M)) ×ˢ
    Fintype.piFinset fun _ : LayeredIndex g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, hMulLeftLe⟩ := f1 k (LayeredIndex g M × LayeredIndex g M) (fun p => valueRatio M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * thetaConstantAtLevel M w.2 (w.1.1 p.2) / (w.1.2 p.1 * thetaConstantAtLevel M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, hKappaMem7, v⟩ := m.val
      obtain ⟨π, ζ, hTraceBounds, -, hTopGram⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := hTopGram τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff hMPos.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 scaled_C_zero_add_beta_le_C_zero_aux using fun c : LayeredIndex g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (thetaConstantAtLevel M τ c) = κ / s * (ξ c / ζ (f c) * thetaConstantAtLevel M (act2 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using hTraceBounds (f c)
        rw [scaled_C_zero_add_beta_le_C_zero_aux] at this
        rw [s2, show σ (thetaConstantAtLevel M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), act2 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset hMPos _).2 (by rw [div_pow, x1, hTraceBounds, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [valueRatio, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero hKappaMem7 s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => hMulLeftLe (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

open ThetaMatrixArithmetic in
theorem frobenius_bounded (routing_lower_bound : GramDeterminantBounds) (base : Siegel2.ThetaBaseExistence) (a1 : NormalizedThetaGaloisExistence) (hMulLeftLe : GaloisCompositionAndLevelFourAction) (d : ThetaStandardAndRational) (c2 : LevelFourPeriodicVectorsFixed) (g : ℕ) :
    EventuallyOnPositiveMultiples fun M => ∀ (τ : CoordinateFamily g) k σ, Support2 M k τ → Invariant2 k σ → ∃ u, GaloisCompatibleData σ τ τ u ∧ Siegel2.CongruentMod M (u M) 1 := by
  refine frobeniusData_mono (frobeniusData_and2 (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨baseData, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast isPrimitiveRoot_ex_inv (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_mem_subfield hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_int_div] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : Siegel2.CongruentMod (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, hKappaMem7, h⟩ := mk.val
  replace h : ∀ c, σ (thetaConstantAtLevel M τ c) = κ * thetaConstantAtLevel M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [shift_survives_zero_eq_self] at p
    rw [theta_level_eq_shifted d hk.1, theta_level_eq_shifted d mk.tgt, ← theta_rational_eq_shifted d hk.1, h M _ (by positivity) dvd_rfl, theta_rational_eq_shifted d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := ThetaMatrixArithmetic.matrix_congr_iff_exists_smul.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, reduce2, reduce2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, hTSpec⟩ := B.ratIndicator τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 hTSpec c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * thetaConstantAtLevel M τ c₀ / σ (thetaConstantAtLevel M τ c₀), div_ne_zero (mul_ne_zero hKappaMem7 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [valueRatio, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have hParity := (B.hLiftCongr γ hγ).imp (matrix_congr_of_dvd (baseData.mul_left 2)) (matrix_congr_of_dvd (baseData.mul_left 2))
  have hDvd : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (congr_iff_reduce_eq.1 (mk.action_entry_compatible M _ (by positivity) hDvd)).trans (congr_iff_reduce_eq.1 (matrix_congr_of_dvd hDvd u1))
  have m1 := (hMulLeftLe g).1 σ _ _ _ _ _ _ mk ((hMulLeftLe g).2 γ τ' mk.tgt hParity)
  obtain e | e := (B.hLiftCongr γ hγ).imp (matrix_congr_of_dvd (Dvd.intro_left 2 rfl)) (matrix_congr_of_dvd (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [congr_iff_reduce_eq, map_mul, u4, map_one, mul_one] using e⟩
  · have hNegMem := (hMulLeftLe g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (congr_iff_reduce_eq.2 rfl))
    rw [(routing_lower_bound g).1 (Subtype.val (⟨-1, _⟩ : SubFamily g)), show intToRat (-1 : MatrixFamily g ℤ) = -1 from (cast_int_neg _).trans (congrArg _ cast_int_one),
      ((routing_lower_bound g).2.2.1 _).2] at hNegMem
    exact ⟨_, (hMulLeftLe g).1 σ _ _ _ _ _ _ m1 hNegMem, by
      simp only [congr_iff_reduce_eq, map_mul, u4, congr_iff_reduce_eq.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩

theorem exists_bounded_ext_with_level_three (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (base : Siegel2.ThetaBaseExistence) (a1 : NormalizedThetaGaloisExistence) (hThetaAux24 : ThetaStandardAndRational) (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (g : ℕ) :
    ∃ C : ℕ, ∀ (k : ComplexSubfield) (τ : CoordinateFamily g) (S : Finset (CoordinateFamily g)), FiniteDimensional ℚ k →
      (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ (τ' : CoordinateFamily g) (u : _) (γ : SubFamily g), GaloisCompatibleData σ τ τ' u ∧ act2 γ.1 τ' ∈ S) →
        ∃ k' : ComplexSubfield, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ C * Module.finrank ℚ k * S.card ∧
          ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, GaloisCompatibleData σ τ τ v ∧ Siegel2.CongruentMod 3 (v 3) 1 := by
  obtain ⟨M₀, h0, H⟩ := frobeniusData_and2 (base g 1 one_pos) (frobenius_bounded routing_lower_bound base a1 (GaloisActionOnDomainPoints.galois_composition_and_level_four l1 routing_lower_bound) hThetaAux24 c2 g)
  have hM : 0 < 3 * M₀ := by omega
  obtain ⟨⟨-, 𝒯, b⟩, hTriple⟩ := H _ hM (Dvd.intro_left 3 rfl)
  have d3 : 3 ∣ 3 * M₀ := Dvd.intro _ rfl
  generalize 3 * M₀ = M at *
  obtain ⟨C, hCBound⟩ := exists_field_ext_bound_of_finite_orbit routing_lower_bound hThetaAux24 f1 b hM
  have hIntegral : IsIntegral ℚ _ := ((isPrimitiveRoot_level hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional hIntegral
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := hCBound τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := hTriple τ k₁ σ b s
    exact ⟨v, x, congr_iff_reduce_eq.2 ((congr_iff_reduce_eq.1 (x.action_entry_compatible 3 M hM d3)).trans (congr_iff_reduce_eq.1 (matrix_congr_of_dvd d3 y)))⟩

end PureShimura2.HasPermutationExpansion
