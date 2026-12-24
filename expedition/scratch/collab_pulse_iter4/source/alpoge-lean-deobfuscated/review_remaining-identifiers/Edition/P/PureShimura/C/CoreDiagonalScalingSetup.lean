/- Reading edition
Records base-change compatibility of scalar multiples and diagonal p-power scaling
matrices, bounds their exponents, and assembles local core statements for sufficiently
large primes under integrality hypotheses.
-/

import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
import P.PureShimura.F.FrobeniusPeelingIntoIntegralAutomorphisms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusLiftNormalForm
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open SecondAuxIndex (AdmissibleRing IsUniformizer2)
open LatticeModel (TorsionApproximation Lift hCofWeight)
open FrobeniusChartsAndTransfer (pIdeal tailComplementSum PeriodData frobeniusFixedGroup diagScale)
variable {n l p N : ℕ} {H : WeightedLieData n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem mapMatrix_smul_eq (f : O →+* R) (a : O) (M : SquareMatrix n O) : f.mapMatrix (a • M) = f a • f.mapMatrix M := by ext; simp
theorem grading_map_eq (f : O →+* R) : f.mapMatrix (hCofWeight p H μ O) = hCofWeight p H μ R := by simp [hCofWeight]
theorem diagScale_map_eq (f : O →+* R) (ν) : f.mapMatrix (diagScale p H μ N ν O) = diagScale p H μ N ν R := by simp [diagScale]
theorem tailComplementSum_iff_exists {k : ℕ} {a b : SquareMatrix n R} : tailComplementSum p k a b ↔ ∃ E, a = b + (p : R) ^ k • E :=
  ⟨fun h => by
    choose E hE using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of E, eq_add_of_sub_eq' (Matrix.ext hE)⟩,
  by rintro ⟨E, rfl⟩ i j; rw [add_sub_cancel_left]; exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩⟩
theorem diagScale_exponent_bounds {ν} (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) (i) :
    0 ≤ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ≤ 4 * N := by
  have := abs_le.1 (hμ i); have := abs_le.1 (hν i)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor <;> nlinarith [Int.natCast_nonneg N]
variable (p H μ σ) in
def Core : Prop := ∀ (O : Type) [CommRing O] (j : W →+* O) (φ : O →+* O) N (Γ w : SquareMatrix n O), TorsionApproximation p O → (pIdeal p O).IsMaximal → Lift p φ →
  LatticeModel.Upper p H (hPrimeCase ⊤ μ) N Γ → tailComplementSum p (2 * N) (Γ.map φ) (w * Γ) → ∃ x ∈ PeriodData p H μ σ N, ∃ g, isAutomorphismMatrix H.L g ∧ Γ * hCofWeight p H μ O ^ N = g * x.map j
variable (H) in
def HasFiniteCosetRepresentatives (c : ℕ) : Prop := ∃ 𝒟 : Finset (SquareMatrix n ℤ), ∀ (R : Type) [CommRing R] [IsLocalRing R], withinBounds c (⊤ : Subring R) → ∀ g : SquareMatrix _ R,
  isAutomorphismMatrix H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k

theorem core_of_finite_coset_representatives {V₀ : ValuationSubring ℚ} {ϖ : ℚˣ} (hϖ : ϖ.1 = p) (U : IsUniformizer2 V₀ ϖ) (ι : V₀.toSubring →+* W) (hι : ∀ a, σ (ι a) = ι a)
    (γ : AdmissibleRing H V₀.toSubring) {c₀ : ℕ} (hc : IsUnit (c₀.factorial : V₀.toSubring)) (hFactorial2 : HasFiniteCosetRepresentatives H c₀) (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hp : p.Prime) : Core p H μ σ := by
  rintro O _ j φ N Γ w P M L ⟨h1, ⟨Γ', h2⟩, h3⟩ e
  obtain ⟨F, _, _, f, ψ, V, hFieldCond, hPullBounds, hψ, hV, hRescaleAux, hFactorialBound, as⟩ := rescaleUnit P M hp L
  let c := Rat.castHom F
  obtain rfl : Units.map c ϖ = hFieldCond := Units.ext (by rw [hRescaleAux, ← map_natCast c, ← hϖ]; rfl)
  have mappedGamma := γ.map (j.comp ι)
  have δ := (mappedGamma.map f).toTaggedIndex
  have γ₀ := (γ.map V₀.toSubring.subtype).toTaggedIndex
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hPowNeZero := pow_ne_zero N p0
  obtain ⟨g, eg⟩ : ∃ g, f.mapMatrix Γ = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ hPowNeZero _).symm⟩
  obtain ⟨g', hMapGammaPrimeEq⟩ : ∃ g, f.mapMatrix Γ' = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ hPowNeZero _).symm⟩
  have cn : ∀ {a b : SquareMatrix n F}, (p : F) ^ N • a = (p : F) ^ N • b → a = b := fun h => smul_right_injective _ hPowNeZero h
  have gg : g * g' = 1 := cn (cn (by
    have := congrArg f.mapMatrix h2
    rwa [map_mul, eg, hMapGammaPrimeEq, mapMatrix_smul_eq, map_one, map_pow, map_natCast, smul_mul_assoc, mul_smul_comm, two_mul, pow_add, mul_smul] at this))
  have hg : isAutomorphismMatrix H.L g := ⟨.of_mul_eq_one g' gg, homogeneous_trans fun i => cn (cn (by
    have := congrArg f.mapMatrix (h1 (Pi.single i 1))
    rwa [mapMatrix_smul_eq, map_mul, map_mul, mapMatrix_ad3, mapMatrix_ad3, show f ∘ (Γ *ᵥ Pi.single i 1) = f.mapMatrix Γ *ᵥ Pi.single i 1 by ext; simp,
      show f ∘ Pi.single i 1 = Pi.single i 1 by ext; simp [Pi.single_apply], eg, map_pow, map_natCast, smul_mul_assoc, smul_mulVec,
      ad_smul, smul_mul_assoc, mul_smul_comm] at this))⟩
  have hs : g ∈ TaggedSlotIndex H F (hPrimeCase ⊤ μ) := by
    rw [← inv_smul_smul₀ hPowNeZero g, ← eg]
    exact Submodule.smul_mem _ _ (mapMatrix_mem2 f fun a b h => not_not.1 (mt (h3 a b) h))
  obtain ⟨E, hE⟩ := tailComplementSum_iff_exists.1 e
  have hPsiMapG : ψ.mapMatrix g = f.mapMatrix (w + E * Γ') * g := cn (by
    have := congrArg f.mapMatrix hE
    rw [show f.mapMatrix (Γ.map φ) = ψ.mapMatrix (f.mapMatrix Γ) from Matrix.ext fun _ _ => (hψ _).symm, map_add, map_mul, eg, mapMatrix_smul_eq,
      mapMatrix_smul_eq, map_pow, map_pow, map_natCast, map_natCast] at this
    rw [this, map_add, map_mul, hMapGammaPrimeEq, add_mul, mul_assoc, smul_mul_assoc, mul_eq_one_comm.1 gg, smul_add, mul_smul_comm, mul_smul_comm,
      mul_one, two_mul, pow_add, mul_smul])
  have hw : f.mapMatrix (w + E * Γ') ∈ integralAutomorphImage H f := mem_image_of_entries_in_range mappedGamma.toTaggedIndex hPullBounds (by
    rw [← mul_one (f.mapMatrix _), ← gg, ← mul_assoc, ← hPsiMapG]
    exact mul_mem17 (map_mapMatrix ψ hg) ⟨.of_mul_eq_one g (mul_eq_one_comm.1 gg), harm.inv2 hg.2 gg⟩) fun _ _ => ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := (hc.map (j.comp ι)).exists_left_inv
  have hr' := congrArg f hr
  rw [map_natCast, map_mul, map_natCast, map_one] at hr'
  obtain ⟨𝒟, hFactorial2⟩ := hFactorial2
  obtain ⟨d, -, k, hk, e1⟩ := ((hFactorial2 F (SecondAuxIndex.withinBounds_top_of_factorial (.of_mul_eq_one_right _ hr')) g).1 hg).exists
  obtain ⟨m, hm, hMCond⟩ := dual_apply_sum_mul_eval (M := smulIntCast r d) (c := c) hψ mappedGamma γ₀ hPullBounds as hV hFactorialBound hg (K_eq_G_top δ.two ▸ hk) (by
    rw [map_scaledIntMatrix, smulIntCast, smul_mul_assoc, ← e1, smul_smul, hr', one_smul]) hs hw hPsiMapG
  obtain ⟨ν, -, k₁, hk₁, k₂, hk₂, e2⟩ := γ.exists_dominant_coset_rep U hm
  obtain ⟨K, hK, rfl⟩ := SecondAuxIndex.group_le_map γ.two hk₁
  obtain ⟨K', hK', rfl⟩ := SecondAuxIndex.group_le_map γ.two hk₂
  have tr : ∀ K : SquareMatrix n V₀.toSubring, c.mapMatrix (V₀.toSubring.subtype.mapMatrix K) = f.mapMatrix ((j.comp ι).mapMatrix K) :=
    fun K => Matrix.ext fun _ _ => (ringHom_apply_rat_subring _ (f.comp (j.comp ι)) _).symm
  have ia : ∀ K ∈ G H (hPrimeCase ⊤ μ) ⊤, f.mapMatrix ((j.comp ι).mapMatrix K) ∈ integralAutomorphImage H f := fun K a => ⟨_, map_mapMatrix _ (γ.toTaggedIndex.mem_lieAut_of_mem_G a), rfl⟩
  obtain ⟨A, hA, eA⟩ := mul_mem hMCond (ia _ hK')
  have hTensorPowAux := SecondAuxIndex.tensorPow_mul_neg (H := H) (R := F) ν (Units.map (c : ℚ →* F) ϖ)
  nth_rw 1 [← mapMatrix_tensorPow] at hTensorPowAux
  rw [e2, map_mul, map_mul, tr, tr, mul_assoc, mul_assoc, mul_eq_one_comm] at hTensorPowAux
  have hGFactorization : g = f.mapMatrix A * (H.scale2 (-ν) (Units.map c ϖ) * f.mapMatrix ((j.comp ι).mapMatrix K)) := by
    rw [eA]; simp only [mul_assoc] at hTensorPowAux ⊢; rw [hTensorPowAux, mul_one]
  have hWeightDotLeN : ∀ i, H.wt i ⬝ᵥ ν ≤ N := fun i => by
    obtain ⟨_, ⟨A', -, rfl⟩, -, a1⟩ := exists_inverse_mem_image (f := f) ⟨A, hA, rfl⟩
    obtain ⟨_, ⟨B, -, rfl⟩, a2, -⟩ := exists_inverse_mem_image (ia _ hK)
    have : f.mapMatrix (A' * Γ * B) = (p : F) ^ N • H.scale2 (-ν) (Units.map c ϖ) := by
      rw [map_mul, map_mul, eg, hGFactorization, mul_smul_comm, ← mul_assoc, a1, one_mul, smul_mul_assoc, mul_assoc, a2, mul_one]
    have := (SecondAuxIndex.zpow_mem_iff_nonneg (A := V.toSubring) (ϖ := Units.map c ϖ) (r := N + H.wt i ⬝ᵥ -ν) (hRescaleAux ▸ natCast_mem _ p) fun h => by
      obtain ⟨b, hb⟩ := (hV _).1 h
      exact nu2 M (.of_mul_eq_one b (hPullBounds (by rw [map_mul, hb, map_natCast, ← hRescaleAux, map_one, Units.mul_inv])))).1
        ((hV _).2 ⟨_, (congrFun (congrFun this i) i).trans (by
          rw [Matrix.smul_apply, WeightedLieData.scale2, diagonal_apply_eq, _root_.zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, hRescaleAux,
            smul_eq_mul])⟩)
    rw [dotProduct_neg] at this; omega
  have hAbsWeightDotLeN : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N := fun i => abs_le.2 ⟨by
    obtain ⟨j, hj⟩ := SecondAuxIndex.of_equiv2 γ.standard_statement i
    have := hWeightDotLeN j
    rw [SecondAuxIndex.dotProduct_neg_of_add_eq_zero hj] at this; omega, hWeightDotLeN i⟩
  refine ⟨_, ⟨ν, ι.mapMatrix K, ⟨map_mem_group ι γ.two hK, Matrix.ext fun _ _ => hι _⟩, hAbsWeightDotLeN, rfl⟩, A, hA, mapMatrix_injective_of_injective hPullBounds ?_⟩
  have hScaledDiagonalEq : (p : F) ^ N • (H.scale2 (-ν) (Units.map c ϖ) * diagonal fun i => ((p : F) ^ (1 - H.wt i ⬝ᵥ μ).toNat) ^ N) = diagScale p H μ N ν F := by
    rw [WeightedLieData.scale2, diagonal_mul_diagonal, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (hμ i)
    rw [Pi.smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val, hRescaleAux, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ p0, ← zpow_add₀ p0, Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (diagScale_exponent_bounds hμ hAbsWeightDotLeN i).1,
      dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul]
    congr 1; ring
  rw [← RingHom.mapMatrix_apply, map_mul, map_mul, map_mul, map_mul, diagScale_map_eq, diagScale_map_eq, map_pow, grading_map_eq, ← hScaledDiagonalEq, eg, hGFactorization, hCofWeight, diagonal_pow,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc, mul_assoc]
  exact congrArg (fun x => _ • (_ * (_ * x))) (commute_weight_diagonal (mapMatrix_mem2 f (mapMatrix_mem2 _ (SecondAuxIndex.mem_weightSpace_of_mem hK))) fun z => ((p : F) ^ (1 - z).toNat) ^ N)

theorem exists_bound_large_primes_good_reduction (fiberWitnesses : LatticeModel.boundedFiberWitnesses) (s : LatticeModel.TaggedSlotIndex) (c₁ : ℕ) : ∃ c, 0 < c ∧ ∀ p (e : LatticeModel.Loc p), e.toTaggedSlotIndex = s → c < p → c₁ < p ∧ p.Prime ∧ TorsionApproximation p e.W ∧
    (pIdeal p e.W).IsMaximal ∧ Lift p e.frobeniusOnValuationRing ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.frobeniusOnValuationRing ∧ ∃ c₀, HasFiniteCosetRepresentatives e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → IsGoodRing e.H R ∧ AdmissibleRing e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.std_properties
  obtain ⟨b, -, hb⟩ := domain_automorphism_properties3 _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := fiberWitnesses.2 p e
  have hFactorial2 : HasFiniteCosetRepresentatives e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → IsGoodRing e.H R ∧ AdmissibleRing e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (isUnit_factorial_of_lt_prime2 hp u (by omega)), isUnit_factorial_of_lt_prime2 hp u (by omega)⟩
  have M : (pIdeal p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [pIdeal, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := SecondAuxIndex.isUniformizer_of_dvr d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have hComapSubring := q (e.W.comap c).toSubring fun u => nu2 M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, core_of_finite_coset_representatives (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) hComapSubring.2.1 hComapSubring.2.2 hFactorial2 hμ hp, b, hFactorial2, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end PureShimura2.FrobeniusLiftNormalForm
