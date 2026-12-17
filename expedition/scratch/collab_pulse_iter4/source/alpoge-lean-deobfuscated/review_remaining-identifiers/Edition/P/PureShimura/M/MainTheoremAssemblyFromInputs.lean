/- Reading edition
Combines a long list of analytic, arithmetic, Galois and Lie theoretic input statements to
derive the final conclusion for a given scheme satisfying the pair curve ideal condition.
-/

import P.PureShimura.I.IntertwinerConjugacyOfIntegralData

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix BinaryPolynomial2 Polynomial
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex hcLe2 extendModuli siegelProof)
variable {D : Datum2} {g : ℕ} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : CoordinateFamily g} {i : MatrixFamily g ℚ}
  {c c₁ c₂ c₃ : HasBoundedDuplicationModel y U ρ i}

theorem exists_domain_genus_constant_le_A60 (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (red : Siegel2.AdaptedPolynomialBasis) (s1 : Siegel2.WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (exists_lower_bound_of_four_places : Siegel2.placesFour) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) (base : Siegel2.ThetaBaseExistence)
    (a1 : Siegel2.NormalizedThetaGaloisExistence) (hThetaAux24 : Siegel2.ThetaAndLieBounds.ThetaStandardAndRational) (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (localReg : CongruenceOfGaloisCompatibility) (r1 : uniformImpliesSemisimpleData) (hLeMul3 : centerSpectrumBoundStatement) (shiftedCoordEval : integralModelExistenceStatement) (gp : QuadraticFieldExtensionBound) (is : LinearDescentOfTrivialTorsionFiber)
    (bp : UniformStatement) (S : Scheme2) (powAct : BoundedFieldOfDefinition S) : ModelDescentOverBoundedField S := fun D g => by
  classical
  obtain ⟨m, shiftedCoordEval⟩ := shiftedCoordEval D g
  dsimp only at shiftedCoordEval
  generalize 4 * Fintype.card (SymplecticIndex g) = G at shiftedCoordEval
  obtain ⟨a, gp⟩ := gp D G
  obtain ⟨b, is⟩ := is D G
  obtain ⟨c, bp⟩ := bp D G
  obtain ⟨d, powAct⟩ := powAct D G
  obtain ⟨e, hE⟩ := count2 l1 routing_lower_bound red s1 mulVec_eq_zero_of_det_ne_zero exists_lower_bound_of_four_places hFrame7 G
  obtain ⟨f, fl⟩ := exists_bounded_ext_with_level_three l1 routing_lower_bound base a1 hThetaAux24 c2 f1 G
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), fun y k U N ρ τ i r hk un cr hCr => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := shiftedCoordEval y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) hCr.1
  obtain ⟨ρ, τ, i, h, hConj⟩ := shiftedCoordEval y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, hKBound, hKAddTwo, hLower, powAct⟩ := powAct y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, hQGe, hQPrime⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk hQPrime
  obtain ⟨T, t1, t2⟩ := exists_finset_card_le_mul_of_approximableFamily (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : Siegel2.SubFamily G, Siegel2.act2 γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (hE _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, hFU⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨intertwinerSubmodule c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, hFU, fun T hTMem => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h hCr c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 hQGe) T hTMem
          refine ⟨φ, p.1, isIntegral_of_padic_integral_all fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((hLeMul3 D G).choose_spec y U ρ τ i h.un r (hConj r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) hTMem p) fun v => ?_, fun ψ v => p.2 _ (IsIntertwiner2.degree4 z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h hCr c₁ c₂ l v T hTMem
          have o : IsIntertwiner2 c₁ c₂ (φ - φ') := (intertwinerSubmodule c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (ratVecEmbed_injective ((eq_zero_of_trace_adjoint_zero ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (transpose_mul_hodgeMetric l1 c₁.re.2.1 c₂.re.2.1 (hFU _ o)) (by
              rw [← cast_adjoint, ← map_mul, trace_ratCast2, mul_sub, trace_sub, p.2 _ (o.degree4 z), p'.2 _ (o.degree4 z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), cast_smul5, Rat.cast_natCast]
          exact smul_mem_integral (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', hKPrimeBound, hKPrimeStep, hKPrimeRel, hKPrimeEq⟩ := fl k₁ τ T hKAddTwo fun σ s => by
    obtain ⟨x, v, w⟩ := powAct σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, hKBound.trans hKPrimeBound, hKPrimeStep, hKPrimeRel.trans ?_, fun x p => ?_,
    fun σ u s w => (hKPrimeEq σ s).imp fun v p => ⟨p.1, p.2, localReg S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (isIntegral_of_padic_integral_all fun l _ => ?_).ex
    rw [cast_smul5, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact smul_mem_integral (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [matrixCentralizer, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (linearExtension_ratCast ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' hCr.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))

end PureShimura2.HasPermutationExpansion
