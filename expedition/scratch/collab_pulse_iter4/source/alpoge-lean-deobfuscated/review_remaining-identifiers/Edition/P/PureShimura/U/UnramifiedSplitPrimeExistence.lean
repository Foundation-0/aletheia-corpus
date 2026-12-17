/- Reading edition
Shows N has unit valuation at places above primes not dividing N, deduces membership from
integrality of N·x, and combines Frobenius rigidity with prime existence to prove the
unramified split-prime bound.
-/

import P.PureShimura.S.SymmetricSquareCentralizerLifting
import P.PureShimura.D.DworkStyleFrobeniusLiftConstruction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.X
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.AsympMonotone.T NumberField Polynomial
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted queryKey ratMatrixToComplex)
open PairingBoxLowerBound (mem_of_isIntegral6)
variable {V : ValuationSubring ℂ} {p N : ℕ}

theorem nu2 (hp : p.Prime) (lt : V.valuation p < 1) (h : ¬ p ∣ N) : V.valuation N = 1 := by
  simpa using Lattice3.N.hLinearIndep hp lt (mt Int.natCast_dvd_natCast.1 h)
theorem mem_of_isIntegral_mul_of_unit (u : V.valuation N = 1) {x : ℂ} (h : IsIntegral ℤ (N * x)) : x ∈ V := by
  simpa [u] using (map_mul V.valuation _ _).ge.trans ((V.valuation_le_one_iff _).2 (mem_of_isIntegral6 V h))
theorem galois_fixes_of_valuation_close (K : TriBits) [FiniteDimensional ℚ K] : AuxiliaryBounds.ForAlmostAllPrimes fun _ V => ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, a ∈ V → V.valuation (σ a - a) < 1) → ∀ a ∈ K, σ a = a := by
  let b := Module.finBasis ℚ K
  have q : ∀ (ι : K →ₐ[ℚ] ℂ) a, ι a ∈ AlgNumbers := fun ι a => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic a).algHom ι)
  obtain ⟨_, N, -, z, h⟩ := den (x := fun i : _ × Option (K →ₐ[ℚ] ℂ) => i.2.elim (b i.1).1 fun ι => (ι (b i.1) - b i.1)⁻¹) (by
    rintro ⟨i, _ | ι⟩; exacts [q K.val _, inv_mem (sub_mem (q ι _) (q K.val _))])
  refine ⟨N, z, fun p hp d V lt σ s a m => DFunLike.congr_fun (b.ext (f₁ := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap)
    (f₂ := K.val.toLinearMap) fun i => ?_) ⟨a, m⟩⟩
  exact sub_eq_zero.1 (((valuation_lt_one_iff5 V).1 (s _ (b i).2 (mem_of_isIntegral_mul_of_unit (nu2 hp lt d) (h (i, none)).2))).resolve_right
    (not_not.2 (mem_of_isIntegral_mul_of_unit (nu2 hp lt d) (h (i, some (σ.toRingHom.toRatAlgHom.comp K.val))).2)))
theorem exists_iterated_contraction (K : TriBits) [FiniteDimensional ℚ K] (z : 0 < N) : ∃ (p : ℕ) (v : Place2 p), p.Prime ∧ ¬ p ∣ N ∧ IteratedContraction K v.V p := by
  haveI : NumberField K := {}
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨y, hyNeZero, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic t)).exists_integral_multiple
  have g : ∀ a, a ∈ Algebra.adjoin ℚ {y • t} := fun a => Algebra.adjoin_le (S := Algebra.adjoin ℚ {y • t}) (s := {t}) (Set.singleton_subset_iff.2 (by
    simpa [← Int.cast_smul_eq_zsmul ℚ, hyNeZero, -zsmul_eq_mul] using Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ (y • t)) (y : ℚ)⁻¹)) (by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic t), ht]; trivial)
  generalize y • t = θ at i g
  choose d hd using fun k => multiple_mem_adjoin_of_mem_localization_adjoin (nonZeroDivisors ℤ) ℚ _ _ (g (RingOfIntegers.basis K k))
  have m := minpoly.monic i
  have m0 := minpoly.natDegree_pos i
  obtain ⟨a, a0⟩ : ∃ a, (minpoly ℤ θ).eval a ≠ 0 := not_forall.1 fun z => m.ne_zero (Polynomial.funext (by simpa using z))
  obtain ⟨s, s0⟩ : ∃ s, ¬ (minpoly ℤ θ ^ 2 - C ((minpoly ℤ θ).eval a ^ 2)).IsRoot ((minpoly ℤ θ).eval a * (N * (∏ k, d k).1) * s + a) :=
    not_forall.1 fun q => m0.ne' (by simpa [m.natDegree_pow, -map_pow, -eq_intCast] using congrArg natDegree (eq_zero_of_infinite_isRoot _
      (Set.infinite_of_injective_forall_mem ((add_left_injective a).comp (mul_right_injective₀ (mul_ne_zero a0 (mul_ne_zero
        (Nat.cast_ne_zero.2 z.ne') (nonZeroDivisors.coe_ne_zero _))))) q)))
  obtain ⟨w, e⟩ := sub_dvd_eval_sub ((minpoly ℤ θ).eval a * (N * (∏ k, d k).1) * s + a) a (minpoly ℤ θ)
  rw [add_sub_cancel_right] at e
  generalize _ * s + a = c at s0 e
  obtain ⟨p, hp, q⟩ := Nat.exists_prime_and_dvd (n := (1 + N * (∏ k, d k).1 * (s * w)).natAbs) fun q => s0 (by
    have := Int.natAbs_sq (1 + N * (∏ k, d k).1 * (s * w))
    rw [q] at this
    simp only [IsRoot, eval_sub, eval_pow, eval_C]
    rw [sub_eq_iff_eq_add.1 e]; push_cast at this ⊢; linear_combination -(minpoly ℤ θ).eval a ^ 2 * this)
  rw [← Int.natCast_dvd] at q
  have pp := Nat.prime_iff_prime_int.1 hp
  have u : ¬ (p : ℤ) ∣ N * (∏ k, d k).1 := fun r => pp.not_dvd_one ((dvd_add_left (r.mul_right _)).1 q)
  let f := (K.val.toRingHom.comp (aeval θ : ℤ[X] →ₐ[ℤ] K).toRingHom)
  obtain ⟨V, l, v⟩ := Ideal.image_subset_nonunits_valuationSubring (A := f.range) (.span {f.rangeRestrict p, f.rangeRestrict (X - C c)}) fun r => by
    obtain ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩, r⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 r)
    have := eval_dvd (x := c) (minpoly.isIntegrallyClosed_dvd i (p := x * (p : ℤ[X]) + y * (X - C c) - 1) (Subtype.ext (show f _ = 0 by
      rw [map_sub, map_add, map_mul, map_mul, map_one]; exact sub_eq_zero.2 (congrArg Subtype.val r))))
    have := q.trans ((Dvd.intro_left ((minpoly ℤ θ).eval a) (by linear_combination -e)).trans this)
    exact pp.not_dvd_one ((dvd_sub_right (Dvd.intro_left (x.eval c) rfl)).1 (by simpa using this))
  replace v := fun x h => V.mem_nonunits_iff.1 (v ⟨x, Ideal.subset_span h, rfl⟩)
  have lt : V.valuation p < 1 := by simpa using v _ (.inl rfl)
  have hValuationImp : ∀ a d : ℂ, a ∈ V → V.valuation d = 1 → V.valuation (d ^ p - d) < 1 → V.valuation ((a * d) ^ p - a * d) < 1 →
      V.valuation (a ^ p - a) < 1 := fun a d m u x y => by
    have := Valuation.map_sub_lt _ y (Lattice3.N.zero_add_shift_eq_mixed_add_zero m x)
    rwa [show _ - _ = d ^ p * (a ^ p - a) by ring, map_mul, map_pow, u, one_pow, one_mul] at this
  haveI := Fact.mk hp
  have hResidueZeroIff : ∀ a : V, IsLocalRing.residue V a = 0 ↔ V.valuation a < 1 := fun a => (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
  haveI := (CharP.charP_iff_prime_eq_zero hp).2 (show (p : IsLocalRing.ResidueField V) = 0 by
    rw [← map_natCast (IsLocalRing.residue V), hResidueZeroIff]; simpa using lt)
  obtain ⟨S, hS⟩ : ∃ S : Subring ℂ, ∀ x, x ∈ S ↔ x ∈ V ∧ V.valuation (x ^ p - x) < 1 := ⟨(((frobenius _ p).eqLocus (.id _)).comap
    (IsLocalRing.residue V)).map V.subtype, fun x => ⟨by
      rintro ⟨a, h, rfl⟩; exact ⟨a.2, (hResidueZeroIff (a ^ p - a)).1 (by rw [map_sub, map_pow]; exact sub_eq_zero.2 h)⟩,
      fun h => ⟨⟨x, h.1⟩, by have := (hResidueZeroIff (⟨x, h.1⟩ ^ p - ⟨x, h.1⟩)).2 h.2; rwa [map_sub, map_pow, sub_eq_zero] at this, rfl⟩⟩⟩
  have s1 : (θ : ℂ) ∈ S := by
    have v : V.valuation (θ - c) < 1 := by simpa [f] using show V.valuation (f (X - C c)) < 1 from v _ (.inr rfl)
    simpa using add_mem ((hS _).2 ⟨(V.valuation_le_one_iff _).1 v.le, Valuation.map_sub_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le' v hp.ne_zero) v⟩) (intCast_mem S c)
  have s2 : ∀ x : 𝓞 K, ((x : K) : ℂ) ∈ S := fun x => (Submodule.span_le (p := (S.comap (K.val.toRingHom.comp
      (algebraMap (𝓞 K) K))).toAddSubgroup.toIntSubmodule)).2 (by
    rintro _ ⟨k, rfl⟩
    have m := mem_of_isIntegral6 V (map_isIntegral_int K.val (RingOfIntegers.basis K k).isIntegral_coe)
    have := Algebra.adjoin_le (S := subalgebraOfSubring (S.comap K.val.toRingHom)) (Set.singleton_subset_iff.2 s1) (hd k)
    refine (hS _).2 ⟨m, hValuationImp _ (d k).1 m (Lattice3.N.hLinearIndep hp lt fun r => u ((r.trans ?_).mul_left _)) ((hS _).1 (intCast_mem S _)).2 ((hS _).1 ?_).2⟩
    · exact map_dvd (nonZeroDivisors ℤ).subtype (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
    · simpa [Submonoid.smul_def, mul_comm] using this) ((RingOfIntegers.basis K).mem_span x)
  refine ⟨p, ⟨V, lt⟩, hp, fun r => u ((Int.natCast_dvd_natCast.2 r).mul_right _), fun a m k => ?_⟩
  obtain ⟨x, y, e, o⟩ := exists_integral_fraction_unit_denom2 hp (V.comap (algebraMap K ℂ)) ((valuation_comap_lt_one_iff2 V _ _).2 (by simpa using lt)) (a := ⟨a, m⟩) k
  exact hValuationImp a (y : K) k (by simpa using (Siegel2.ValuationGaloisDescent.comap_valuation_eq_iff2 V _ _ 1).1 (o.trans (map_one _).symm)) ((hS _).1 (s2 y)).2
    ((hS _).1 ((congrArg Subtype.val e).symm ▸ s2 x :)).2
theorem unramified_split_prime_bound_holds : UnramifiedAndSplitPrimeBound := by
  constructor
  · refine fun K _ => (galois_fixes_of_valuation_close K).imp fun N h => ⟨h.1, fun p hp d V lt _ σ s => h.2 p hp d V lt σ fun a m k => ?_⟩
    haveI : NumberField K := {}
    obtain s | s := s
    · simpa using s a k (Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base K m)
    · simpa using Valuation.map_add_lt _ (s.2 a k (Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base K m)) (s.1 a m k)
  rintro P ⟨K, _, M, z, h⟩ N z'
  obtain ⟨p, v, hp, d, s⟩ := exists_iterated_contraction K (mul_pos z z')
  exact ⟨p, v, hp, fun r => d (r.mul_left _), h p hp (fun r => d (r.mul_right _)) v.V v.lt v.lt s⟩

end PureShimura2.Lattice3.X
