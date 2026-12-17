/- Reading edition
Finds a valuation unit clearing denominators of an algebraic number in a valuation ring
with small p, and uses Galois structure to derive fixing endomorphism properties.
-/

import P.PureShimura.P.PadicLiftRingsAndCongruence
import P.PureShimura.V.ValuationSubringBasics

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe.natSmulCancels
open Matrix PureShimura2.MatrixGroup PureShimura2.Lattice3 PureShimura2.L
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt DiagonalTorsion)

theorem den {V : ValuationSubring ℂ} {p : ℕ} (hp : p.Prime) (l : V.valuation p < 1) {a : ℂ} (m : a ∈ V) (h : IsAlgebraic ℚ a) :
    ∃ s, V.valuation s = 1 ∧ IsIntegral ℤ s ∧ IsIntegral ℤ (s * a) := by
  obtain ⟨f, hPolyNeZero, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  have z' := Polynomial.aeval_primPart_eq_zero hPolyNeZero z
  rw [Polynomial.aeval_eq_sum_range] at z'
  obtain ⟨s, -, u, i, j⟩ := AsympMonotone.T.compare_of_coordinate_dependence V (integralClosure ℤ ℂ).toSubring (fun a h => AsympMonotone.T.mem_valuation_subring_of_integral3 h V (intCast_mem V)) m _
    (fun i => (f.primPart.coeff i : ℂ)) (fun i => intCast_mem _ _) (by simpa using z') (by_contra fun n =>
      (Nat.prime_iff_prime_int.1 hp).not_unit (f.isPrimitive_primPart p ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by_contra fun d =>
        n ⟨i, Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero fun e => d (e ▸ dvd_zero _)), valuation_int_eq_one_of_not_dvd3 (v := ⟨V, l⟩) hp d⟩)))
  exact ⟨s, u, isIntegral_trans (A := integralClosure ℤ ℂ) _ i, isIntegral_trans (A := integralClosure ℤ ℂ) _ j⟩

theorem exists_uniform_period_probe (idealUnit : Siegel2.F.domainAutomorphismProperties) : SquareMatrix3.ExistsComplexFrobLift := fun p V hp l => by
  have := Fact.mk hp
  let G := Gal(AlgNumbers/ℚ)
  let B := (integralClosure ℤ AlgNumbers).toSubring
  have : IsInvariantSubring G B := ⟨fun g a ha => map_isIntegral_int g ha⟩
  letI : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul G B := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := ℚ) x.1 using 1
    exact Set.ext fun g => Subtype.ext_iff
  let A := FixedPoints.subring B G
  have : Algebra.IsInvariant A B G := ⟨fun b h => ⟨⟨b, h⟩, rfl⟩⟩
  have hIntegralMem : ∀ {a : ℂ}, IsIntegral ℤ a → a ∈ V := fun h => AsympMonotone.T.mem_valuation_subring_of_integral3 h V (intCast_mem V)
  obtain ⟨Q, _, hQ⟩ := AsympMonotone.T.exists_prime_of_valuation ((algebraMap AlgNumbers ℂ).comp B.subtype) V fun a => hIntegralMem (map_isIntegral_int (algebraMap AlgNumbers ℂ) a.2)
  have : CharP (B ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (Ideal.Quotient.mk Q) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 ((hQ _).2 (by rwa [map_natCast]))))
  have : IsAlgClosed AlgNumbers := IsAlgClosure.isAlgClosed ℚ
  have h1 : Function.Surjective (frobenius (B ⧸ Q) p) := fun x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b.1 hp.pos
    exact ⟨Ideal.Quotient.mk Q ⟨c, IsIntegral.of_pow hp.pos (hc ▸ b.2)⟩, (map_pow _ _ _).symm.trans (congrArg _ (Subtype.ext hc))⟩
  have h2 : ∀ x, frobenius (B ⧸ Q) p (algebraMap (A ⧸ Q.under A) _ x) = algebraMap (A ⧸ Q.under A) _ x := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) a.1.1).2 fun g => congrArg Subtype.val (a.2 g)
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (B := AlgNumbers) (x := y)).1 (hy ▸ a.1.2))
    show frobenius _ p (Ideal.Quotient.mk Q a.1) = Ideal.Quotient.mk Q a.1
    rw [show a.1 = n from Subtype.ext (hy.symm.trans (by simp)), map_intCast, map_intCast]
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) (Q.under A) Q
    (AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective _ ⟨frobenius_inj _ p, h1⟩) h2)
  obtain ⟨σ, s⟩ := (idealUnit AlgNumbers.toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ a => mem_algebraicClosure_iff.1 a).to_subtype).1
    ((algebraMap AlgNumbers ℂ).comp (g.1 : AlgNumbers →+* AlgNumbers))
  have k : ∀ a, IsIntegral ℤ a → V.valuation (σ a - a ^ p) < 1 := fun a h => by
    let b : B := ⟨⟨a, mem_algebraicClosure_iff'.2 h.tower_top⟩, (isIntegral_algebraMap_iff (B := ℂ)).1 h⟩
    have h3 : Ideal.Quotient.mk Q (g.1 • b) = Ideal.Quotient.mk Q (b ^ p) := by
      rw [map_pow, ← frobenius_def]
      exact DFunLike.congr_fun hg (Ideal.Quotient.mk Q b)
    rw [show σ a = _ from s b.1]
    exact (hQ _).1 (Ideal.Quotient.eq.1 h3)
  refine ⟨σ, fun a m h => ?_⟩
  obtain ⟨t, u, i, j⟩ := den hp l m h
  have w : V.valuation (σ t) = 1 := by
    rw [← sub_add_cancel (σ t) (t ^ p), V.valuation.map_add_eq_of_lt_right (by simpa [u] using k t i), map_pow, u, one_pow]
  have := V.valuation.map_sub_lt (k _ j) (scaleChain (v := ⟨V, l⟩) (pow_mem m p) (k t i))
  rwa [show σ (t * a) - (t * a) ^ p - (σ t - t ^ p) * a ^ p = σ t * (σ a - a ^ p) by rw [map_mul]; ring, map_mul, w, one_mul] at this

end PureShimura2.hwLe.natSmulCancels
