/- Reading edition
P.M71848 · Extending a homomorphism to a valuation ring

Let R be a subring of K and ψ : R → Ω a homomorphism to an algebraically closed field. The
proof assembles the preceding modules. The graph of ψ is single valued (source lines 12–17)
and lies in a maximal graph M (line 18, P.M06401). The domain W of M contains x or x⁻¹ for
every x ≠ 0 (P.M56700), so it is a valuation ring containing R (lines 20–26). The
homomorphism ψ' of M extends ψ (lines 27–33).

The theorem also says that ψ'(a) = 0 exactly when the valuation of a is below 1. If the
valuation is 1, then a is a unit of W, and ψ' sends units to nonzero elements (lines 34–38).
If ψ'(a) ≠ 0, then a⁻¹ ∈ W by the inverse lemma of P.M82452, so a is a unit and its
valuation is 1 (lines 39–43). Thus the kernel of ψ' is the maximal ideal of W.

For R = ℤ in K = ℚ and reduction modulo 5, W consists of the fractions whose denominator is
prime to 5. Their reduction is ψ'.

The second half of ValuationExtensionAndCompactness is the finiteness statement of P.M63420
(line 11). The proof accepts HypFiberCardinality to match the surrounding theorems
in the sequence and never uses that hypothesis.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf
import P.Arithmetic.U.UltralimitValuationSubrings
import P.Arithmetic.V.ValuationRingCriterionByDegree

noncomputable section
namespace ArithmeticCore.Pipeline
open ValuationExtension

theorem valuation_extension_and_compactness (_h : HypFiberCardinality) : ValuationExtensionAndCompactness := by
  intro K _
  refine ⟨fun R Ω _ _ ψ => ?_, exists_finite_valuation_subcover⟩
  let Γ : Subring (K × Ω) := (RingHom.prod R.subtype ψ).range
  have hΓ : IsSingleValued Γ := by
    rintro b ⟨r, hr⟩
    have h1 : (r : K) = 0 := congrArg Prod.fst hr
    have h2 : ψ r = b := congrArg Prod.snd hr
    rw [← h2, show r = 0 from Subtype.ext h1, map_zero]
  obtain ⟨M, hMMem, hM, hmax⟩ := exists_maximal_single_valued_extension Γ hΓ
  have hE := maximal_partial_hom_of_maximal_graph hM hmax
  let W : ValuationSubring K :=
    { graphDomain M with
      mem_or_inv_mem' := fun x => by
        rcases eq_or_ne x 0 with rfl | x0
        · exact .inl (graphDomain M).zero_mem
        · exact val hE x0 }
  have hRLe : R ≤ W.toSubring := fun a ha => fst_mem_graph_domain (hMMem ⟨⟨a, ha⟩, rfl⟩)
  let ψ' : W →+* Ω :=
    { toFun := fun a => graphHom hM ⟨a.1, a.2⟩
      map_one' := (graphHom hM).map_one
      map_mul' := fun a b => (graphHom hM).map_mul ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
      map_zero' := (graphHom hM).map_zero
      map_add' := fun a b => (graphHom hM).map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ }
  refine ⟨W, hRLe, ψ', fun a => graph_hom_apply_fst hM (hMMem ⟨a, rfl⟩), fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra c
    have v1 : W.valuation (a : K) = 1 := le_antisymm (W.valuation_le_one a) (not_lt.1 c)
    have u := ((W.valuation_eq_one_iff a).2 v1).map ψ'
    rw [h, isUnit_zero_iff] at u
    exact zero_ne_one u
  · by_contra c
    have m := ValuationExtension.inv_mem_of_map_ne_zero hE (s := ⟨a.1, a.2⟩) c
    have u : IsUnit a := IsUnit.of_mul_eq_one (b := ⟨_, m⟩) (Subtype.ext (mul_inv_cancel₀ (coe_ne_zero_of_map_ne_zero c)))
    rw [W.valuation_eq_one_iff] at u
    exact (ne_of_lt h) u

end ArithmeticCore.Pipeline
