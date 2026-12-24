/- Reading edition
Pulls approximable families and filtrations back along the rational map defined by a
coprime polynomial pair over ℤ/p. It proves the pullback commutes with Frobenius,
preserves value and top, and scales degree by the pair degree.
-/

module
public import P.Zeta.P.PullbackSaturatedFamilyProperties
public import P.Zeta.P.PullbackLocalPairingInequality
import P.Auxiliary.F.FrobeniusTwistApproximation
import P.PrimeCoordinates.P.ProjectivePolynomialFieldMaps

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedSupport2
open AuxiliaryTheory AuxiliaryTheory.LocalModels AuxiliaryTheory.PrimeCoordinates MetricCone

section AuxiliaryLemmas10

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)}

abbrev liftPoly12 (f : (ZMod p)[X]) : (PrimeFieldClosure p)[X] := f.map (algebraMap (ZMod p) (PrimeFieldClosure p))

def projectiveMapOverClosure (f g : (ZMod p)[X]) (s : OnePoint (PrimeFieldClosure p)) : OnePoint (PrimeFieldClosure p) := projectivePairEval (liftPoly12 f) (liftPoly12 g) s

def ramificationOrder (f g : (ZMod p)[X]) (s : OnePoint (PrimeFieldClosure p)) : ℕ :=
  projectiveVanishingOrder s (pairDegree f g) (targetPolynomial (projectiveMapOverClosure f g s) (liftPoly12 f) (liftPoly12 g))

namespace RationalPullback

theorem exists_ringHom_eq_iterate {K : Type} [Field K] (σ : K ≃+* K) (n : ℕ) :
    ∃ τ : K →+* K, ⇑τ = (⇑σ)^[n] := by
  induction n with
  | zero => exact ⟨RingHom.id K, rfl⟩
  | succ n ih =>
    obtain ⟨τ, hτ⟩ := ih
    exact ⟨σ.toRingHom.comp τ, by rw [Function.iterate_succ', ← hτ]; rfl⟩

theorem liftPoly_map_eq (τ : PrimeFieldClosure p →+* PrimeFieldClosure p) (f : (ZMod p)[X]) : (liftPoly12 f).map τ = liftPoly12 f := by
  simp only [liftPoly12, Polynomial.map_map]
  congr 1
  exact RingHom.ext_zmod _ _

theorem isCoprime_liftPoly {f g : (ZMod p)[X]} (hfg : IsCoprime f g) : IsCoprime (liftPoly12 f) (liftPoly12 g) :=
  hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (PrimeFieldClosure p)))

theorem pairDegree_liftPoly (f g : (ZMod p)[X]) : pairDegree (liftPoly12 f) (liftPoly12 g) = pairDegree f g :=
  FunctionEstimates.pair_degree_map _ f g

variable (Λ : FrobeniusData (PrimeFieldClosure p)) (f g : (ZMod p)[X])

theorem iterate_rationalMap_comm (n : ℕ) (s : OnePoint (PrimeFieldClosure p)) :
    Λ.onePointInverseIterate n (projectiveMapOverClosure f g s) = projectivePairEval (liftPoly12 f) (liftPoly12 g) (Λ.onePointInverseIterate n s) := by
  obtain ⟨τ, hτ⟩ := exists_ringHom_eq_iterate Λ.φ.symm n
  have h := FunctionEstimates.projective_pair_eval_map τ (liftPoly12 f) (liftPoly12 g) s
  rw [liftPoly_map_eq, liftPoly_map_eq] at h
  show OnePoint.map _ (projectivePairEval (liftPoly12 f) (liftPoly12 g) s) = _
  rw [FrobeniusData.onePointInverseIterate, ← hτ, h]

theorem ramificationOrder_iterate (n : ℕ) (s : OnePoint (PrimeFieldClosure p)) : ramificationOrder f g (Λ.onePointInverseIterate n s) = ramificationOrder f g s := by
  obtain ⟨τ, hτ⟩ := exists_ringHom_eq_iterate Λ.φ.symm n
  have h := FunctionEstimates.targetPolynomial_map τ (projectiveMapOverClosure f g s) (liftPoly12 f) (liftPoly12 g)
  rw [liftPoly_map_eq, liftPoly_map_eq] at h
  have hr := iterate_rationalMap_comm Λ f g n s
  unfold ramificationOrder
  change projectiveVanishingOrder (Λ.onePointInverseIterate n s) (pairDegree f g) (targetPolynomial (projectivePairEval (liftPoly12 f) (liftPoly12 g) (Λ.onePointInverseIterate n s)) (liftPoly12 f) (liftPoly12 g)) = _
  rw [← hr]
  rw [FrobeniusData.onePointInverseIterate, ← hτ, h, FunctionEstimates.projectiveVanishingOrder_map]

theorem projectiveVanishingOrder_eq_ramificationOrder (t : OnePoint (PrimeFieldClosure p)) :
    projectiveVanishingOrder t (pairDegree (liftPoly12 f) (liftPoly12 g)) (targetPolynomial (projectivePairEval (liftPoly12 f) (liftPoly12 g) t) (liftPoly12 f) (liftPoly12 g)) =
      ramificationOrder f g t := by
  rw [pairDegree_liftPoly]
  rfl

theorem pullbackFamily_at_eq (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) {𝔟 : SaturatedFamily M} (hFamily14 : 𝔟.HasFiniteDegree) (n : ℕ)
    (s : OnePoint (PrimeFieldClosure p)) :
    (pullbackSaturated (liftPoly12 f) (liftPoly12 g) (pairDegree (liftPoly12 f) (liftPoly12 g)) 𝔟).at Λ n s = 𝔟.at Λ n (projectiveMapOverClosure f g s) := by
  have hOneLePairDegree : 1 ≤ pairDegree (liftPoly12 f) (liftPoly12 g) := by rw [pairDegree_liftPoly]; exact hδ
  unfold SaturatedFamily.at
  rw [genericFiber_pullbackSaturated (isCoprime_liftPoly hfg) hOneLePairDegree hFamily14, iterate_rationalMap_comm]

theorem controlledApprox_pullback (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) {x : OnePoint (PrimeFieldClosure p) → M.Sub Unit} {n : ℕ}
    {𝔟 : SaturatedFamily M} {ε : ℝ} (h : LocalModels.ControlledApprox Λ x n 𝔟 ε) :
    LocalModels.ControlledApprox Λ (fun s => x (projectiveMapOverClosure f g s)) n (pullbackSaturated (liftPoly12 f) (liftPoly12 g) (pairDegree (liftPoly12 f) (liftPoly12 g)) 𝔟) ε := by
  have hOneLePairDegree : 1 ≤ pairDegree (liftPoly12 f) (liftPoly12 g) := by rw [pairDegree_liftPoly]; exact hδ
  refine ⟨pullbackSaturated_hasFiniteDegree (isCoprime_liftPoly hfg) hOneLePairDegree h.1, fun s => ?_⟩
  rw [pullbackFamily_at_eq Λ f g hfg hδ h.1]
  exact h.2 (projectiveMapOverClosure f g s)

end RationalPullback

variable (f g : (ZMod p)[X])

theorem uniformlyApproximable_comp (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) (x : ApproximableFamily (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) M) :
    UniformlyApproximable (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) fun s => x.1 (projectiveMapOverClosure f g s) := by
  intro ε hε
  obtain ⟨n, 𝔟, h⟩ := x.2 ε hε
  exact ⟨n, _, RationalPullback.controlledApprox_pullback _ f g hfg hδ h⟩

def pullbackApprox (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) (x : ApproximableFamily (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) M) :
    ApproximableFamily (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) M :=
  ⟨_, uniformlyApproximable_comp f g hfg hδ x⟩

theorem pullbackApprox_monotone (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) :
    Monotone (pullbackApprox (M := M) f g hfg hδ) :=
  fun _ _ h s => h (projectiveMapOverClosure f g s)

theorem val_pullbackApprox (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) (x : ApproximableFamily (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) M) :
    val (pullbackApprox f g hfg hδ x) = val x := by
  rw [← ApproximableFamily.val_apply2 OnePoint.infty (pullbackApprox f g hfg hδ x), ← ApproximableFamily.val_apply2 (projectiveMapOverClosure f g OnePoint.infty) x]
  rfl

theorem pullbackApprox_top (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) :
    pullbackApprox (M := M) f g hfg hδ ⊤ = ⊤ :=
  ApproximableFamily.ext fun s => (ApproximableFamily.top_apply2 (projectiveMapOverClosure f g s)).trans (ApproximableFamily.top_apply2 s).symm

theorem degree_pullbackApprox_le (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) (x : ApproximableFamily (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) M) :
    (pullbackApprox f g hfg hδ x).degree4 ≤ (pairDegree f g : ℝ≥0∞) * x.degree4 := by
  have hOneLePairDegree : 1 ≤ pairDegree (liftPoly12 f) (liftPoly12 g) := by rw [RationalPullback.pairDegree_liftPoly]; exact hδ
  have h := Averaging.mul_degree_le_of_approx (x := x) (y := pullbackApprox f g hfg hδ x) (a := 1) (b := pairDegree f g) one_ne_zero
    (by omega) (fun ε n 𝔟 hn => ⟨n, _, RationalPullback.controlledApprox_pullback _ f g hfg hδ hn, by
      have hd := degree_pullbackSaturated_le (RationalPullback.isCoprime_liftPoly hfg) hOneLePairDegree hn.1
      rw [show ((pairDegree (liftPoly12 f) (liftPoly12 g) : ℕ) : ℝ) = (pairDegree f g : ℝ) by rw [RationalPullback.pairDegree_liftPoly]] at hd
      rw [Nat.cast_one, one_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hd (NNReal.coe_nonneg _)⟩)
  simpa using h

theorem pullbackApprox_gen (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) (n : ℕ) {𝔟 : SaturatedFamily M} (hFamily14 : 𝔟.HasFiniteDegree) :
    pullbackApprox f g hfg hδ (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) n 𝔟 hFamily14) =
      ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) n (pullbackSaturated (liftPoly12 f) (liftPoly12 g) (pairDegree (liftPoly12 f) (liftPoly12 g)) 𝔟)
        (pullbackSaturated_hasFiniteDegree (RationalPullback.isCoprime_liftPoly hfg) (by rw [RationalPullback.pairDegree_liftPoly]; exact hδ) hFamily14) :=
  ApproximableFamily.ext fun s => (RationalPullback.pullbackFamily_at_eq _ f g hfg hδ hFamily14 n s).symm

theorem dist_pullbackApprox_le (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) (x y : ApproximableFamily (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) M) :
    ValuedLattice.dist2 (pullbackApprox f g hfg hδ x) (pullbackApprox f g hfg hδ y) ≤ ValuedLattice.dist2 x y :=
  (ApproximableFamily.dist_le_iff_forall _ _ _).2 fun s => (ApproximableFamily.dist_le_iff_forall x y _).1 le_rfl (projectiveMapOverClosure f g s)

theorem localPairing_pullbackApprox (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) (x : ApproximableFamily (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) M)
    (s : OnePoint (PrimeFieldClosure p)) (z : M.F) :
    (ramificationOrder f g s : ℝ) * ApproximableFamily.localPairing (projectiveMapOverClosure f g s) z x ≤ ApproximableFamily.localPairing s ((ramificationOrder f g s : ℝ≥0) • z) (pullbackApprox f g hfg hδ x) := by
  have hOneLePairDegree : 1 ≤ pairDegree (liftPoly12 f) (liftPoly12 g) := by rw [RationalPullback.pairDegree_liftPoly]; exact hδ
  refine Averaging.le_of_le_on_generators (c := fun x => (ramificationOrder f g s : ℝ) * ApproximableFamily.localPairing (projectiveMapOverClosure f g s) z x)
    (c' := fun x => ApproximableFamily.localPairing s ((ramificationOrder f g s : ℝ≥0) • z) (pullbackApprox f g hfg hδ x))
    (A := ramificationOrder f g s * norm2 z) (A' := norm2 ((ramificationOrder f g s : ℝ≥0) • z))
    (mul_nonneg (Nat.cast_nonneg _) dist_nonneg) dist_nonneg ?_ ?_ ?_ x
  · intro x y
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ApproximableFamily.extension_sub_le _ _ _ _) (Nat.cast_nonneg _)
  · intro x y
    exact (ApproximableFamily.extension_sub_le _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (dist_pullbackApprox_le f g hfg hδ x y)) dist_nonneg)
  · intro n 𝔟 h
    rw [pullbackApprox_gen f g hfg hδ n h, ApproximableFamily.extension_gen, ApproximableFamily.extension_gen]
    simp only [SaturatedFamily.normalizedEvalAt]
    have hc := localPairing_pullbackSaturated_ge (RationalPullback.isCoprime_liftPoly hfg) hOneLePairDegree h ((FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p).onePointInverseIterate n s)
      ((FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p).Q n • z)
    rw [RationalPullback.projectiveVanishingOrder_eq_ramificationOrder, RationalPullback.ramificationOrder_iterate] at hc
    have hs : (ramificationOrder f g s : ℝ≥0) • ((FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p).Q n • z) =
        (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p).Q n • ((ramificationOrder f g s : ℝ≥0) • z) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hs] at hc
    rw [RationalPullback.iterate_rationalMap_comm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (NNReal.coe_nonneg _)

def pullbackFiltration (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) (ξ : FrobeniusProjectiveFiltration p M) : FrobeniusProjectiveFiltration p M :=
  Filtration2.map2 ⟨pullbackApprox f g hfg hδ, pullbackApprox_monotone f g hfg hδ⟩ (val_pullbackApprox f g hfg hδ) (pullbackApprox_top f g hfg hδ) ξ

end AuxiliaryLemmas10

end ZetaTheory.WeightedSupport2
