/- Reading edition
Shows that morphisms of coordinate algebras are étale mod p, decomposes elements as p-th
powers plus p-multiples, and derives uniqueness of theta lifts, coordinate derivations and
point reduction properties from the lifting property.
-/

import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
import P.PureShimura.A.AdicCompletenessOfMultivariatePowerSeries
import P.PureShimura.F.FormalEtaleLiftsAndTwistedDerivations
import P.PureShimura.Q.QuotientPrimeLyingOver
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open LatticeModel MvPowerSeries EuclideanPlane
open Ideal (span)

section
variable {p m : ℕ} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
theorem EuclideanPlane.ignoreExtra (el : liftingProperty) (hp : p.Prime) (hS : TorsionApproximation p S) {η : R →+* S} (h : isEtaleModP p η) : HasCompatibleGaloisLift p η := fun B _ => el p R S B η hp hS h

theorem EuclideanPlane.composeLeft {P : Ideal A} (c : IsAdicComplete P A) : IsAdicComplete (P.comap (constantCoeff (σ := Fin m))) (FormalCoordinateData m A) := by
  have : P.comap (constantCoeff (σ := Fin m)) = P.map C ⊔ AuxiliaryHypothesis.varIdeal (Fin m) A := le_antisymm (fun f hf => by
    obtain ⟨g, e, -⟩ := AuxiliaryHypothesis.exists_scaled_trace_projection f
    rw [e]
    exact add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)) (Ideal.mem_sup_right (sum_mem fun i _ =>
      Ideal.mul_mem_right _ _ (AuxiliaryHypothesis.X_mem_augmentationIdeal i)))) (sup_le (Ideal.map_le_iff_le_comap.2 fun a h => by simpa using h)
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp)))
  rw [this]
  exact AuxiliaryHypothesis.isAdicComplete_sup_varIdeal c

theorem EuclideanPlane.etale_of_morphism {U V : degreeFactor2 p A m} {π : U.S →+* V.S} (h : harm U V π) : isEtaleModP p π := by
  obtain ⟨f, f1, f2⟩ := U.intervalProjection2
  obtain ⟨g, g1, g2⟩ := V.intervalProjection2
  refine ⟨Ideal.quotientMap _ π (span_natCast_le_comap3 π), etale_of_comp_etale f1 ?_, rfl⟩
  convert g1
  refine Ideal.Quotient.ringHom_ext ?_
  rw [RingHom.comp_assoc, f2, g2]
  exact MvPolynomial.ringHom_ext (fun w => by simp [show π (U.j w) = V.j w from DFunLike.congr_fun h.1 w]) fun i => by simp [h.2]

theorem IsPadicHenselRing.exists_pth_power_decomp (h : IsPadicHenselRing p A) (w : A) : ∃ a b, w = a ^ p + p * b := by
  have := Ideal.Quotient.nontrivial_iff.2 h.2.2.1.ne_top
  have := (Ideal.Quotient.mk (pIdeal p A)).domain_nontrivial
  obtain ⟨a, b, e⟩ := h.2.2.2 _ (Polynomial.monic_X_pow_sub_C w h.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C h.1.pos]; exact Nat.cast_pos.2 h.1.pos)
  refine ⟨a, -b, ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at e
  linear_combination -e
end

theorem unique_theta_lift (el : liftingProperty) (e1 : ThetaTruncationEstimates) : NormalizedThetaEstimates := fun p W _ m U hW z hz => by
  have L := ignoreExtra el hW.1 U.pad U.intervalProjection2
  refine ⟨?_, fun θ hθ r h hr => ?_⟩
  · have := exists_lift_powerSeries L hW.2.1.2 (Ideal.mem_span_singleton_self _) (EuclideanPlane.composeLeft hW.2.1.2) z
    rwa [show z.comp U.j = RingHom.id W from hz] at this
  have := (e1 p W m U hW).1
  obtain ⟨s, a, b⟩ := exists_mul_mem_of_mem_ideal_map L hz hθ.1 hθ.2.1 hθ.2.2 (fun f => (AuxiliaryHypothesis.exists_scaled_trace_projection f).imp fun _ => And.left) (fun B _ I c => AuxiliaryHypothesis.exists_ringHom_extend_of_adicComplete c)
    (span {(p : U.S), h}) (Ideal.subset_span (.inl rfl)) r (by rwa [Ideal.map_span, Set.image_pair, map_natCast])
  exact ⟨s, a ▸ isUnit_one, b⟩

theorem lifting_implies (el : liftingProperty) : ChartDerivationBasis := fun p W _ m U hW => by
  have L := ignoreExtra el hW.1 U.pad U.intervalProjection2
  obtain ⟨θ, ⟨h1, h2, h3⟩, -⟩ := exists_lift_powerSeries L U.pad.2 (Ideal.mem_span_singleton_self _) (EuclideanPlane.composeLeft U.pad.2) (RingHom.id _)
  obtain ⟨d, hd⟩ := exists_derivations_of_taylor θ h1 h2 h3
  refine ⟨fun V π => etale_of_morphism, d, hd, fun T _ u δ c => chain_of_normal L hd c (D := δ.toLinearMap.toAddMonoidHom.comp u.toAddMonoidHom)
    (fun a b => (congrArg δ (u.map_mul a b)).trans (δ.leibniz _ _)) (exists_pth_power_decomp hW.exists_pth_power_decomp c (u := u.comp U.j) δ), fun τ hτ =>
    ⟨_, quotientMap_etale_of_lifting _ MvPolynomial.C hW.2.2.1 ?_ ?_ fun B _ I => base_scale_input L hd hτ I, rfl⟩⟩
  · exact RingHom.finiteType_algebraMap.2 inferInstance
  obtain ⟨f, f1, f2⟩ := U.intervalProjection2
  have : ((f.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C).FiniteType :=
    ((RingHom.FiniteType.of_finitePresentation f1.2).comp (.of_surjective _ Ideal.Quotient.mk_surjective)).comp
      (RingHom.finiteType_algebraMap.2 inferInstance)
  convert this using 1
  rw [f2]
  ext w
  simp

theorem hPt (el : liftingProperty) (e1 : ThetaTruncationEstimates) : ChartSectionDensityFacts := fun p W _ m U hW => by
  have ms : ∀ {A : Type} [CommRing A] {a : A}, a ∈ pIdeal p A ↔ (p : A) ∣ a := Ideal.mem_span_singleton
  refine ⟨fun 𝒪 h i => ?_, fun V π hπ => ?_⟩
  · induction i with
    | zero => simp
    | succ i ih =>
      intro f hf
      obtain ⟨f, rfl⟩ := h f fun z a b => (dvd_pow_self _ i.succ_ne_zero).trans (hf z a b)
      rw [pow_succ']
      refine mul_dvd_mul_left _ (ih f fun z a b => ?_)
      obtain ⟨c, e⟩ := hf z a b
      rw [map_mul, map_natCast, pow_succ', mul_assoc] at e
      exact ⟨c, hW.2.1.1.1 e⟩
  have L := ignoreExtra el hW.1 V.pad (etale_of_morphism hπ)
  obtain ⟨f, hf, e⟩ := etale_of_morphism hπ
  have sc : ∀ z : V.S →+* W, z.comp π ∈ U.coefficientSpace ↔ z ∈ V.coefficientSpace := fun z => by
    show (z.comp π).comp U.j = _ ↔ z.comp V.j = _
    rw [RingHom.comp_assoc, hπ.1]
  have key : ∀ b, ¬ (p : V.S) ∣ b → ∃ a, ¬ (p : U.S) ∣ a ∧ ∀ z ∈ U.coefficientSpace, ¬ (p : W) ∣ z a →
      ∃ z' : V.S →+* W, z'.comp π = z ∧ ¬ (p : W) ∣ z' b := fun b hb => by
    obtain ⟨a, a1, a2⟩ := exists_avoiding_lift_maximal hf e (b := b) fun h => hb (ms.1 ((e1 p W m V hW).2.1 h))
    refine ⟨a, mt ms.2 a1, fun z hz h => ?_⟩
    have hZLeftInverse : ∀ w, z (U.j w) = w := DFunLike.congr_fun hz
    have := hW.2.2.1
    obtain ⟨Q, hQMaximal4, hNotMem34, hQSpec⟩ := a2 _ (Ideal.comap_isMaximal_of_surjective z (K := pIdeal p W) fun w => ⟨_, hZLeftInverse w⟩) (span_natCast_le_comap3 z) (mt ms.1 h)
    obtain ⟨y, hy, rfl⟩ := (e1 p W m V hW).2.2.1 Q hQMaximal4
    obtain ⟨y', hLiftCondition, y2⟩ := L.exists_lift9 hW.2.1.2 (Ideal.mem_span_singleton_self _) z y fun r => by
      have : y (π (r - U.j (z r))) ∈ pIdeal p W := hQSpec.ge (Ideal.mem_comap.2 (by rw [map_sub, hZLeftInverse, sub_self]; exact zero_mem _))
      rwa [map_sub, map_sub, show y (π (U.j (z r))) = z r from DFunLike.congr_fun ((sc y).2 hy) (z r)] at this
    exact ⟨y', y2, fun h => hNotMem34 (Ideal.mem_comap.2 (by simpa using sub_mem (ms.2 h) (hLiftCondition b)))⟩
  have G : ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ pIdeal p V.S ≤ Q' ∧ Q'.comap π = P := fun P Q hP hQ l h => exists_prime_le_comap_eq hf e hP hQ
    ((Ideal.span_singleton_le_iff_mem _).2 l) ((Ideal.span_singleton_le_iff_mem _).2 (map_natCast π p ▸ Ideal.mem_comap.1 (h l))) h
  refine ⟨fun 𝒪 h b hb => by_contra fun c => ?_, fun 𝒪 hV h b hb => ?_, fun hU hV => ?_, fun P Q hP hQ l h =>
    (G P Q hP hQ l h).imp fun _ k => ⟨k.1, k.2.1, k.2.2.2⟩⟩
  · obtain ⟨a, a1, a2⟩ := key b c
    refine a1 (h a fun z hOneLeZ2 hZMem7 => by_contra fun k => ?_)
    obtain ⟨y, rfl, y2⟩ := a2 z hOneLeZ2 k
    exact y2 (hb y ((sc y).1 hOneLeZ2) hZMem7)
  · refine ms.1 (EuclideanPlane.hermitianDomain2 hf e hV (K := span {(p : V.S), b}) (Ideal.span_mono (Set.singleton_subset_iff.2 (.inl rfl)))
      (fun a ha => ms.2 (h a ?_)) (Ideal.subset_span (.inr rfl)))
    rintro _ hOneLeZ2 ⟨z, hZMem7, rfl⟩
    obtain ⟨u, v, k⟩ := Ideal.mem_span_pair.1 (Ideal.mem_comap.1 ha)
    show _ ∣ z (π a)
    rw [← k, map_add, map_mul, map_mul, map_natCast]
    exact dvd_add (dvd_mul_left _ _) ((hb z ((sc z).1 hOneLeZ2) hZMem7).mul_left _)
  have n1 : ¬ (p : V.S) ∣ 1 := fun h => one_ne_zero (eq_zero_of_dvd_all_pow V.pad.2.toIsHausdorff fun n => one_pow (M := V.S) n ▸ pow_dvd_pow_of_dvd h n)
  obtain ⟨a, a1, a2⟩ := key 1 n1
  refine ⟨fun x hx => ?_, a, a1, fun z hz h => (a2 z hz fun k => hW.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (ms.2 k) h)).imp
    fun _ => And.left⟩
  obtain ⟨M, m1, hIdealLeM⟩ := Ideal.exists_le_maximal (pIdeal p V.S) ((Ideal.ne_top_iff_one _).2 (mt ms.1 n1))
  obtain ⟨Q, -, -, hQMaximal4, hNotMem34⟩ := G _ M hU m1.isPrime (Ideal.mem_span_singleton_self _) ((span_natCast_le_comap3 π).trans (Ideal.comap_mono hIdealLeM))
  exact ms.1 (hNotMem34.le (hQMaximal4 (ms.2 hx)))
end PureShimura2.FrobeniusChartsAndTransfer
