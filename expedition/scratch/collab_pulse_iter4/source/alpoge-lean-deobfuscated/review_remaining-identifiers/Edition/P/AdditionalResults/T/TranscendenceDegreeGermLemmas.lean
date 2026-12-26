/- Reading edition
Collects basic lemmas on transcendence degree of tuples and germ sequences, Galois action
on coordinates and linear combinations of points, and combines conjugation estimates with
a rank bound to exclude local models.
-/

import Mathlib
import P.AdditionalResults.A.AlgebraicMatroidTranscendenceDegree
import P.AdditionalResults.T.TranscendenceDegreeComparisonLemmas
import P.AdditionalResults.E.EllipticRelationRankFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticZilberPink.TranscendenceDegreeAndGerms

open Filter Topology ModularUnlikelyIntersections CyclicIsogenyBounds
open ModularFiniteness.Z (hyp)
open TorusUnlikelyIntersections (rangeTrDeg intStep germTrDeg2 degree4 totalAffineHeight)

noncomputable section

theorem trDeg_toNat_cast {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((rangeTrDeg C x : ℕ) : ℕ∞) = ModularFiniteness.growthRate C (Set.range x) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _))

theorem trDeg_le_of_isAlgebraic_adjoin {C F ι κ : Type} [Field C] [Field F] [Algebra C F] [Finite ι] [Finite κ] (c : κ → F)
    (P : ι → F) (h : ∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range P)) (c l)) : rangeTrDeg C c ≤ rangeTrDeg C P := by
  have h1 := ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_union_algebraic_holds C F (Set.range c) (Set.range P) (by rintro _ ⟨l, rfl⟩; exact h l)
  have h2 : ((rangeTrDeg C c : ℕ) : ℕ∞) ≤ (rangeTrDeg C P : ℕ) := by
    rw [trDeg_toNat_cast, trDeg_toNat_cast, ← h1]
    exact (AlgebraicIndependent.matroid C F).eRk_mono Set.subset_union_left
  exact_mod_cast h2

theorem isAlgebraic_of_mem2 {C F : Type} [Field C] [Field F] [Algebra C F] {K : IntermediateField C F} {u : F}
    (h : u ∈ K) : IsAlgebraic K u := isAlgebraic_algebraMap (⟨u, h⟩ : K)

theorem mem_adjoin_range2 {C F ι : Type} [Field C] [Field F] [Algebra C F] (P : ι → F) (i : ι) :
    P i ∈ IntermediateField.adjoin C (Set.range P) := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

theorem germ_eq_iff2 {F : Type} (f g : ℕ → F) :
    (Germ.ofFun f : ModularFiniteness.Z.Germs F) = Germ.ofFun g ↔ ∀ᶠ m in hyp, f m = g m := Germ.coe_eq

theorem germ_ofFun_eq_zero_iff {F : Type} [Field F] (f : ℕ → F) :
    (Germ.ofFun f : ModularFiniteness.Z.Germs F) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := germ_eq_iff2 f fun _ => 0

theorem aeval_germ_eq_ofFun {R F ι : Type} [CommRing R] [Field F] [Algebra R F] [Algebra R (ModularFiniteness.Z.Germs F)]
    [Subsingleton (R →+* ModularFiniteness.Z.Germs F)] (v : ℕ → ι → F) (G : MvPolynomial ι R) :
    MvPolynomial.aeval (intStep v) G = Germ.ofFun fun m => MvPolynomial.aeval (v m) G :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext' (f := (MvPolynomial.aeval (intStep v)).toRingHom)
    (g := (Germ.coeRingHom hyp).comp (Pi.ringHom fun m => (MvPolynomial.aeval (v m)).toRingHom))
    (Subsingleton.elim _ _) fun i => (MvPolynomial.aeval_X _ _).trans
      (congrArg Germ.ofFun (funext fun m => (MvPolynomial.aeval_X (v m) i).symm))) G

theorem trDeg_germ_le_of_vanishing {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (h : ∀ G : MvPolynomial ι ℚ,
      (∀ᶠ m in hyp, MvPolynomial.aeval (v m) G = 0) → ∀ᶠ m in hyp, MvPolynomial.aeval (w m) G = 0) :
    rangeTrDeg ℚ (intStep w) ≤ rangeTrDeg ℚ (intStep v) :=
  TorusUnlikelyIntersections.TranscendenceDegreeComparison.dyadicDependence_holds.1 ℚ _ _ ι _ _ fun G hG => by
    rw [aeval_germ_eq_ofFun, germ_ofFun_eq_zero_iff] at hG ⊢
    exact h G hG

theorem trDeg_germ_eq_of_ringHom {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (φ : ℕ → F →+* F') (h : ∀ᶠ m in hyp, ∀ i, w m i = φ m (v m i)) :
    rangeTrDeg ℚ (intStep w) = rangeTrDeg ℚ (intStep v) := by
  have h1 : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℚ,
      MvPolynomial.aeval (w m) G = φ m (MvPolynomial.aeval (v m) G) := h.mono fun m hm G => by
    rw [funext hm]; exact (MvPolynomial.comp_aeval_apply (f := v m) (φ m).toRatAlgHom G).symm
  exact le_antisymm (trDeg_germ_le_of_vanishing v w fun G hG => (hG.and h1).mono fun m hm => by rw [hm.2, hm.1, map_zero])
    (trDeg_germ_le_of_vanishing w v fun G hG => (hG.and h1).mono fun m hm => (map_eq_zero (φ m)).mp (hm.2 G ▸ hm.1))

theorem trDeg_empty_eq_zero (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (p : Empty → F) : rangeTrDeg C p = 0 := by
  simp [rangeTrDeg, ModularFiniteness.growthRate, Set.range_eq_empty]

theorem trDeg_add_base_le {C F ι κ : Type} [Field C] [Field F] [CharZero C] [CharZero F] [Algebra C F] [Fintype ι]
    [Fintype κ] (P : ι → F) (c : κ → F) (h1 : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range P)) (c l))
    (h2 : ∀ l, ∃ u : C, algebraMap C F u = c l) : rangeTrDeg C P + rangeTrDeg ℚ c ≤ rangeTrDeg ℚ P := by
  classical
  have h3 : TorusUnlikelyIntersections.scale2 (fun l => Pi.single (Sum.inr l) 1) (Sum.elim P c) = c := funext fun l => by
    unfold TorusUnlikelyIntersections.scale2 TorusUnlikelyIntersections.minorDet3
    rw [Finset.prod_eq_single (Sum.inr l) (fun j _ h => by simp [h]) (by simp)]; simp
  have h4 := TorusUnlikelyIntersections.TranscendenceDegreeComparison.dyadicDependence_holds.2.2.1 C F (ι ⊕ κ) κ Empty Empty.elim (Sum.elim P c)
    (fun l => Pi.single (Sum.inr l) 1) (fun l => by
      obtain ⟨u, hu⟩ := h2 l
      rw [h3, ← hu]; exact IntermediateField.algebraMap_mem _ _)
  have hDegLe37 : rangeTrDeg ℚ (Sum.elim P c) ≤ rangeTrDeg ℚ P := trDeg_le_of_isAlgebraic_adjoin _ _ (Sum.rec (fun i => isAlgebraic_of_mem2 (mem_adjoin_range2 P i)) h1)
  have h7 : rangeTrDeg C P ≤ rangeTrDeg C (Sum.elim Empty.elim (Sum.elim P c)) := trDeg_le_of_isAlgebraic_adjoin _ _
    fun i => isAlgebraic_of_mem2 (mem_adjoin_range2 (Sum.elim Empty.elim (Sum.elim P c)) (Sum.inr (Sum.inl i)))
  rw [h3, trDeg_empty_eq_zero] at h4
  omega

variable {E : LegendreCurve} {s : ℕ} {κ : Fin s → ℂ}

theorem combination_mem_of_coords_mem (ac : GaloisCompatibility2 E κ) (F : Subfield ℂ) (hF : ∀ i, κ i ∈ F) {ι : Type} [Fintype ι] (a : ι → endomorphismRing2 E)
    {P : ι → baseMultiplicity E} (hP : ∀ i, CoordsIn F (P i)) : CoordsIn F (linearCombination7 a P) :=
  Finset.sum_induction _ (CoordsIn F) (fun u v hu hv => ((ac.2.2.1 F hF u v 0).2.1 hu).2 hv)
    (ac.2.2.1 F hF 0 0 0).1 fun i _ => ((ac.2.2.1 F hF (P i) 0 (a i)).2.1 (hP i)).1

theorem galois_fixes_params (σ : hG7 κ) (i : Fin s) : σ.toAlgHom.toRingHom (κ i) = κ i :=
  σ.commutes ⟨κ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem coords_galois_apply (ac : GaloisCompatibility2 E κ) (σ : hG7 κ) {ι : Type} (P : ι → baseMultiplicity E) (i : ι ⊕ ι) :
    co (mapPoints2 σ P) i = σ.toAlgHom.toRingHom (co P i) := by
  rcases i with i | i
  exacts [(ac.1 _ (galois_fixes_params σ) (P i) 0 0).2.1, (ac.1 _ (galois_fixes_params σ) (P i) 0 0).2.2.1]

theorem combination_single {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → baseMultiplicity E) (i : ι) :
    linearCombination7 (Pi.single i 1) P = P i := by
  unfold linearCombination7
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

theorem combination_quotient_mk {ι : Type} [Fintype ι] (a : ι → endomorphismRing2 E) (z : ι → ℂ) :
    linearCombination7 a (fun i => (Submodule.Quotient.mk (z i) : baseMultiplicity E)) = Submodule.Quotient.mk (∑ i, (a i : ℂ) * z i) :=
  (map_sum (latticeSubmodule E).mkQ (fun i => a i • z i) Finset.univ).symm

theorem bound_mono6 {n : ℕ} {A B : Submodule (endomorphismRing2 E) (Fin n → endomorphismRing2 E)} (b2 : hMonoParams E) (h : A ≤ B) : hBoundAux6 A ≤ hBoundAux6 B :=
  (b2.1 (Fin n) B A).2.2.2.2.1 fun a ha => ⟨1, one_ne_zero, by rw [one_smul]; exact h ha⟩

theorem no_local_model_of_base : ∀ E {s} (κ : Fin s → ℂ), Base E κ → ConjugationEstimates E κ → GermRankTrDegBound E → DiagonalAbsoluteValueEstimates E κ := by
  rintro E s κ bs hBsSpec wz n P0 hBaseCoordNeZero ⟨σ, η, hG, hO⟩
  have hb := (hBsSpec.1 n P0 hBaseCoordNeZero).1 σ
  have t1 : germTrDeg η ≤ germTrDeg fun m => mapPoints2 (σ m) (P0 m) := (trDeg_germ_le_of_vanishing _ _ hG).trans (trDeg_germ_eq_of_ringHom (fun m => co (P0 m))
    (fun m => co (mapPoints2 (σ m) (P0 m))) (fun m => (σ m).toAlgHom.toRingHom)
    (.of_forall fun m => coords_galois_apply bs.act (σ m) (P0 m))).ge
  obtain ⟨P, hP⟩ : ∃ P, P = fun m => mapPoints2 (σ m) (P0 m) := ⟨_, rfl⟩
  replace hO : ∀ᶠ m in hyp, IsSpecialApproximant (P m) (η m) := by rw [hP]; exact hO
  rw [← hP] at hb t1
  obtain ⟨b, hi, hs, -⟩ := (bs.b2.1 (Fin n) (eventualConstantRelationLattice η) ⊥).2.1
  obtain ⟨-, h1, -, h2⟩ := (bs.act.2.2.2.1 (Fin n)).2 η
  have t2 : germTrDeg (fun m => combineRows b (η m)) = germTrDeg fun m => combineRows b (P m) :=
    trDeg_germ_eq_of_ringHom _ _ (fun _ => RingHom.id ℂ) ((h2.and hO).mono fun m hm =>
      congrFun (congrArg co (funext fun l => hm.2.2.2 _ (hm.1 (hs l)))))
  have hWeightSumLe : germTrDeg2 AlgNumbers (fun m => co (η m)) + germTrDeg (fun m => combineRows b (η m)) ≤ germTrDeg η := by
    let _ := TorusUnlikelyIntersections.germAlgebra6 AlgNumbers ℂ
    refine trDeg_add_base_le (C := ModularFiniteness.Z.Germs AlgNumbers) _ _ (fun l => ?_) fun l => ?_
    · obtain ⟨θ, hat, h3, h4⟩ := bs.hat
      let F := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (intStep fun m => co (η m))))
        (ModularFiniteness.Z.Germs ℂ)).toSubfield.map θ.toRingHom
      have h5 : ∀ l, CoordsIn F (hat fun m => linearCombination7 (b l) (η m)) := fun l => by
        have hDegLe37 := combination_mem_of_coords_mem bs.act F (fun i => ⟨ModularFiniteness.Z.constGerm (κ i), mem_algebraicClosure_iff.2
          (((bs.ackermannBound2.1 i).algHom ModularFiniteness.Z.constGerm.toRatAlgHom).tower_top _), h3 _ (bs.ackermannBound2.1 i)⟩) (b l)
          (P := fun i => hat fun m => η m i) fun i =>
          ⟨⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_of_mem2 (mem_adjoin_range2 _ (Sum.inl i))), (h4 _).2.1.symm⟩,
            ⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_of_mem2 (mem_adjoin_range2 _ (Sum.inr i))), (h4 _).2.2.symm⟩⟩
        simp only [linearCombination7, ← map_smul, ← map_sum] at hDegLe37
        rwa [show (fun m => linearCombination7 (b l) (η m)) = ∑ i, b l i • fun m => η m i from
          funext fun m => by rw [Finset.sum_apply]; rfl]
      rcases l with l | l
      · obtain ⟨u, hu, e⟩ := (h5 l).1
        obtain rfl := θ.injective (e.trans (h4 _).2.1)
        exact mem_algebraicClosure_iff.1 hu
      · obtain ⟨u, hu, e⟩ := (h5 l).2
        obtain rfl := θ.injective (e.trans (h4 _).2.2)
        exact mem_algebraicClosure_iff.1 hu
    · have h3 : ∀ᶠ m in hyp, ∃ u : AlgNumbers, algebraMap AlgNumbers ℂ u = co (combineRows b (η m)) l := by
        rcases l with l | l
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.1⟩, rfl⟩
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.2⟩, rfl⟩
      obtain ⟨u, hu⟩ := h3.choice
      exact ⟨Germ.ofFun u, (germ_eq_iff2 _ _).mpr hu⟩
  have hDegreeLtN : hBoundAux6 (eventualConstantRelationLattice η) < n := (h2.and hO).exists.elim fun m hm => (bound_mono6 bs.b2 hm.1).trans_lt hm.2.1
  obtain ⟨m, ⟨⟨e2, hDualPairingBound⟩, hZeroWeight⟩, hOrthogonal⟩ := (((h2.and hO).and (wz _ η)).and (hb.2.2.2 _ b hDegreeLtN hi)).exists
  have hCapacityBound := (bound_mono6 bs.b2 (sup_le_sup_right ((Submodule.span_le.mpr
    (Set.range_subset_iff.mpr hs)).trans e2) (pointRelationSpan (P m)))).trans hDualPairingBound.2.1
  omega

end

end EllipticZilberPink.TranscendenceDegreeAndGerms
