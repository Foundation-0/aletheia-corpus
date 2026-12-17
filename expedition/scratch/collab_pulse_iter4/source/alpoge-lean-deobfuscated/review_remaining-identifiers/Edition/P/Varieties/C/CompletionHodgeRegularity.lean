/- Reading edition
Packages bounded operators as an algebra map into endomorphisms and proves a regularity
statement producing smooth preimages in the harmonic orthogonal complement under weight
constraints.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
noncomputable section
open Filter Topology UniformSpace
open scoped InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
namespace CompletionHodgeRegularity
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
def continuousToEndAlgHom : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S where
  toFun := toEnd3
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
theorem completion_apply_coe3 (x : S →L[ℂ] S) (s : S) : x.completion (s : Completion S) = (x s : S) := by simp
theorem completion_mul_apply2 (x y : S →L[ℂ] S) (u : Completion S) : (x * y).completion u = x.completion (y.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (x * y).completion.continuous (x.completion.continuous.comp y.completion.continuous)
  | ih a => rw [completion_apply_coe3, completion_apply_coe3, completion_apply_coe3]; rfl
theorem exists_preimage_fixed_projectors (pl : SpectralProjectorFacts) (hKaehler4 : KaehlerIdentities) (hOrthSolv : OrthogonalSolvability) (hHarmonicRep3 : HarmonicMatrixRep) (P : HodgePackage S) (hAdmissible64 : P.IsAdmissible11) {r : ℕ} {b : Fin r → Completion S}
    (fb : P.IsAdaptedBasis2 b) {n k : ℕ} (hWeightsMinus : HasSl2Weights n (P.N - P.h)) (hWeightsPlus : HasSl2Weights n (P.N + P.h)) {a : S} (ha : (a : Completion S) ∈ P.harmonicSubspaceᗮ)
    (h0 : P.halfDifferentialMinusCommutator a = 0) (h1 : prob n 1 (P.N - P.h) a = a) (h2 : prob n k (P.N + P.h) a = a)
    (reg : ∀ u, HodgePackage.InClosedGraph P.halfDifferentialMinusCommutator u a → (prob n 0 (P.N - P.h)).completion u = u → ∃ s : S, (s : Completion S) = u ∧ P.halfDifferentialMinusCommutator s = a) :
    ∃ s : S, (s : Completion S) ∈ P.harmonicSubspaceᗮ ∧ P.halfDifferentialMinusCommutator s = a ∧ prob n 0 (P.N - P.h) s = s ∧ prob n k (P.N + P.h) s = s := by
  obtain ⟨hKillDet, -, -, -, -, -, hm, -, hKillInv, -, hKillMul, -⟩ := hKaehler4 S P hAdmissible64.1
  obtain ⟨-, -, m1, -, -, -, -, hm1Spec, -⟩ := hHarmonicRep3 S P hAdmissible64 r b fb
  unfold IsAdEigenvector at hKillInv hKillMul
  have nm : P.N ∈ P.lefschetzSubalgebra := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hPerpStable : ∀ j, ∀ y ∈ P.lefschetzSubalgebra, ∀ u ∈ P.harmonicSubspaceᗮ, (prob n j y).completion u ∈ P.harmonicSubspaceᗮ := fun j y hy u hu => (hm1Spec _).2.2.1 (by
    rw [(m1 (prob n j y) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hy) (Polynomial.aeval_mem_adjoin_singleton ℂ y))).2 u, (hm1Spec u).2.2.2 hu,
      Matrix.mulVec_zero])
  have hProbToEnd : ∀ j (y : S →L[ℂ] S), prob n j (toEnd3 y) = toEnd3 (prob n j y) := fun j y => Polynomial.aeval_algHom_apply continuousToEndAlgHom y _
  have hWeightNeg : IsAdEigenvector (toEnd3 (P.N - P.h)) P.halfDifferentialMinusCommutator (-2) := by
    show (toEnd3 P.N - toEnd3 P.h) * P.halfDifferentialMinusCommutator - P.halfDifferentialMinusCommutator * (toEnd3 P.N - toEnd3 P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, hKillInv, hKillMul, ← sub_smul]
    norm_num
  have hCommFrob : toEnd3 (P.N + P.h) * P.halfDifferentialMinusCommutator = P.halfDifferentialMinusCommutator * toEnd3 (P.N + P.h) := sub_eq_zero.1 (by
    show (toEnd3 P.N + toEnd3 P.h) * P.halfDifferentialMinusCommutator - P.halfDifferentialMinusCommutator * (toEnd3 P.N + toEnd3 P.h) = _
    rw [add_mul, mul_add, add_sub_add_comm, hKillInv, hKillMul, ← add_smul, neg_add_cancel, zero_smul])
  have hSl2Weights : HasSl2Weights n (toEnd3 (P.N - P.h)) := (Polynomial.aeval_algHom_apply continuousToEndAlgHom (P.N - P.h) _).trans ((congrArg continuousToEndAlgHom hWeightsMinus).trans (map_zero _))
  have hMapFrobZero : ∀ s, prob n 1 (P.N - P.h) (P.halfDifferentialMinusCommutator s) = P.halfDifferentialMinusCommutator (prob n 0 (P.N - P.h) s) := fun s => by
    have := (((pl _ n _).2.2.1 hSl2Weights).2.2.2.2.2.2.1 _ hWeightNeg).2.1 0
    rw [hProbToEnd, hProbToEnd] at this
    exact LinearMap.congr_fun this s
  have hMapFrobK : ∀ s, prob n k (P.N + P.h) (P.halfDifferentialMinusCommutator s) = P.halfDifferentialMinusCommutator (prob n k (P.N + P.h) s) := fun s => by
    have := ((pl _ n _).1 _ _ hCommFrob).1 k
    rw [hProbToEnd] at this
    exact LinearMap.congr_fun this s
  have hCommNH : Commute P.N P.h := hAdmissible64.1.sl.hBracket2 ▸ (hAdmissible64.1.hCommNL.mul_right hAdmissible64.1.hNLam).sub_right (hAdmissible64.1.hNLam.mul_right hAdmissible64.1.hCommNL)
  have hCommSumDiff : Commute (P.N + P.h) (P.N - P.h) := ((Commute.refl _).sub_right hCommNH).add_left (hCommNH.symm.sub_right (Commute.refl _))
  have cm := ((pl _ n _).1 _ _ (((pl _ n _).1 _ _ hCommSumDiff.eq).1 k).symm).1 0
  have iA := (((pl _ n _).2.2.1 hWeightsMinus).1 0 0).trans (if_pos rfl)
  have hDiag := (((pl _ n _).2.2.1 hWeightsPlus).1 k k).trans (if_pos rfl)
  obtain ⟨u, hu, s, s1, s2⟩ := hOrthSolv S P hAdmissible64 a ha (P.halfDifferentialMinusCommutator, P.dPlusAdjoint) (.tail _ (.tail _ (.head _))) fun s => by
    rw [Completion.inner_coe]
    exact (hKillDet.adj.symm s a).trans (by rw [h0, inner_zero_right])
  obtain ⟨t, t1, t2⟩ := reg ((prob n 0 (P.N - P.h)).completion u) ⟨fun j => prob n 0 (P.N - P.h) (s j),
    (((prob n 0 (P.N - P.h)).completion.continuous.tendsto u).comp s1).congr fun j => completion_apply_coe3 _ _, by
      have := ((prob n 1 (P.N - P.h)).completion.continuous.tendsto _).comp s2
      rw [completion_apply_coe3, h1] at this
      exact this.congr fun j => (completion_apply_coe3 _ _).trans (congrArg _ (hMapFrobZero _))⟩ (by rw [← completion_mul_apply2, iA])
  have hMapZeroId : prob n 0 (P.N - P.h) t = t := Completion.coe_injective S (by rw [← completion_apply_coe3, t1, ← completion_mul_apply2, iA])
  refine ⟨prob n k (P.N + P.h) t, ?_, by rw [← hMapFrobK, t2, h2], ?_, ContinuousLinearMap.ext_iff.1 hDiag t⟩
  · rw [← completion_apply_coe3, t1]
    exact hPerpStable _ _ (add_mem nm hm) _ (hPerpStable _ _ (sub_mem nm hm) _ hu)
  · exact (ContinuousLinearMap.ext_iff.1 cm t).trans (congrArg (fun v => prob n k (P.N + P.h) v) hMapZeroId)
end CompletionHodgeRegularity

theorem harmonic_regularity_lift : ExtendedLaws → Regular2 → harmonicRegularityLift := by
  intro H reg n V _ _ _ G Z K k a ha ty loc
  obtain ⟨hOneLeI, -, -, -, -, -, hOps, -, hOpsSpec⟩ := H.PointwiseActionOperators n V G Z K
  obtain ⟨g1, g2, hGraphSpec, -⟩ := H.ComplexStructure2 n V G
  obtain ⟨hAdmissible64, b, fb⟩ := (H.modelsExist n V G Z).2 K
  have hCompatN : K.IntertwinesPointwise K.P.N fun _ => G.N := hOneLeI _ ((H.auxInput10 n V G Z).2.2.2.1 _ (.head _))
  have hCompatH : K.IntertwinesPointwise K.P.h fun _ => G.h := hOneLeI _ ((H.auxInput10 n V G Z).2.2.2.1 _ (.tail _ (.head _)))
  have hCompatDiff : K.IntertwinesPointwise (K.P.N - K.P.h) fun _ => G.N - G.h := fun s x => by
    rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, hCompatN, hCompatH, ContinuousLinearMap.sub_apply]
  have hCompatSum : K.IntertwinesPointwise (K.P.N + K.P.h) fun _ => G.N + G.h := fun s x => by
    rw [ContinuousLinearMap.add_apply, map_add, Pi.add_apply, hCompatN, hCompatH, ContinuousLinearMap.add_apply]
  have hSl2Transfer : ∀ X (T : V →L[ℂ] V), K.IntertwinesPointwise X (fun _ => T) → HasSl2Weights n T → HasSl2Weights n X := fun X T h g =>
    ContinuousLinearMap.ext fun s => K.inj (funext fun x => (hOps _ _ _ h s x).trans
      ((ContinuousLinearMap.ext_iff.1 g _).trans (congrFun (map_zero K.ι) x).symm))
  have h1 : prob n 1 (K.P.N - K.P.h) a = a := K.inj (funext fun x => (hOps _ _ _ hCompatDiff a x).trans (ty x).1)
  have h0 : K.P.halfDifferentialMinusCommutator a = 0 := K.inj (funext fun x => by
    obtain ⟨c, f, hc, hx, ev⟩ := loc x
    have e : fderiv ℝ (G.zerothOrderOp f) (c x) = fderiv ℝ (G.rep (K.ι a) c) (c x) := EventuallyEq.fderiv_eq (ev.mono fun y h => h.2.2)
    have z := (H.delBarIds n V G f _ ev.self_of_nhds.1).2.2.2.1
    have e' : G.zerothOrderOp (G.rep (K.ι a) c) (c x) = G.zerothOrderOp (G.zerothOrderOp f) (c x) := Finset.sum_congr rfl fun j _ => by rw [antiholomorphicPartial, antiholomorphicPartial, e]
    rw [(((H.D2 n V G Z).1 (K.ι (K.P.halfDifferentialMinusCommutator a)) x).2 c ((H.D1 n Z).1 c hc).1 hx).1, (hOpsSpec c a hc _ (c.map_source hx)).1, e', z, map_zero, map_zero]
    rfl)
  obtain ⟨s, s1, s2, hThreeTerm, hThreeTermSpec⟩ := CompletionHodgeRegularity.exists_preimage_fixed_projectors H.A1 H.kaehlerIds H.orthogonalSolvability H.filtrationModule K.P hAdmissible64 fb (hSl2Transfer _ _ hCompatDiff g1) (hSl2Transfer _ _ hCompatSum g2) ha h0 h1
    (K.inj (funext fun x => (hOps _ _ _ hCompatSum a x).trans (ty x).2)) fun u l p => reg n V G Z K u a l p h1 loc
  exact ⟨s, s1, s2, fun x => ⟨(hGraphSpec _).1 ((hOps _ _ _ hCompatDiff s x).symm.trans (congrFun (congrArg K.ι hThreeTerm) x)),
    (hOps _ _ _ hCompatSum s x).symm.trans (congrFun (congrArg K.ι hThreeTermSpec) x)⟩⟩
end ProjectiveVarieties2.OperatorModel
