/- Reading edition
Uses generator erasure to relate marked and unmarked word actions and establishes
continuity, transitivity, nonclosure and cut formulas for marked branch data.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

open Set ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy ArithmeticCore.MilnorWood2.RootMonodromy

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding

variable {k d n : ℕ}

private lemma not_closed_univ_of_branch_data (hW : wordActionLaws) (hF : cycleCountClosedIff) (Q : GaloisBasis k (d + 2)) (u : Good k (d + 2))
    (v : Fin k) : ¬IsPeriodic2 (Q.ε u) .univ v := by
  intro hWitness
  have hEdges2 : isTransitiveLoopless (Q.ε u) := (Q.edges u).1
  have hUnivAll : ∀ w, IsPeriodic2 (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := hEdges2.2 v w
    obtain ⟨n, hn, hn1⟩ := hWitness
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have hPowFix : walkEndpoint (Q.ε u) v (subsetWord .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (subsetWord .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (subsetWord .univ ^ n)).1 (subsetWord .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (subsetWord .univ ^ m)).1 (subsetWord .univ ^ n)).2
    rw [hPowFix, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ hEdges2.1).2 hUnivAll
  have hc : 0 < coxeterCycleCount (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold coxeterCycleCount
    have : Nonempty (Quot fun v w => walkEndpoint (Q.ε u) v (subsetWord (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.genus2
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private lemma exists_marked_erasure_hom (hE : ProjectionSectionCompatible) (Q : MarkedBranchData k d n) (u : AdmissibleParameters2 k (d + 2) n) :
    ∃ π : Order.InvolutionGroup (d + n + 2) →* Order.InvolutionGroup (d + 2),
      (∀ S, π (subsetWord S) = subsetWord {i | Q.j u i ∈ S}) ∧
      ∀ v g, walkEndpoint (Q.ε u.toRootMonodromyGood) v (π g) = walkEndpoint (Q.ε' u) v g ∧
        exists_conjugating (Q.ε u.toRootMonodromyGood) v (π g) = π (exists_conjugating (Q.ε' u) v g) := by
  obtain ⟨π, _σ, hPiSpec4, hSigmaSpec14, hPiSpec13, hWitness⟩ := hE d (d + n) (Fin k) (Q.j u) (Q.ε u.toRootMonodromyGood) (Q.ε' u) (Q.extend u)
  exact ⟨π, hPiSpec13, fun v g => (hWitness v).1 g⟩

open Classical in
theorem marked_branch_transport_properties : MarkedBranchTransportStep := by
  intro hAssembledAndClosing hAux hClosingAux k d n Q
  refine ⟨?_, fun u => ?_⟩
  · have hQ := (hClosingAux k (d + 2) n (d + n + 2) Q.pos (by omega)).1
    refine continuous_induced_rng.2 ?_
    have heq : (Subtype.val ∘ Q.all) = (markedPolynomialCoeff (d + n + 2)) ∘ Subtype.val := by
      funext u
      exact Q.all_eq u
    rw [heq]
    exact (continuousOn_univ.mp hQ.continuousOn).comp continuous_subtype_val
  obtain ⟨π, hPiSpec13, hπ⟩ := exists_marked_erasure_hom hAux.erase Q u
  have hEdges2 : isTransitiveLoopless (Q.ε u.toRootMonodromyGood) := (Q.edges u.toRootMonodromyGood).1
  have huniv : π (subsetWord .univ) = subsetWord .univ := by
    rw [hPiSpec13]
    congr 1
    ext i
    simp
  have hNoUniv : ∀ v, ¬IsPeriodic2 (Q.ε u.toRootMonodromyGood) .univ v :=
    not_closed_univ_of_branch_data hAssembledAndClosing.monodromy_package_assembled.walkTrace hAssembledAndClosing.monodromy_package_assembled.boundaryData Q.toGaloisBasis u.toRootMonodromyGood
  refine ⟨fun v w => ?_, fun v => ⟨hNoUniv v, ?_⟩, fun a b h v hadm => ?_⟩
  · obtain ⟨m, hm⟩ := hEdges2.2 v w
    exact ⟨m, by rw [← (hπ v _).1, map_pow, huniv, hm]⟩
  · rintro ⟨m, hm0, hm⟩
    exact hNoUniv v ⟨m, hm0, by rw [← huniv, ← map_pow, (hπ v _).2, hm, map_one]⟩
  · have hM := (Q.edges u.toRootMonodromyGood).2.2 a b h v hadm
    refine hM.trans ?_
    rw [← (hπ v _).1, hPiSpec13]
    congr 2
    ext i
    simp [RootTrackingData.at, Q.branch u i]

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
