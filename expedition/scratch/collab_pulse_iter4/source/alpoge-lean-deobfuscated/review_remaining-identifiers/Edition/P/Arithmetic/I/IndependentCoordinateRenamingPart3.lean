/- Reading edition
Shows that fixing coordinates removes their contribution to dependence and proves
independence and equal displacement results for suitable coordinate renamings.
-/

import P.Arithmetic.I.IndependentRenamingReductionStatementsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.HasBoundedFibers.isWindowWeight.Indep
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ArithmeticCore.E.HasBoundedFibers

def overwriteOn (I : Finset CoordSlot) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))) (ω : SampleDomain) : SampleDomain :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

theorem overwrite_restriction_eq_self (I : Finset CoordSlot) (ω : SampleDomain) : overwriteOn I (restrictTo I ω) ω = ω :=
  funext fun n => by
    unfold overwriteOn
    split_ifs with h
    · rfl
    · rfl

theorem overwrite_eq_self_of_restrict_eq {I : Finset CoordSlot} {t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))} {ω : SampleDomain} (h : restrictTo I ω = t) :
    overwriteOn I t ω = ω := h ▸ overwrite_restriction_eq_self I ω

theorem dependsOn_overwrite_of_union {Γ : Type} {E : SampleDomain → Γ} {I K : Finset CoordSlot}
    (hE : DependsOn E ((I ∪ K : Finset CoordSlot) : Set CoordSlot)) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))) :
    DependsOn (fun ω => E (overwriteOn I t ω)) (K : Set CoordSlot) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold overwriteOn
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

theorem restriction_fiber_mass_pos (I : Finset CoordSlot) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))) :
    0 < prob (fun ω => restrictTo I ω = t) :=
  Locality.prob_pos_of_mem ((Locality.loc_restrict I).comp (· = t)) (ω := extend2 I t) (Locality.restrict_extend I t)

theorem indep_rename_and_pair_restriction : IndepRename := by
  intro Γ E I K K' g hDisjointUnion hKAux hDepthPos hex hind
  classical
  have hIK : Disjoint I K := hDisjointUnion.mono_right Finset.subset_union_left
  have hRenameFix : rename2 g (restrictTo I) = restrictTo I :=
    PrimeCoordinates.Renaming.rename_eq_of_disjoint (PrimeCoordinates.isInvolutiveSwap.renaming hex).1 hDisjointUnion.symm (Locality.restrict_dependsOn I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))),
      DependsOn (fun ω => E (overwriteOn I t ω) = b) (K : Set CoordSlot) := fun b t =>
    Locality.dependsOn_of_determined (dependsOn_overwrite_of_union hDepthPos t) (Locality.determined_comp _ (· = b))
  have hForallA : ∀ (a : Γ) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))),
      DependsOn (rename2 g fun ω => E (overwriteOn I t ω) = a) (K' : Set CoordSlot) := fun a t => by
    have := PrimeCoordinates.isInvolutiveSwap.depends_on_rename hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (overwriteOn I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have hForallT : ∀ t : (n : I) → Fin (SizedIndex.size (n : CoordSlot)),
      DependsOn (fun ω => restrictTo I ω = t) (I : Set CoordSlot) := fun t =>
    Locality.dependsOn_of_determined (Locality.restrict_dependsOn I) (Locality.determined_comp _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))),
      prob (fun ω => E (overwriteOn I t ω) = b) = prob (fun ω => E ω = b) := fun b t => by
    have h1 : prob (fun ω => E ω = b ∧ restrictTo I ω = t) = prob (fun ω => E ω = b) * prob (fun ω => restrictTo I ω = t) :=
      hind.2.2 b t
    have h2 : prob (fun ω => E ω = b ∧ restrictTo I ω = t) =
        prob (fun ω => restrictTo I ω = t) * prob (fun ω => E (overwriteOn I t ω) = b) := by
      rw [← Locality.prob_and_of_disjoint (hForallT t) (hB b t) hIK]
      exact Locality.prob_congr fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [overwrite_eq_self_of_restrict_eq x]; exact e⟩,
        fun ⟨x, e⟩ => ⟨by rw [overwrite_eq_self_of_restrict_eq x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (restriction_fiber_mass_pos I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))),
      prob (fun ω => restrictTo I ω = t ∧ (rename2 g E ω = a ∧ E ω = b)) =
        prob (fun ω => restrictTo I ω = t) * (prob (fun ω => E ω = a) * prob (fun ω => E ω = b)) := fun a b t => by
    have hDepends : DependsOn (fun ω => E (overwriteOn I t ω) = b ∧ rename2 g (fun ω => E (overwriteOn I t ω) = a) ω)
        ((K ∪ K' : Finset CoordSlot) : Set CoordSlot) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (hForallA a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : prob (fun ω => restrictTo I ω = t ∧ (rename2 g E ω = a ∧ E ω = b)) =
        prob (fun ω => restrictTo I ω = t ∧ (E (overwriteOn I t ω) = b ∧ rename2 g (fun ω => E (overwriteOn I t ω) = a) ω)) := by
      refine Locality.prob_congr fun ω => and_congr_right fun x => ?_
      have x' : restrictTo I (g.1.symm ω) = t := (congrFun hRenameFix ω).trans x
      have s1 : (rename2 g E ω = a) ↔ rename2 g (fun ω => E (overwriteOn I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (overwriteOn I t (g.1.symm ω)) = a
        rw [overwrite_eq_self_of_restrict_eq x']
      rw [s1, overwrite_eq_self_of_restrict_eq x, and_comm]
    rw [e1, Locality.prob_and_of_disjoint (hForallT t) hDepends hDisjointUnion,
      Locality.prob_and_of_disjoint (hB b t) (hForallA a t) hKAux.symm,
      prob_rename g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (prob fun ω => E ω = b)]
  have hLoc : ∀ a b : Γ, Loc (fun ω => rename2 g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.rename2 g).pair2 hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have hJointValue : ∀ a b : Γ, prob (fun ω => rename2 g E ω = a ∧ E ω = b) =
      prob (fun ω => E ω = a) * prob (fun ω => E ω = b) := fun a b => by
    rw [← Locality.sum_prob_eq_and_eq_prob (Locality.loc_restrict I) (hLoc a b) (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      Locality.sum_projections_eq_self (Locality.loc_restrict I) fun _ => Finset.mem_univ _, one_mul]
  have hMapEq : ∀ a : Γ, prob (fun ω => rename2 g E ω = a) = prob (fun ω => E ω = a) := fun a =>
    prob_rename g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.rename2 g, hind.1, fun a b => by rw [hJointValue, hMapEq]⟩,
    (hind.1.rename2 g).pair2 hind.1, Locality.loc_restrict I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : prob (fun ω => PrimeCoordinates.pair2 (rename2 g E) E ω = (a, b) ∧ restrictTo I ω = t) =
      prob (fun ω => restrictTo I ω = t ∧ (rename2 g E ω = a ∧ E ω = b)) :=
    Locality.prob_congr fun ω => by rw [Prod.ext_iff, and_comm]
  have hPairMap : prob (fun ω => PrimeCoordinates.pair2 (rename2 g E) E ω = (a, b)) = prob (fun ω => rename2 g E ω = a ∧ E ω = b) :=
    Locality.prob_congr fun ω => Prod.ext_iff
  rw [e2, hPairMap, triple, hJointValue, mul_comm]

theorem dist_smul_eq_of_indep_renames : IndepDisplacement := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : ApproxEqualJointLaws (rename2 g E) (rename2 g' E) := fun c =>
    (Locality.same_law_of_action h1.2.1 g c).trans (Locality.same_law_of_action h1.2.1 g' c).symm
  obtain ⟨γ, hGammaFirst, hGammaSecond⟩ := Locality.conj_pair (h1.1.pair2 h1.2.1) (h2.1.pair2 h2.2.1)
    (Locality.same_law_pair_of_indep h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ hGammaSecond
  have hk : rename2 (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun hGammaFirst (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have hSmul : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, hSmul]

theorem indep_rename_reduction : IndepRenameReduction := fun _ _ => indep_rename_and_pair_restriction

theorem indep_displacement_reduction : IndepDisplacementReduction := fun _ _ => dist_smul_eq_of_indep_renames

end ArithmeticCore.E.HasBoundedFibers.isWindowWeight.Indep
