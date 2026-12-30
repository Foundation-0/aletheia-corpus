import AbcConjecture.NumberFields.Effective.SymmetryLemma.StatementPrerequisites

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Spread.SymmetryLemma.Indep
open AbcFoundations AbcFoundations.JetTheory AbcNumberFields.E.Spread

def ovr (I : Finset Name) (t : (n : I) → Fin (Alphabet.size (n : Name))) (ω : NameSampleSpace) : NameSampleSpace :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

theorem overwrite_own_letters (I : Finset Name) (ω : NameSampleSpace) : ovr I (CoordinateRestriction₂ I ω) ω = ω :=
  funext fun n => by
    unfold ovr
    split_ifs with h
    · rfl
    · rfl

theorem overwrite_eq_self_of_letters_eq {I : Finset Name} {t : (n : I) → Fin (Alphabet.size (n : Name))} {ω : NameSampleSpace} (h : CoordinateRestriction₂ I ω = t) :
    ovr I t ω = ω := h ▸ overwrite_own_letters I ω

theorem dependsOn_overwrite {Γ : Type} {E : NameSampleSpace → Γ} {I K : Finset Name}
    (hE : DependsOn E ((I ∪ K : Finset Name) : Set Name)) (t : (n : I) → Fin (Alphabet.size (n : Name))) :
    DependsOn (fun ω => E (ovr I t ω)) (K : Set Name) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold ovr
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

theorem prob_letters_eq_pos (I : Finset Name) (t : (n : I) → Fin (Alphabet.size (n : Name))) :
    0 < pr (fun ω => CoordinateRestriction₂ I ω = t) :=
  FiniteVariables.eventProb_pos ((FiniteVariables.local_coordinateRestriction I).comp (· = t)) (ω := extend I t) (FiniteVariables.restrictNames_extend I t)

theorem exchIndep : ExchangeIndependent := by
  intro Γ E I K K' g hIKK' hKK hdep hex hind
  classical
  have hIK : Disjoint I K := hIKK'.mono_right Finset.subset_union_left
  have hXg : variableMap₂ g (CoordinateRestriction₂ I) = CoordinateRestriction₂ I :=
    JetTheory.Renaming.varMove_eq_of_disjoint (JetTheory.ExchangesNames.renaming hex).1 hIKK'.symm (FiniteVariables.dependsOn_coordinateRestriction₃ I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (Alphabet.size (n : Name))),
      DependsOn (fun ω => E (ovr I t ω) = b) (K : Set Name) := fun b t =>
    FiniteVariables.dependsOn_funOf (dependsOn_overwrite hdep t) (FiniteVariables.funOf_comp _ (· = b))
  have hvB : ∀ (a : Γ) (t : (n : I) → Fin (Alphabet.size (n : Name))),
      DependsOn (variableMap₂ g fun ω => E (ovr I t ω) = a) (K' : Set Name) := fun a t => by
    have := JetTheory.ExchangesNames.dependsOn hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (ovr I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have hXt : ∀ t : (n : I) → Fin (Alphabet.size (n : Name)),
      DependsOn (fun ω => CoordinateRestriction₂ I ω = t) (I : Set Name) := fun t =>
    FiniteVariables.dependsOn_funOf (FiniteVariables.dependsOn_coordinateRestriction₃ I) (FiniteVariables.funOf_comp _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (Alphabet.size (n : Name))),
      pr (fun ω => E (ovr I t ω) = b) = pr (fun ω => E ω = b) := fun b t => by
    have h1 : pr (fun ω => E ω = b ∧ CoordinateRestriction₂ I ω = t) = pr (fun ω => E ω = b) * pr (fun ω => CoordinateRestriction₂ I ω = t) :=
      hind.2.2 b t
    have h2 : pr (fun ω => E ω = b ∧ CoordinateRestriction₂ I ω = t) =
        pr (fun ω => CoordinateRestriction₂ I ω = t) * pr (fun ω => E (ovr I t ω) = b) := by
      rw [← FiniteVariables.prob_and_eq_mul_of_disjoint (hXt t) (hB b t) hIK]
      exact FiniteVariables.prob_congr₂ fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [overwrite_eq_self_of_letters_eq x]; exact e⟩,
        fun ⟨x, e⟩ => ⟨by rw [overwrite_eq_self_of_letters_eq x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (prob_letters_eq_pos I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (Alphabet.size (n : Name))),
      pr (fun ω => CoordinateRestriction₂ I ω = t ∧ (variableMap₂ g E ω = a ∧ E ω = b)) =
        pr (fun ω => CoordinateRestriction₂ I ω = t) * (pr (fun ω => E ω = a) * pr (fun ω => E ω = b)) := fun a b t => by
    have dKK : DependsOn (fun ω => E (ovr I t ω) = b ∧ variableMap₂ g (fun ω => E (ovr I t ω) = a) ω)
        ((K ∪ K' : Finset Name) : Set Name) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (hvB a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : pr (fun ω => CoordinateRestriction₂ I ω = t ∧ (variableMap₂ g E ω = a ∧ E ω = b)) =
        pr (fun ω => CoordinateRestriction₂ I ω = t ∧ (E (ovr I t ω) = b ∧ variableMap₂ g (fun ω => E (ovr I t ω) = a) ω)) := by
      refine FiniteVariables.prob_congr₂ fun ω => and_congr_right fun x => ?_
      have x' : CoordinateRestriction₂ I (g.1.symm ω) = t := (congrFun hXg ω).trans x
      have s1 : (variableMap₂ g E ω = a) ↔ variableMap₂ g (fun ω => E (ovr I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (ovr I t (g.1.symm ω)) = a
        rw [overwrite_eq_self_of_letters_eq x']
      rw [s1, overwrite_eq_self_of_letters_eq x, and_comm]
    rw [e1, FiniteVariables.prob_and_eq_mul_of_disjoint (hXt t) dKK hIKK',
      FiniteVariables.prob_and_eq_mul_of_disjoint (hB b t) (hvB a t) hKK.symm,
      prob_renameVar g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (pr fun ω => E ω = b)]
  have hLoc : ∀ a b : Γ, Loc (fun ω => variableMap₂ g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.variableMap₅ g).pair hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have joint : ∀ a b : Γ, pr (fun ω => variableMap₂ g E ω = a ∧ E ω = b) =
      pr (fun ω => E ω = a) * pr (fun ω => E ω = b) := fun a b => by
    rw [← FiniteVariables.sum_prob_eq_and (FiniteVariables.local_coordinateRestriction I) (hLoc a b) (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      FiniteVariables.sum_prob_eq_one (FiniteVariables.local_coordinateRestriction I) fun _ => Finset.mem_univ _, one_mul]
  have pg : ∀ a : Γ, pr (fun ω => variableMap₂ g E ω = a) = pr (fun ω => E ω = a) := fun a =>
    prob_renameVar g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.variableMap₅ g, hind.1, fun a b => by rw [joint, pg]⟩,
    (hind.1.variableMap₅ g).pair hind.1, FiniteVariables.local_coordinateRestriction I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : pr (fun ω => JetTheory.pair (variableMap₂ g E) E ω = (a, b) ∧ CoordinateRestriction₂ I ω = t) =
      pr (fun ω => CoordinateRestriction₂ I ω = t ∧ (variableMap₂ g E ω = a ∧ E ω = b)) :=
    FiniteVariables.prob_congr₂ fun ω => by rw [Prod.ext_iff, and_comm]
  have e3 : pr (fun ω => JetTheory.pair (variableMap₂ g E) E ω = (a, b)) = pr (fun ω => variableMap₂ g E ω = a ∧ E ω = b) :=
    FiniteVariables.prob_congr₂ fun ω => Prod.ext_iff
  rw [e2, e3, triple, joint, mul_comm]

theorem distEqOfIndep : DistEqOfIndep := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : SameLaw (variableMap₂ g E) (variableMap₂ g' E) := fun c =>
    (FiniteVariables.sameLaw_varMove h1.2.1 g c).trans (FiniteVariables.sameLaw_varMove h1.2.1 g' c).symm
  obtain ⟨γ, hγ1, hγ2⟩ := FiniteVariables.conj_pair (h1.1.pair h1.2.1) (h2.1.pair h2.2.1)
    (FiniteVariables.sameLaw_pair h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ hγ2
  have hk : variableMap₂ (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun hγ1 (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have hγg : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, hγg]

theorem exchIndep_of : ExchangeIndependentOf := fun _ _ => exchIndep

theorem distEqOfIndep_of : DistEqOfIndep_of := fun _ _ => distEqOfIndep

end AbcNumberFields.E.Spread.SymmetryLemma.Indep
