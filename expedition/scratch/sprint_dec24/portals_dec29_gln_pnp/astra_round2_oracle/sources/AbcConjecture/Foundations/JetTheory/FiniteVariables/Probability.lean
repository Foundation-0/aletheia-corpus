module

public import AbcConjecture.Foundations.JetTheory.FiniteVariables.Defs
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable {Γ Δ Θ : Type}

namespace FiniteVariables
abbrev OmI (I : Finset Name) : Type := (n : I) → Fin (Alphabet.size (n : Name))

theorem restrictNames_extend (I : Finset Name) (x : OmI I) : CoordinateRestriction₂ I (extend I x) = x :=
  funext fun n => dite_eq_left n.2

theorem apply_extend_coordinateRestriction {Z : NameSampleSpace → Γ} {I : Finset Name} (h : DependsOn Z (I : Set Name)) (ω : NameSampleSpace) :
    Z (extend I (CoordinateRestriction₂ I ω)) = Z ω :=
  h fun _ hn => dite_eq_left hn

theorem dependsOn_coordinateRestriction₃ (I : Finset Name) : DependsOn (CoordinateRestriction₂ I) (I : Set Name) :=
  fun _ _ h => funext fun n => h n n.2

theorem local_coordinateRestriction (I : Finset Name) : Loc (CoordinateRestriction₂ I) := ⟨I, dependsOn_coordinateRestriction₃ I⟩

theorem dependsOn_funOf {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {S : Set Name} (h : DependsOn Z S) (h' : FunOf Z' Z) :
    DependsOn Z' S := fun _ _ e => h' _ _ (h e)

theorem dependsOn_pair {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {I I' : Finset Name} (h : DependsOn Z (I : Set Name))
    (h' : DependsOn Z' (I' : Set Name)) : DependsOn (pair Z Z') ((I ∪ I' : Finset Name) : Set Name) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [show n ∈ I from hn]))
    (h' fun n hn => e n (by simp [show n ∈ I' from hn]))

theorem funOf_comp (Z : NameSampleSpace → Γ) (f : Γ → Δ) : FunOf (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem exists_event {Z : NameSampleSpace → Γ} {A : NameSampleSpace → Prop} (h : FunOf A Z) : ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun a => ⟨ω, rfl, a⟩, fun ⟨ω', e, a⟩ => h ω' ω e ▸ a⟩⟩
end FiniteVariables

theorem dependsOn_iff_on {Z : NameSampleSpace → Γ} {I : Finset Name} :
    DependsOn Z (I : Set Name) ↔ Var.IsVariableOn (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h (Supp.fine_iff.1 e), fun h _ _ e => h (Supp.fine_iff.2 e)⟩

theorem Loc.funOf {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Loc Z) (h' : FunOf Z' Z) : Loc Z' :=
  h.imp fun _ hI => FiniteVariables.dependsOn_funOf hI h'
theorem Loc.comp {Z : NameSampleSpace → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) := h.funOf (FiniteVariables.funOf_comp Z f)
theorem Loc.pair {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') : Loc (pair Z Z') :=
  let ⟨_, hI⟩ := h
  let ⟨_, hI'⟩ := h'
  ⟨_, FiniteVariables.dependsOn_pair hI hI'⟩
theorem Loc.pi {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, NameSampleSpace → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  have := Fintype.ofFinite σ
  choose I hI using h
  refine ⟨Finset.univ.biUnion I, fun ω ω' e => funext fun α => hI α fun n hn => e n ?_⟩
  exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hn⟩
theorem Loc.finite_range {Z : NameSampleSpace → Γ} (h : Loc Z) : (Set.range Z).Finite := by
  obtain ⟨I, hI⟩ := h
  refine (Set.finite_range fun x => Z (extend I x)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨CoordinateRestriction₂ I ω, FiniteVariables.apply_extend_coordinateRestriction hI ω⟩

theorem ker_varMove (g : Ren) (Z : NameSampleSpace → Γ) : Setoid.ker (variableMap₂ g Z) = Var.move g.1 (Setoid.ker Z) := rfl
theorem ker_coordinateRestriction (I : Finset Name) : Setoid.ker (CoordinateRestriction₂ I) = fine I := rfl
theorem varMove_eq_iff_mem_stabilizer {g : Ren} {Z : NameSampleSpace → Γ} : variableMap₂ g Z = Z ↔ g ∈ stab (Setoid.ker Z) := by
  refine ⟨fun h ω => ?_, fun h => funext fun ω => ?_⟩
  · simpa using (congrFun h (g.1 ω)).symm
  · simpa using (h (g.1.symm ω)).symm

namespace FiniteVariables
theorem varMove_mul (g h : Ren) (Z : NameSampleSpace → Γ) : variableMap₂ (g * h) Z = variableMap₂ g (variableMap₂ h Z) := rfl
theorem varMove_varMove_inv (g : Ren) (Z : NameSampleSpace → Γ) : variableMap₂ g (variableMap₂ g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)

theorem dependsOn_varMove {g : Ren} {I : Finset Name} (hg : Renaming g.1 I) {Z : NameSampleSpace → Γ}
    (h : DependsOn Z (I : Set Name)) : DependsOn (variableMap₂ g Z) (I : Set Name) :=
  fun _ _ e => h (Supp.fine_iff.1 (hg.inv.2 _ _ (Supp.fine_iff.2 e)))

theorem exists_common {Z : NameSampleSpace → Γ} (h : Loc Z) (g : Ren) :
    ∃ I : Finset Name, DependsOn Z (I : Set Name) ∧ Renaming g.1 I := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJ⟩ := g.2
  exact ⟨I ∪ J, hI.mono (by simp), hJ.mono Finset.subset_union_right⟩

theorem exists_common₂ {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset Name, DependsOn Z (I : Set Name) ∧ DependsOn Z' (I : Set Name) :=
  let ⟨I, hI⟩ := h.pair h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem measurable_coordinateRestriction (I : Finset Name) : Measurable (CoordinateRestriction₂ I) :=
  Measurable.of_eval fun n => measurable_pi_apply n.1

theorem map_coordinateRestriction_singleton (I : Finset Name) (x : OmI I) :
    (UniformNameMeasure.map (CoordinateRestriction₂ I)).real {x} = 1 / Fintype.card (OmI I) := by
  have h : UniformNameMeasure.map (CoordinateRestriction₂ I) = _ := Measure.infinitePi_map_restrict _
  rw [h, measureReal_def, Measure.pi_singleton]
  simp [ENNReal.toReal_prod]

theorem finiteProb_comp_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    FiniteEntropy₂.pr (fun x => p (e x)) = FiniteEntropy₂.pr p := by
  classical
  unfold FiniteEntropy₂.pr
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e fun x => by simp
end FiniteVariables

theorem Loc.variableMap₅ {Z : NameSampleSpace → Γ} (h : Loc Z) (g : Ren) : Loc (variableMap₂ g Z) :=
  let ⟨I, hI, hg⟩ := FiniteVariables.exists_common h g
  ⟨I, FiniteVariables.dependsOn_varMove hg hI⟩

theorem prob_eq_probOn {A : NameSampleSpace → Prop} {I : Finset Name} (h : DependsOn A (I : Set Name)) : pr A = nameCountingProb I A := by
  classical
  have e : {ω | A ω} = CoordinateRestriction₂ I ⁻¹' (Finset.univ.filter fun x => A (extend I x) : Finset (FiniteVariables.OmI I)) := by
    ext ω
    simp [FiniteVariables.apply_extend_coordinateRestriction h]
  rw [pr, e, ← map_measureReal_apply (FiniteVariables.measurable_coordinateRestriction I) MeasurableSet.of_discrete, ← sum_measureReal_singleton]
  simp only [FiniteVariables.map_coordinateRestriction_singleton, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  unfold nameCountingProb FiniteEntropy₂.pr
  congr

theorem prob_renameVar (g : Ren) {A : NameSampleSpace → Prop} (h : Loc A) : pr (variableMap₂ g A) = pr A := by
  obtain ⟨I, hI, hg⟩ := FiniteVariables.exists_common h g
  let f : FiniteVariables.OmI I → FiniteVariables.OmI I := fun x => CoordinateRestriction₂ I (g.1.symm (extend I x))
  have inj : Function.Injective f := fun x y e => by
    have := hg.2 _ _ e
    rw [g.1.apply_symm_apply, g.1.apply_symm_apply] at this
    exact (FiniteVariables.restrictNames_extend I x).symm.trans (Eq.trans this (FiniteVariables.restrictNames_extend I y))
  rw [prob_eq_probOn hI, prob_eq_probOn (FiniteVariables.dependsOn_varMove hg hI), nameCountingProb, nameCountingProb,
    ← FiniteVariables.finiteProb_comp_equiv (Equiv.ofBijective f inj.bijective_of_finite) fun x => A (extend I x)]
  exact congrArg FiniteEntropy₂.pr (funext fun x => (FiniteVariables.apply_extend_coordinateRestriction hI _).symm)

namespace FiniteVariables
theorem eventProb_nonneg (A : NameSampleSpace → Prop) : 0 ≤ pr A := measureReal_nonneg
theorem eventProb_le_one (A : NameSampleSpace → Prop) : pr A ≤ 1 := measureReal_le_one
theorem prob_congr₂ {A B : NameSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : pr A = pr B :=
  congrArg pr (funext fun ω => propext (h ω))
theorem prob_eq_one_of_forall {A : NameSampleSpace → Prop} (h : ∀ ω, A ω) : pr A = 1 := by
  rw [pr, Set.eq_univ_of_forall (s := {ω | A ω}) h, probReal_univ]
theorem prob_eq_zero_of_forall_not {A : NameSampleSpace → Prop} (h : ∀ ω, ¬ A ω) : pr A = 0 := by
  rw [pr, Set.eq_empty_of_forall_notMem (s := {ω | A ω}) h, measureReal_empty]

theorem measurableSet_of_loc {A : NameSampleSpace → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  have e : {ω | A ω} = CoordinateRestriction₂ I ⁻¹' {x | A (extend I x)} := by
    ext ω
    simp [apply_extend_coordinateRestriction hI]
  exact e ▸ measurable_coordinateRestriction I MeasurableSet.of_discrete

theorem eventProb_pos {A : NameSampleSpace → Prop} (h : Loc A) {ω : NameSampleSpace} (hω : A ω) : 0 < pr A := by
  classical
  obtain ⟨I, hI⟩ := h
  rw [prob_eq_probOn hI, nameCountingProb, FiniteEntropy₂.pr]
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨CoordinateRestriction₂ I ω, ?_⟩)) (Nat.cast_pos.2 Fintype.card_pos)
  simpa [apply_extend_coordinateRestriction hI] using hω

theorem sum_prob_eq_and {Z : NameSampleSpace → Γ} {A : NameSampleSpace → Prop} (hZ : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, pr (fun ω => Z ω = c ∧ A ω) = pr A := by
  have e : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := by
    ext ω
    simpa using hs ω
  rw [pr, e, measureReal_biUnion_finset]
  · rfl
  · exact fun c _ c' _ ne => Set.disjoint_left.2 fun ω h h' => ne (h.1.symm.trans h'.1)
  · exact fun c _ => measurableSet_of_loc ((hZ.pair hA).comp fun x => x.1 = c ∧ x.2)

open Classical in
theorem prob_comp_eq_sum_filter {Z : NameSampleSpace → Γ} (hZ : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    pr (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, pr fun ω => Z ω = c := by
  rw [← sum_prob_eq_and (A := fun ω => P (Z ω)) hZ (hZ.comp P) (s := s.filter P) fun ω h => Finset.mem_filter.2 ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => prob_congr₂ fun ω => ⟨And.left, fun e => ⟨e, ?_⟩⟩
  exact (e ▸ (Finset.mem_filter.1 hc).2 : P (Z ω))

theorem exists_values {Z : NameSampleSpace → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.finite_range.toFinset, fun ω => by simp⟩

theorem sum_prob_eq_one {Z : NameSampleSpace → Γ} (hZ : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, pr (fun ω => Z ω = c) = 1 := by
  have h := sum_prob_eq_and (A := fun _ => True) hZ (hZ.comp fun _ => True) (s := s) fun ω _ => hs ω
  rw [prob_eq_one_of_forall fun _ => trivial] at h
  simpa using h

theorem prob_comp_of_uniform [Fintype Γ] {E : NameSampleSpace → Γ} (h : Unif E) (P : Γ → Prop) : pr (fun ω => P (E ω)) = FiniteEntropy₂.pr P := by
  rw [prob_comp_eq_sum_filter h.1 P (s := Finset.univ) fun _ => Finset.mem_univ _, FiniteEntropy₂.pr]
  simp [h.2, div_eq_mul_inv]

theorem prob_and_eq_mul_of_disjoint {A A' : NameSampleSpace → Prop} {I I' : Finset Name} (h : DependsOn A (I : Set Name))
    (h' : DependsOn A' (I' : Set Name)) (hd : Disjoint I I') : pr (fun ω => A ω ∧ A' ω) = pr A * pr A' := by
  have coords : ProbabilityTheory.iIndepFun (fun n (ω : NameSampleSpace) => ω n) UniformNameMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have ind := (coords.indepFun_finset I I' hd measurable_pi_apply).measure_inter_preimage_eq_mul
    {x | A (extend I x)} {x | A' (extend I' x)} MeasurableSet.of_discrete MeasurableSet.of_discrete
  have e : (fun (ω : NameSampleSpace) (n : I) => ω n) ⁻¹' {x | A (extend I x)} = {ω | A ω} :=
    Set.ext fun ω => (apply_extend_coordinateRestriction h ω).to_iff
  have e' : (fun (ω : NameSampleSpace) (n : I') => ω n) ⁻¹' {x | A' (extend I' x)} = {ω | A' ω} :=
    Set.ext fun ω => (apply_extend_coordinateRestriction h' ω).to_iff
  rw [e, e'] at ind
  exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul
end FiniteVariables

end AbcFoundations.JetTheory
