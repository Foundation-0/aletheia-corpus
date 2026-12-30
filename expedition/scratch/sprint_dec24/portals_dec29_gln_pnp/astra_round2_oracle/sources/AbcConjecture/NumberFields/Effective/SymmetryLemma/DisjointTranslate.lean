import AbcConjecture.NumberFields.Effective.SymmetryLemma.StatementPrerequisites
import AbcConjecture.Foundations.Places.VariableFiltrationPartyModel
import AbcConjecture.Foundations.Places.Tensor
import AbcConjecture.Foundations.Places.VariableConjugacy.Conjugacy
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Spread.SymmetryLemma.Far
open AbcFoundations AbcFoundations.Heights HCone Hadamard AbcNumberFields.E.Rep AbcNumberFields.E.Spread

section Copy
variable {K : Type} [Field K]

def WordOn (A : LeveledPartitionPartyModel K) (I : Finset Name) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  PP.Word (stepsOn LeveledPartitionParty.Plus A.F I) ι S

theorem WordOn.mono {A : LeveledPartitionPartyModel K} {I J : Finset Name} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : WordOn A I S) (le : I ⊆ J) : WordOn A J S :=
  PP.Word.mono (𝒰 := stepsOn LeveledPartitionParty.Plus A.F I) (𝒱 := stepsOn LeveledPartitionParty.Plus A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.mono_set le, e⟩) h

theorem word_exists_on {A : LeveledPartitionPartyModel K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.Word S) :
    ∃ I, WordOn A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, WordOn A I S) → (∃ I, WordOn A I T) →
      ∃ I, WordOn A I S ∧ WordOn A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a

theorem exists_far_off (A : LeveledPartitionPartyModel K) (prod : ProductLaw LeveledPartitionParty.Plus A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (words : ∀ a, A.Word (y.step a)) (mean : y.mean = 0) (N : Finset Name) :
    ∃ (g : AbcFoundations.GG Name) (I I' : Finset Name), N ⊆ I ∧ Disjoint I I' ∧ (fine I).move g.1 = fine I' ∧
      dist y (A.mv g y) ^ 2 = 2 * HCone.nrm y ^ 2 := by
  choose! J hJ using fun (S : A.M.Sub Unit) (hS : A.Word S) => word_exists_on hS
  obtain ⟨I', g, hd, -, fine', off'⟩ := VarConjugacy.exists_move_off (fin.toFinset.biUnion J ∪ N)
  have on : ∀ a, WordOn A (fin.toFinset.biUnion J ∪ N) (y.step a) := fun a =>
    (hJ _ (words a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have on' : ∀ a, WordOn A I' ((A.mv g y).step a) := fun a =>
    (A.act.hom g).word (𝒰 := stepsOn LeveledPartitionParty.Plus A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move fine' off', e ▸ A.act_F g x b hx⟩) (on a)
  have zero : ∀ I a, WordOn A I ((0 : A.M.F).step a) := fun I a => by
    rw [Fil.zero_step]
    split_ifs
    exacts [PP.Word.top _, PP.Word.bot _]
  have far := FiniteLengthSystem.Indep.dist_box_sq (prod.indep hd) (PP.closed_word _) (PP.closed_word _) A.mass on (zero _)
    (zero _) on' (mean.trans Fil.mean_zero.symm)
  rw [box_zero, zero_box, dist_comm 0, ← HCone.nrm, ← HCone.nrm, ← coneInner_self (A.mv g y), A.inner_move_move₃, coneInner_self] at far
  exact ⟨g, _, I', Finset.subset_union_right, hd, fine', far.trans (two_mul _).symm⟩

end Copy

theorem dependsOn_moveVariable {Γ : Type} {g : GG} {I I' N : Finset Name} (hN : N ⊆ I)
    (mv : (fine I).move g.1 = fine I') (E : NameSampleSpace → Γ) (hE : DependsOn E (N : Set Name)) :
    DependsOn (variableMap₂ g E) (I' : Set Name) := by
  intro ω ω' e
  have h1 : (fine I') ω ω' := Supp.fine_iff.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := Supp.fine_iff.1 (Supp.move_iff.1 h1)
  exact hE fun n hn => h2 n (hN hn)

theorem farOn : FarOn := by
  intro A y hy N
  have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  have fin' : (Set.range y.ctr.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.mean, rfl⟩)
  have words' : ∀ a, A.toLeveledPartitionPartyModel.Word (y.ctr.step a) := fun a => hy.2 (a - -y.mean)
  obtain ⟨g, I, I', hN, hd, mv, far⟩ :=
    exists_far_off A.toLeveledPartitionPartyModel A.prod fin' words' (Fil.mean_centered hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => dependsOn_moveVariable hN mv E hE⟩
  have ctr_mv_comm : (A.mv g y).ctr = A.mv g y.ctr := by
    show (A.mv g y).addConst (-(A.mv g y).mean) = A.mv g (y.addConst (-y.mean))
    rw [A.toLeveledPartitionPartyModel.mean_mv, A.toLeveledPartitionPartyModel.mv_addConst]
  show dist y (A.mv g y) ^ 2 = 2 * nrm y.ctr ^ 2
  rw [Fil.dist_sq_eq_dist_centered_sq_add hm, ctr_mv_comm, A.toLeveledPartitionPartyModel.mean_mv, sub_self, zero_pow two_ne_zero, add_zero]
  exact far

theorem farOn_of : FarOn_of := fun _ _ => farOn

end AbcNumberFields.E.Spread.SymmetryLemma.Far
