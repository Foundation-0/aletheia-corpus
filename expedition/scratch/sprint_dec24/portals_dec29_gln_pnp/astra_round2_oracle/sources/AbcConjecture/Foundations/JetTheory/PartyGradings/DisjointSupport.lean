module

public import AbcConjecture.Foundations.JetTheory.PartyGradings.VariableFiltrations
public import AbcConjecture.Foundations.Preliminaries.Filtrations.SublatticeCone
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Endomorphisms
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ : Type}

theorem fine_sdiff (A I : Finset Name) : fine (A \ I) = fine A ⊔ off I := by
  refine le_antisymm (fun a b e => ?_) (sup_le (Supp.fine_anti Finset.sdiff_subset) Supp.off_le_fine_sdiff)
  refine (fine A ⊔ off I).trans' (y := fun n => if n ∈ A then a n else b n)
    (le_sup_left (a := fine A) (Supp.fine_iff.2 fun n hn => (ite_eq_left hn).symm))
    (le_sup_right (b := off I) (Supp.off_iff.2 fun n hn => ?_))
  split_ifs with h
  exacts [Supp.fine_iff.1 e n (Finset.mem_sdiff.2 ⟨h, hn⟩), rfl]
theorem off_sdiff (A I : Finset Name) : off (A \ I) = fine I ⊓ off A := by
  refine le_antisymm (le_inf (fun a b e => Supp.fine_iff.2 fun n hn => Supp.off_iff.1 e n (by simp [hn]))
    (Supp.off_mono Finset.sdiff_subset)) fun a b e => Supp.off_iff.2 fun n hn => ?_
  by_cases hI : n ∈ I
  exacts [Supp.fine_iff.1 e.1 n hI, Supp.off_iff.1 e.2 n fun hA => hn (Finset.mem_sdiff.2 ⟨hA, hI⟩)]
theorem fine_union (I J : Finset Name) : fine (I ∪ J) = fine I ⊓ fine J :=
  Setoid.ext fun _ _ => Supp.fine_iff.trans (Finset.forall_mem_union.trans (and_congr Supp.fine_iff Supp.fine_iff).symm)
theorem off_union (I J : Finset Name) : off (I ∪ J) = off I ⊔ off J := by
  refine le_antisymm (fun a b e => ?_)
    (sup_le (Supp.off_mono Finset.subset_union_left) (Supp.off_mono Finset.subset_union_right))
  refine (off I ⊔ off J).trans' (y := fun n => if n ∈ I then b n else a n)
    (le_sup_left (a := off I) (Supp.off_iff.2 fun n hn => (ite_eq_right hn).symm))
    (le_sup_right (b := off J) (Supp.off_iff.2 fun n hn => ?_))
  split_ifs with h
  exacts [rfl, Supp.off_iff.1 e n (by simp [h, hn])]
theorem move_off_of_disjoint {g : Ren} {I I' : Finset Name} (hg : Renaming g.1 I') (hd : Disjoint I I') :
    (off I).move g.1 = off I := by
  have split : off I = fine I' ⊓ off (I ∪ I') := by
    rw [← off_sdiff, Finset.union_sdiff_cancel_right hd]
  rw [split, Var.move_inf, hg.move_fine.1, (hg.mono Finset.subset_union_right).move_fine.2]

theorem step_g (g : Ren) (y : W.M.F) (t : ℝ) : (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem app_mem_stepsOn {g : Ren} {J J' : Finset Name} (h₁ : (fine J).move g.1 = fine J')
    (h₂ : (off J).move g.1 = off J') {U : W.M.Sub Unit} (hU : U ∈ stepsOn LeveledPartitionParty.Plus W.F J) :
    (W.act.hom g).app Unit U ∈ stepsOn LeveledPartitionParty.Plus W.F J' := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, on.move h₁ h₂, W.act_F g x a hx⟩

theorem stepsOn_mono {I J : Finset Name} (h : I ⊆ J) : stepsOn LeveledPartitionParty.Plus W.F I ⊆ stepsOn LeveledPartitionParty.Plus W.F J :=
  fun _ ⟨x, a, hx, on, e⟩ => ⟨x, a, hx, on.mono_set h, e⟩

theorem app_eq_of_mem_stepsOn {g : Ren} {I J : Finset Name} (hg : Renaming g.1 I) (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ stepsOn LeveledPartitionParty.Plus W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  rw [W.act_F g x a hx, on.move_of_disjoint hg hd]

theorem SubOff.move {g : Ren} {I I' : Finset Name} (h₁ : (fine I').move g.1 = fine I)
    (h₂ : (off I').move g.1 = off I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : SubOff W I' S) :
    SubOff W I ((W.act.hom g).app ι S) := by
  refine FiniteLengthSystem.app_mem_cl (W.act_length g ι) (𝒰 := stepsOff W I') (fun U ⟨J, hd, hU⟩ => ?_) h
  obtain ⟨A, hg⟩ := g.2
  have keep := (hg.mono (Finset.subset_union_left (s₂ := J))).move_fine
  refine ⟨(A ∪ J) \ I, Finset.disjoint_sdiff, app_mem_stepsOn (J := (A ∪ J) \ I') ?_ ?_
    (stepsOn_mono (Finset.subset_sdiff.2 ⟨Finset.subset_union_right, hd.symm⟩) hU)⟩
  · rw [fine_sdiff, fine_sdiff, Var.move_sup, keep.1, h₂]
  · rw [off_sdiff, off_sdiff, Var.move_inf, keep.2, h₁]

theorem LivesOff.move {g : Ren} {I I' : Finset Name} (h₁ : (fine I').move g.1 = fine I)
    (h₂ : (off I').move g.1 = off I) {y : W.M.F} (h : LivesOff W I' y) : LivesOff W I (g • y) :=
  fun t => (h t).move h₁ h₂

theorem stepClass_cl (𝒰 : Set (W.M.Sub Unit)) : StepClass (W.M.WordClosure 𝒰 Unit) :=
  ⟨FiniteLengthSystem.word_mem_cl (.top _), FiniteLengthSystem.word_mem_cl (.bot _), (FiniteLengthSystem.closed_cl 𝒰).sup, (FiniteLengthSystem.closed_cl 𝒰).inf,
    fun _ => FiniteLengthSystem.cl_lim⟩

theorem cone_livesOff (I : Finset Name) : IsCone {y | LivesOff W I y} ∧ IsClosed {y | LivesOff W I y} :=
  have h := stepClass_cl (stepsOff W I)
  ⟨⟨h.zero_step, fun c _ => h.smul_step c, fun _ hx _ hy => h.box_step hx hy⟩, h.isClosed⟩
theorem LivesOff.mono {I J : Finset Name} {y : W.M.F} (h : LivesOff W I y) (hJ : J ⊆ I) : LivesOff W J y :=
  fun t => FiniteLengthSystem.cl_mono (𝒰 := stepsOff W I) (fun _ hU => hU.imp fun _ hU => ⟨hU.1.mono_left hJ, hU.2⟩) (h t)
theorem LivesOff.g {I I' : Finset Name} {y : W.M.F} (h : LivesOff W I y) {g : Ren} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : LivesOff W I (g • y) :=
  h.move (hg.move_of_disjoint hd.symm le_rfl) (move_off_of_disjoint hg hd)
theorem livesOn_of_words {I : Finset Name} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.WordClosure (stepsOn LeveledPartitionParty.Plus W.F I) Unit) : LivesOn I y := fun g _ hg hd =>
  Fil.ext (funext fun t =>
    FiniteLengthSystem.app_eq_of_mem_cl (W.act_length g Unit) (fun _ hU => app_eq_of_mem_stepsOn hg hd.symm hU) (h t))
theorem livesOn_F_of_isOn {I : Finset Name} {x : LeveledPartitionParty Name} (h : x.IsOn I) : LivesOn I (W.F x) := fun g _ hg hd => by
  rw [g_F g ⟨I, h⟩, h.move_of_disjoint hg hd.symm]

theorem exists_word_on {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : PP.Word W.steps ι S) :
    ∃ I, PP.Word (stepsOn LeveledPartitionParty.Plus W.F I) ι S := by
  have mono : ∀ {ι : Type} [Fintype ι] {S : W.M.Sub ι} {I J : Finset Name}, I ⊆ J →
      PP.Word (stepsOn LeveledPartitionParty.Plus W.F I) ι S → PP.Word (stepsOn LeveledPartitionParty.Plus W.F J) ι S :=
    fun hIJ => PP.Word.mono fun _ hU => .gen (stepsOn_mono hIJ hU)
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).inf (mono Finset.subset_union_right b)⟩
  | sup _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).sup (mono Finset.subset_union_right b)⟩
  | map t _ a => exact a.imp fun _ a => a.map t
  | comap t _ a => exact a.imp fun _ a => a.comap t

variable [W.IsDense]
theorem exists_word_near {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, PP.Word W.steps ι T ∧ ValLat.d1 S T < ε :=
  (LeveledPartitionPartyModel.IsDense.dense (W := W) ι).ge (Set.mem_univ S) ε hε
theorem exists_words_near (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset Name) (y' : W.M.F), dist y y' ≤ ε ∧
    (Set.range y'.step).Finite ∧ ∀ t, PP.Word (stepsOn LeveledPartitionParty.Plus W.F I) Unit (y'.step t) := by
  obtain ⟨z, hd, fin, words⟩ := Metric.dense_iff.1 (Fil.dense_finite (𝒟 := {S | PP.Word W.steps Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) fun S _ => exists_word_near S) y ε hε
  have on : ∀ S ∈ fin.toFinset, ∃ I, PP.Word (stepsOn LeveledPartitionParty.Plus W.F I) Unit S := fun S hS => by
    obtain ⟨t, rfl⟩ := fin.mem_toFinset.1 hS
    exact exists_word_on (words t)
  choose! I hI using on
  refine ⟨fin.toFinset.biUnion I, z, (Metric.mem_ball'.1 hd).le, fin, fun t => ?_⟩
  have mem : z.step t ∈ fin.toFinset := fin.mem_toFinset.2 ⟨t, rfl⟩
  exact (hI _ mem).mono fun _ hU => .gen (stepsOn_mono (Finset.subset_biUnion_of_mem I mem) hU)
theorem LivesOn.off {I I' : Finset Name} {y : W.M.F} (h : LivesOn I y) (hd : Disjoint I' I) :
    LivesOff W I' y := by
  intro t ε hε
  obtain ⟨T, hT, near⟩ := exists_word_near (y.step t) hε
  obtain ⟨J, hJ⟩ := exists_word_on hT
  obtain ⟨σ, size, invol, fresh, fix⟩ := exists_swap I' (I ∪ J)
  obtain ⟨g, hg, -, move⟩ := exists_renaming_of_perm σ (fun n => congrArg (· + 2) (size n)) _ fix
  let γ : Ren := ⟨g, _, hg⟩
  have hy : γ • y = y := h γ _ hg (Finset.disjoint_union_right.2 ⟨hd.symm, fresh.symm.mono_left (by grind)⟩)
  have hJ' : Disjoint I' (J.image σ) := Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    refine Finset.disjoint_left.1 fresh (Finset.mem_image_of_mem σ hn) ?_
    rw [← Equiv.Perm.mul_apply, invol, Equiv.Perm.one_apply]
    grind
  refine ⟨(W.act.hom γ).app Unit T, (W.act.hom γ).word (fun U hU => .gen ?_) hJ, ?_⟩
  · exact ⟨_, hJ', app_mem_stepsOn (move J).1 (move J).2 hU⟩
  · rw [← hy, step_g]
    exact (FiniteLengthSystem.d1_app_le (W.act_length γ Unit) _ _).trans_lt near

end AbcFoundations.JetTheory
