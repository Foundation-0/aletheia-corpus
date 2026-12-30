module

public import AbcConjecture.Foundations.Places.Degree
import AbcConjecture.Foundations.Places.Words.Closure
import AbcConjecture.Foundations.Places.Words.Induction
import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Arith
variable {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem top_mem_steps (A : Arith) : (⊤ : A.M.Sub Unit) ∈ A.steps := A.toLeveledPartitionPartyModel.top_mem_steps
theorem bot_mem_steps (A : Arith) : (⊥ : A.M.Sub Unit) ∈ A.steps := A.toLeveledPartitionPartyModel.bot_mem_steps
theorem word_step {U : A.M.Sub Unit} (h : U ∈ A.steps) : A.Word U := PP.Word.gen h
theorem word_bot : A.Word (⊥ : A.M.Sub ι) := PP.Word.bot ι
theorem word_top : A.Word (⊤ : A.M.Sub ι) := PP.Word.top ι
theorem word_inf {S S' : A.M.Sub ι} (h : A.Word S) (h' : A.Word S') : A.Word (S ⊓ S') := PP.Word.inf h h'
theorem word_sup {S S' : A.M.Sub ι} (h : A.Word S) (h' : A.Word S') : A.Word (S ⊔ S') := PP.Word.sup h h'
theorem word_map (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.Word S) : A.Word (S.map t : A.M.Sub κ) := PP.Word.map t h
theorem word_comap (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.Word S) : A.Word (S.comap t : A.M.Sub ι) :=
  PP.Word.comap t h
theorem word_ker (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Word S) : A.Word (ker t S) :=
  word_inf h (word_comap _ word_bot)
theorem word_osum_of_word {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.Word S) (h' : A.Word S') : A.Word (subDirectSum S S') :=
  PP.Word.oplus h h'
theorem word_pi {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.Word (S j)) :
    A.Word (PP.Sub.pi S : A.M.Sub (ι × J)) := PP.Word.pi h
theorem word_iInf {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.Word (S j)) : A.Word (⨅ j, S j) :=
  FiniteLengthSystem.word_sInf (Set.finite_range _) (Set.forall_mem_range.2 h)
theorem word_tensorDirectSum {U : ι → A.M.Sub Unit} (h : ∀ j, A.Word (U j)) : A.Word (HarderNarasimhan.directSumSub U) :=
  word_iInf fun j => word_comap _ (h j)
theorem word_act (g : GG Name) {S : A.M.Sub ι} (h : A.Word S) : A.Word ((A.act.hom g).app ι S) := h.act g

theorem word_induction {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.steps, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.Word S → A.Word S' →
      P ι S → P κ S' → P (ι ⊕ κ) (subDirectSum S S'))
    (hperm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.Word S → P ι S → P κ (perm e S))
    (himg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.Word S →
      Function.Injective g.mulVec → P ι S → P κ (img g S))
    (hcut : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.Word S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (sharp S))
    {S : A.M.Sub ι} (h : A.Word S) : P ι S := by
  have closed : CutClosed fun ι _ (S : A.M.Sub ι) => A.Word S ∧ P ι S :=
    { top := ⟨word_top, step ⊤ A.top_mem_steps⟩
      sum := fun h h' => ⟨word_osum_of_word h.1 h'.1, hsum _ _ h.1 h'.1 h.2 h'.2⟩
      perm := fun e _ h => ⟨word_map _ h.1, hperm e _ h.1 h.2⟩
      img := fun g _ hg h => ⟨word_map _ h.1, himg g _ h.1 hg h.2⟩
      flat := fun h => ⟨word_comap _ h.1, (hcut _ h.1 h.2).1⟩
      sharp := fun h => ⟨word_map _ h.1, (hcut _ h.1 h.2).2⟩ }
  exact (closed.of_word (fun U hU => ⟨word_step hU, step U hU⟩) h).2

variable {y z : A.M.F}
theorem Fin'.of_mem {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.Word S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.Fin' y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ word_top, e ▸ word_bot, hs _ e]
theorem Fin'.of_steps (hz : A.Fin' z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.Fin' y :=
  Fin'.of_mem hz.1 (Set.forall_mem_range.2 hz.2) h
theorem Fin'.zero : A.Fin' 0 :=
  Fin'.of_mem Set.finite_empty (by simp) fun a => by rw [Fil.zero_step]; split_ifs <;> simp
theorem Fin'.ind {S : A.M.Sub Unit} (h : A.Word S) : A.Fin' (Fil.ind S) :=
  Fin'.of_mem (Set.finite_singleton S) (by simpa using h) fun a => by rw [Fil.ind_step]; split_ifs <;> simp
theorem Fin'.smul (h : A.Fin' y) (ξ : ℝ≥0) : A.Fin' (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [HCone.zero_smul']; exact Fin'.zero
  · exact h.of_steps fun a => .inr (.inr ⟨_, (Fil.smul_step hξ y a).symm⟩)
theorem Fin'.addConst (h : A.Fin' y) (c : ℝ) : A.Fin' (y.addConst c) :=
  h.of_steps fun _ => .inr (.inr ⟨_, rfl⟩)
theorem Fin'.clip (h : A.Fin' y) (a : ℝ≥0) : A.Fin' (y.clip a) :=
  h.of_steps fun b => by rw [Fil.step_clip_eq_ite]; split_ifs <;> simp
theorem Fin'.round (h : A.Fin' y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.Fin' (y.round δ θ hδ) :=
  h.of_steps fun _ => .inr (.inr ⟨_, rfl⟩)
theorem Fin'.mv (h : A.Fin' y) (g : GG Name) : A.Fin' (A.toLeveledPartitionPartyModel.mv g y) :=
  ⟨(h.1.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => word_act g (h.2 a)⟩
theorem Fin'.box (h : A.Fin' y) (h' : A.Fin' z) : A.Fin' (y ⊞₂ z) :=
  ⟨Fil.finite_box h.1 h'.1, Fil.box_step_mem_of_finite (𝒟 := {S | A.Word S}) (fun _ => FiniteLengthSystem.word_sSup)
    (fun _ => FiniteLengthSystem.word_sInf) h.1 h'.1 h.2 h'.2⟩
theorem word_exists_on {S : A.M.Sub ι} (h : A.Word S) :
    ∀ᶠ I : Finset Name in atTop, PP.Word (stepsOn LeveledPartitionParty.Plus A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.mono_set hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
theorem Fin'.exists_on (h : A.Fin' y) :
    ∃ I : Finset Name, ∀ I' ⊇ I, ∀ a, PP.Word (stepsOn LeveledPartitionParty.Plus A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset Name in atTop, ∀ S ∈ Set.range y.step, PP.Word (stepsOn LeveledPartitionParty.Plus A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => word_exists_on (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩

variable (P : Nat.Primes)
theorem reduceFil_step (y : A.M.F) (a : ℝ) : (A.reduceFiltration P y).step a = A.red P (y.step a) := rfl
theorem reduceFil_smul (ξ : ℝ≥0) (y : A.M.F) : A.reduceFiltration P (ξ • y) = ξ • A.reduceFiltration P y := Fil.mapVal_smul _ _ _ ξ y
theorem reduceFil_addConst (y : A.M.F) (c : ℝ) : A.reduceFiltration P (y.addConst c) = (A.reduceFiltration P y).addConst c := rfl
theorem reduceFil_clip (y : A.M.F) (a : ℝ≥0) : A.reduceFiltration P (y.clip a) = (A.reduceFiltration P y).clip a :=
  Fil.mapVal_clip_comm _ _ _ a y
theorem reduceFil_round (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.reduceFiltration P (y.round δ θ hδ) = (A.reduceFiltration P y).round δ θ hδ := rfl
theorem reduceFil_move (g : GG Name) (y : A.M.F) : A.reduceFiltration P (A.toLeveledPartitionPartyModel.mv g y) = (A.res P).mv g (A.reduceFiltration P y) :=
  Fil.ext (funext fun a => A.red_act P g Unit (y.step a))
theorem redF_F_eq_res_F {x : LeveledPartitionParty Name} (h : x.Plus) : A.reduceFiltration P (A.F x) = (A.res P).F x :=
  Fil.ext (funext fun a => A.red_F P x a h)
theorem reduceFil_ind (S : A.M.Sub Unit) : A.reduceFiltration P (Fil.ind S) = Fil.ind (A.red P S) := Fil.mapVal_ind _ _ _ S
theorem reduceFil_law (y : A.M.F) : (A.reduceFiltration P y).law = y.law := Fil.law_mapVal _ _ _ y
theorem reduceFil_mean (y : A.M.F) : (A.reduceFiltration P y).mean = y.mean := Fil.mean_mapVal _ _ _ y
theorem norm_reduceFil (y : A.M.F) : nrm (A.reduceFiltration P y) = nrm y := (Fil.inner_le_mapVal _ _ _ y y).2
theorem lipschitz_reduceFil : LipschitzWith 1 (A.reduceFiltration P) := Fil.mapVal_lip _ (A.reduction_length P) (A.red_top_unit P)
theorem inner_le_inner_reduceFil (y z : A.M.F) : ip y z ≤ ip (A.reduceFiltration P y) (A.reduceFiltration P z) := (Fil.inner_le_mapVal _ _ _ y z).1
theorem isIntegerLabel_reduceFil {y : A.M.F} {R : ℕ} (h : HarderNarasimhan.IsIntegerLabel y R) : HarderNarasimhan.IsIntegerLabel (A.reduceFiltration P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.red_top_unit P),
    (congrArg (A.red P) h.2.2).trans (Fil.map_bot_of_val _ (A.reduction_length P))⟩

end Arith
end AbcFoundations
