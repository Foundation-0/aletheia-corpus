import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.Scale.Lemmas
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.WordSizes

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂ one_le_wordSize₂)

namespace TemplateShape

private theorem length_le_sum_map {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := length_le_sum_map f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private def letters {α : Type} : LatticeWord α → List α
  | .atom a => [a]
  | .sup x y => letters x ++ letters y
  | .inf x y => letters x ++ letters y

private theorem length_letters {α : Type} (x : LatticeWord α) : (letters x).length = wordSize₂ x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp [letters, wordSize₂, ih, ih']
  | inf x y ih ih' => simp [letters, wordSize₂, ih, ih']

private theorem all_of_mem_letters {α : Type} (q : α → Prop) (x : LatticeWord α) :
    (∀ a ∈ letters x, q a) → x.All q := by
  induction x with
  | atom a => intro h; exact h a (by simp [letters])
  | sup x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [letters, ha]),
      ih' fun a ha => h a (by simp [letters, ha])⟩
  | inf x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [letters, ha]),
      ih' fun a ha => h a (by simp [letters, ha])⟩

end TemplateShape

open TemplateShape in
theorem templateShapeOf : TemplateShapeOf := by
  intro A T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have hmQ : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have hkQ : T.k ≤ K.Q := h.k.trans hmQ
  have hrules : T.rules.length ≤ m :=
    calc T.rules.length ≤ (T.rules.map fun r => wordSize₂ (r.K T.o)).sum :=
          length_le_sum_map _ _ fun r _ => one_le_wordSize₂ _
      _ ≤ T.k := h.wf.size
      _ ≤ m := h.k
  have hwords := (E.Scale.scalePrerequisites_holds.words T s m h).2.1
  set occ : List T.V := ((E.MachineQ.words T s).flatMap fun x => (letters x).map fun i => i.y.1) ++
    T.rules.map fun r => r.z with hocc
  have hlen : occ.length ≤ K.Q := by
    have h1 : ((E.MachineQ.words T s).flatMap fun x => (letters x).map fun i => i.y.1).length ≤
        35 * m ^ 3 := by
      rw [List.length_flatMap]
      calc ((E.MachineQ.words T s).map fun x => ((letters x).map fun i => i.y.1).length).sum
          = ((E.MachineQ.words T s).map wordSize₂).sum := by
            congr 1
            exact List.map_congr_left fun x _ => by rw [List.length_map, length_letters]
        _ ≤ 35 * m ^ 3 := hwords
    have h2 : m ≤ 65 * m ^ 3 := by
      calc m ≤ m * (m * m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hm)
        _ ≤ 65 * (m * (m * m)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 65 * m ^ 3 := by ring
    rw [hocc, List.length_append, List.length_map, hQ]
    omega
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, (hk.1.trans h.k).trans hmQ, fun r hr => ?_,
    occ, hlen, fun r hr => ?_, fun x hx => ?_⟩
  ·
    calc Fintype.card (AbcNumberFields.G.Blk T.dep) ≤ Fintype.card T.ι * T.n :=
          E.MachineQ.card_blk_le T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  · exact hrules.trans hmQ
  · have hrule := h.wf.rule r hr
    have hK := hrule.2.1
    unfold AbcNumberFields.Rule.K at hK
    rw [LatticeWord.all_sups] at hK
    have hc : (AbcNumberFields.Letter.c r.ω r.γ : AbcNumberFields.Letter T.ι T.V).IsBoundedAdmissibleLetter T.k := ((LatticeWord.all_atom _ _).1 hK.1).1
    have hS : (AbcNumberFields.Letter.t r.z r.T r.θ : AbcNumberFields.Letter T.ι T.V).IsBoundedAdmissibleLetter T.k := by
      have h1 := hrule.1
      unfold AbcNumberFields.Rule.S at h1
      exact (LatticeWord.all_atom _ _).1 h1
    simp only [AbcNumberFields.Letter.IsBoundedAdmissibleLetter] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have hplace := hrule.2.2 f hf
    have ht : (AbcNumberFields.Letter.t T.o {f.ϖ} (f.g + r.θ) : AbcNumberFields.Letter T.ι T.V).IsBoundedAdmissibleLetter T.k :=
      (E.MachineQ.ruleSize T h.wf r hr).2 f hf |>.2
    simp only [AbcNumberFields.Letter.IsBoundedAdmissibleLetter] at ht
    have hN : 0 < s.N := s.N_pos
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast hkQ
      linarith [hS.2.1, ht.2.2]
    refine ⟨hplace.1, mul_nonneg hplace.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N hplace.2
      _ ≤ K.Q := by rw [mul_one]; exact hg
  · exact List.mem_append_right _ (List.mem_map_of_mem hr)
  · refine all_of_mem_letters _ x fun i hi => List.mem_append_left _ ?_
    exact List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hi⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
