import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.WordSizes

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂ one_le_wordSize₂)

theorem length_le_sum_map {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := length_le_sum_map f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem templateShapeOf : TemplateShapeOf := by
  intro _ A d T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have hmQ : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have hkQ : T.k ≤ K.Q := h.k.trans hmQ
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, fun r hr => ?_⟩
  ·
    calc Fintype.card (AbcNumberFields.G.Blk T.dep) ≤ Fintype.card T.ι * T.n :=
          MachineQ.card_blk_le T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  ·
    calc T.rules.length ≤ (T.rules.map fun r => wordSize₂ (r.K T.o)).sum :=
          length_le_sum_map _ _ fun r _ => one_le_wordSize₂ _
      _ ≤ T.k := h.wf.size
      _ ≤ K.Q := hkQ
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
      (MachineQ.ruleSize T h.wf r hr).2 f hf |>.2
    simp only [AbcNumberFields.Letter.IsBoundedAdmissibleLetter] at ht
    have hN : 0 < s.N := s.N_pos
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast hkQ
      linarith [hS.2.1, ht.2.2]
    refine ⟨hplace.1, mul_nonneg hplace.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N hplace.2
      _ ≤ K.Q := by rw [mul_one]; exact hg

end AbcNumberFields.E.Scale
