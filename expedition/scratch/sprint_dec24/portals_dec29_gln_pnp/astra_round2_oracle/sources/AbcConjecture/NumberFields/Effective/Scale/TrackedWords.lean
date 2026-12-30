import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂ one_le_wordSize₂)

namespace Anchor
variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : Anchor K dep τ}

theorem tw_mono (ops : TrackOps) (hN : K.Nums) (hS : Shape K dep τ) {T : A.M.Sub Unit} {U : UniformFamilySubobject₂ A n (BlockVariableName dep)}
    {ϱ ϱ' : ℝ} {c c' : ℕ} (h : a.WordReducesWithinAuxPrime T U ϱ c) (hϱ : ϱ ≤ ϱ') (hc : c ≤ c') : a.WordReducesWithinAuxPrime T U ϱ' c' :=
  (ops a hN hS T T U U ϱ ϱ' c c' h).1 hϱ hc

theorem tw_eval_of_all (ops : TrackOps) (hN : K.Nums) (hS : Shape K dep τ) {α : Type} (f : α → A.M.Sub Unit)
    (U : α → UniformFamilySubobject₂ A n (BlockVariableName dep)) (ϱ : ℝ) (c : ℕ) (x : LatticeWord α) (hx : x.All fun i => a.WordReducesWithinAuxPrime (f i) (U i) ϱ c)
    (hc : wordSize₂ x * (c + 1) ≤ K.Q ^ 9) :
    a.WordReducesWithinAuxPrime (x.eval f) (fun P E => x.eval fun i => U i P E)
      (wordSize₂ x * ϱ + ((wordSize₂ x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (wordSize₂ x * (c + 1) - 1) := by
  induction x with
  | atom i => exact tw_mono ops hN hS hx (by simp [wordSize₂]) (by simp [wordSize₂])
  | sup x y ihx ihy =>
    have hw : wordSize₂ (LatticeWord.sup x y) = wordSize₂ x + wordSize₂ y := rfl
    have hpx : 0 < wordSize₂ x * (c + 1) := Nat.mul_pos (one_le_wordSize₂ x) c.succ_pos
    have hpy : 0 < wordSize₂ y * (c + 1) := Nat.mul_pos (one_le_wordSize₂ y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine tw_mono ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : wordSize₂ (LatticeWord.inf x y) = wordSize₂ x + wordSize₂ y := rfl
    have hpx : 0 < wordSize₂ x * (c + 1) := Nat.mul_pos (one_le_wordSize₂ x) c.succ_pos
    have hpy : 0 < wordSize₂ y * (c + 1) := Nat.mul_pos (one_le_wordSize₂ y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine tw_mono ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem d1_le_of_tw (kits : ScalePrerequisites) (hR : RungCombinatorics) (hF : FamOfMove) (ops : TrackOps) (hN : K.Nums)
    (hS : Shape K dep τ) {T T' : A.M.Sub Unit} {U : UniformFamilySubobject₂ A n (BlockVariableName dep)} {ϱ ϱ' : ℝ} {c c' : ℕ}
    (hT : a.WordReducesWithinAuxPrime T U ϱ c) (hT' : a.WordReducesWithinAuxPrime T' U ϱ' c') (hcc : c + c' ≤ K.Q ^ 9) :
    ValLat.d1 T T' ≤ 2 * (ϱ + ϱ' + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ ϱ' c c' hT).2 hT' hcc
  obtain ⟨-, -, B₁, hB₁, h₁⟩ := hsup
  obtain ⟨-, -, B₂, hB₂, h₂⟩ := hinf
  obtain ⟨B₃, hB₃, h₃⟩ :=
    (hF K hN a.F a.F a.zF 1 a.conf (fun α => (a.size α).2) (hR K dep τ hN hS).card.2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ := kits.var
  have hμ : 0 ≤ K.μ := hN.lost.1.trans hN.lost.2.1
  have hc9 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h100 := hN.nat_mul_pow_le (i := 9) (j := 60) (by norm_num)
    have h1 := hN.nat_one_le_pow 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPW, hPB⟩ : ∃ P ∈ K.S.W, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra hne
    push_neg at hne
    have hsub : K.S.W.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card fun P hP => hne P hP
    have hu₁ := Finset.card_union_le (B₁ ∪ B₂) B₃
    have hu₂ := Finset.card_union_le B₁ B₂
    have hcard : (K.S.W.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (by omega : K.S.W.card ≤ B₁.card + B₂.card + B₃.card)
    have hm := mul_le_mul_of_nonneg_right hc9 hμ
    linarith [hN.room]
  have hP₁ := h₁ P hPW fun h => hPB (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hP₂ := h₂ P hPW fun h => hPB (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  obtain ⟨E, hE⟩ := h₃ P hPW fun h => hPB (Finset.mem_union_right _ h)
  have hE' := hmono ((P : ℕ) ^ n) a.F E (10 * K.π) (90 * K.π) hE (by linarith [hN.prob.1])
  have hd₁ := hP₁.2 E hE'
  have hd₂ := hP₂.2 E hE'
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := ValLat.abs_val_sub_le (A.red P (T ⊔ T')) (U P E)
  have v₂ := ValLat.abs_val_sub_le (A.red P (T ⊓ T')) (U P E)
  have r₁ : ValLat.val (A.red P (T ⊔ T')) = ValLat.val (T ⊔ T') := A.reduction_length P _
  have r₂ : ValLat.val (A.red P (T ⊓ T')) = ValLat.val (T ⊓ T') := A.reduction_length P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  show ValLat.val (T ⊔ T') - ValLat.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end Anchor

theorem trackWordsOf : TrackWordsOf := by
  intro kits hR hF ops A d n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ ϱ' c c' hT hT' hcc =>
    Anchor.d1_le_of_tw kits hR hF ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine Anchor.tw_mono ops hN hS (Anchor.tw_eval_of_all ops hN hS f U ϱ c x hx hc) ?_ (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ wordSize₂ x := by exact_mod_cast one_le_wordSize₂ x
  nlinarith

end AbcNumberFields.E.Scale
