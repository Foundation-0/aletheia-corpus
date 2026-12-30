import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (HatAt)
open AbcNumberFields.G (BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂ one_le_wordSize₂)

namespace TrackWords
variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : Anchor K dep τ}

theorem tw_mono (ops : TrackOps) (hN : K.Nums) (hS : Shape K dep τ) {T : A.M.Sub Unit}
    {U : UniformFamilySubobject K dep} {ϱ ϱ' : ℝ} {c c' : ℕ} (h : a.WordReducesWithin T U ϱ c) (hϱ : ϱ ≤ ϱ') (hc : c ≤ c') :
    a.WordReducesWithin T U ϱ' c' :=
  (ops a hN hS T T U U ϱ ϱ' c c' h).1 hϱ hc

theorem tw_eval_of_all (ops : TrackOps) (hN : K.Nums) (hS : Shape K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → UniformFamilySubobject K dep) (ϱ : ℝ) (c : ℕ) (x : LatticeWord α)
    (hx : x.All fun i => a.WordReducesWithin (f i) (U i) ϱ c) (hc : wordSize₂ x * (c + 1) ≤ K.Q ^ 9) :
    a.WordReducesWithin (x.eval f) (fun P E => x.eval fun i => U i P E)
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
    refine tw_mono ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : wordSize₂ (LatticeWord.inf x y) = wordSize₂ x + wordSize₂ y := rfl
    have hpx : 0 < wordSize₂ x * (c + 1) := Nat.mul_pos (one_le_wordSize₂ x) c.succ_pos
    have hpy : 0 < wordSize₂ y * (c + 1) := Nat.mul_pos (one_le_wordSize₂ y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine tw_mono ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem d1_le_of_tw (most : PairCountingLaws) (hR : RungCombinatorics) (box : BoxMoves) (ops : TrackOps)
    (hN : K.Nums) (hS : Shape K dep τ) {T T' : A.M.Sub Unit} {U : UniformFamilySubobject K dep} {ϱ ϱ' : ℝ}
    {c c' : ℕ} (hT : a.WordReducesWithin T U ϱ c) (hT' : a.WordReducesWithin T' U ϱ' c') (hcc : c + c' ≤ K.Q ^ 9) :
    ValLat.d1 T T' ≤ 2 * (ϱ + ϱ' + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ ϱ' c c' hT).2 hT' hcc
  obtain ⟨-, -, h₁⟩ := hsup
  obtain ⟨-, -, h₂⟩ := hinf
  have hfam : K.S.Fam a.F ((90 : ℕ) * K.π) :=
    ((box K hN).2 a.F a.zF a.conf (hR K dep τ hN hS).card.2.2).1 (fun α => (a.size α).2) 90
      (by norm_num)
  have hμ : 0 ≤ K.μ := (mul_nonneg (by positivity) hN.lost.1).trans hN.lost.2.1
  have hc9 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h9 : K.Q ^ 9 * 4 ≤ K.Q ^ 60 := by
      calc K.Q ^ 9 * 4 ≤ K.Q ^ 9 * K.Q ^ 51 :=
            Nat.mul_le_mul_left _ (le_trans (by have := hN.Q_ge; omega)
              (Nat.le_self_pow (by norm_num) _))
        _ = K.Q ^ 60 := by rw [← pow_add]
    have h1 : 1 ≤ K.Q ^ 9 := Nat.one_le_pow _ _ (by have := hN.Q_ge; omega)
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPW, hP₁, hP₂⟩ := (most K.S).exist ((most K.S).and h₁ h₂) (by
    have hm := mul_le_mul_of_nonneg_right hc9 hμ
    push_cast at hm ⊢
    linarith [hN.room])
  obtain ⟨E, hE⟩ := hfam P hPW
  have hE' : HatAt ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  have hd₁ := hP₁ E hE'
  have hd₂ := hP₂ E hE'
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := ValLat.abs_val_sub_le (A.red P (T ⊔ T')) (U P E)
  have v₂ := ValLat.abs_val_sub_le (A.red P (T ⊓ T')) (U P E)
  have r₁ : ValLat.val (A.red P (T ⊔ T')) = ValLat.val (T ⊔ T') := A.reduction_length P _
  have r₂ : ValLat.val (A.red P (T ⊓ T')) = ValLat.val (T ⊓ T') := A.reduction_length P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  change ValLat.val (T ⊔ T') - ValLat.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end TrackWords

theorem trackWordsOf : TrackWordsOf := by
  intro most hR box ops A n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ ϱ' c c' hT hT' hcc =>
    TrackWords.d1_le_of_tw most hR box ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine TrackWords.tw_mono ops hN hS (TrackWords.tw_eval_of_all ops hN hS f U ϱ c x hx hc) ?_
    (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ wordSize₂ x := by exact_mod_cast one_le_wordSize₂ x
  nlinarith

end AbcNumberFields.DegreeFree.Layer.Bounded
