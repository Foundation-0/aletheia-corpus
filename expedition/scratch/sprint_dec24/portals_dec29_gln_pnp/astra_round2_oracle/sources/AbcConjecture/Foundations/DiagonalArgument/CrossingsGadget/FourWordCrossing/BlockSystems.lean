module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.FourWordCrossing.Basic

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FourWordCrossing

def ChannelJoins (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => sdOf v b = sdOf v' b
def Con {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', ChannelJoins ch v v' → d v e = d v' e

structure Sys (St E Kd Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → Kd → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace Sys
variable {St St' E Kd Y Bl Cd ι : Type} [Fintype E] [Fintype Bl] [Fintype Kd] (S : Sys St E Kd Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : WeightRing :=
  ∑ d : Fin 4 → E → F, ind (Con (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def FlagCountCondition₂ (Q : Kd → ℕ → Prop) (st : Bl → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def word [Fintype St] (i : ℕ) (Q : Kd → ℕ → Prop) (x : Bl → Fin 4 → Y → F) : WeightRing :=
  ∑ st : Bl → St, ind (S.FlagCountCondition₂ Q st) * ∏ b, S.term i (st b) (x b)
def blockMasks (st : Bl → St) (ch : Option Bool) (p : Bl × E) : F := S.mask (st p.1) ch p.2
def tb (i : ℕ) (v : Fin 4) (st : Bl → St) (x : Bl → Y → F) (d : Bl × E → F) : WeightRing :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma wt_msk_eq_sum (st : Bl → St) (ch) : wt (S.blockMasks st ch) = ∑ b, wt (S.mask (st b) ch) := by
  rw [wt, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => (card_filter ..).symm

lemma prod_term (i : ℕ) (st : Bl → St) (x : Bl → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → Bl × E → F, ind (Con (S.blockMasks st) d) * ∏ v, S.tb i v st (x · v) (d v) := by
  simp only [term, ← sum_pi_prod]
  refine Fintype.sum_equiv ⟨fun a v p => a p.1 v p.2, fun d b v e => d v (b, e), fun _ => rfl, fun _ => rfl⟩ _ _
    fun a => ?_
  rw [prod_mul_distrib, prod_ind, prod_comm]
  refine congrArg₂ _ (ind_congr ?_) rfl
  exact ⟨fun h ch p => h p.1 ch p.2, fun h b ch e => h ch (b, e)⟩

def code (enc : St → St') (dec : St' → St) : Sys St' E Kd Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

lemma word_code [Fintype St] [Fintype St'] {enc : St → St'} {dec : St' → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : Bl → Fin 4 → Y → F) : (S.code enc dec).word i Q x = S.word i Q x := by
  refine (Fintype.sum_of_injective (fun st b => enc (st b)) (fun a a' e => funext fun b => ?_) _ _
    (fun c hc => ?_) fun st => ?_).symm
  · rw [← h (a b), ← h (a' b)]; exact congrArg dec (congrFun e b)
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (c b)) ≠ c b := by
      by_contra hh
      exact hc ⟨fun b => dec (c b), funext fun b => by_contra fun k => hh ⟨b, k⟩⟩
    rw [prod_eq_zero (mem_univ b), mul_zero]
    simp [term, code, hb, mono_nil]
  · simp only [FlagCountCondition₂, term, code, h, if_true]

def τb (S : Sys (Cd → F) E Kd Y) (v : Fin 4) (y : Cd ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure Ready (S : Sys (Cd → F) E Kd Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, Calls V i (graph fun c => S.mask c ch)
  flag : Calls V i (graph S.flag)
  τ : ∀ v, Calls V i (S.τb v)

lemma exists_table [Fintype Cd] [Fintype Y] (S : Sys (Cd → F) E Kd Y) {a R : ℕ} (h1 : card Cd + card Kd ≤ a)
    (h2 : card Cd + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.Has i φ → S.Ready V i := by
  obtain ⟨φ, k1, k2⟩ := exists_menu (M := Option Bool ⊕ Unit ⊕ Fin 4) (by simp)
    (Sum.elim (fun ch => ⟨_, graph fun c => S.mask c ch⟩) (Sum.elim (fun _ => ⟨_, graph S.flag⟩) fun v => ⟨_, S.τb v⟩))
    (a := a) (R := R) (by
      rintro (m | m | m)
      · exact (Fintype.card_sum.trans_le (by omega) : card (Cd ⊕ E) ≤ a)
      · exact (Fintype.card_sum.trans_le h1 : card (Cd ⊕ Kd) ≤ a)
      · exact (by simpa using h2 : card (Cd ⊕ Y ⊕ E) ≤ a)) (by
      rintro (m | m | m) y
      · exact (congrArg abs (graph_snd _ y)).trans_le (by simp)
      · exact (congrArg abs (graph_snd _ y)).trans_le (by simp)
      · exact hR ..)
  exact ⟨φ, k1, fun V i h => ⟨fun ch => k2 V i h (.inl ch), k2 V i h (.inr (.inl ())),
    fun v => k2 V i h (.inr (.inr v))⟩⟩

section nets
variable [V : Val] {S : Sys (Cd → F) E Kd Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → Bl → Cd → F}

lemma plainNet_blockSystem_Al (hS : S.Ready V i) (hc : ∀ b k, Lit (cd · b k)) (Q : Kd → ℕ → Prop) :
    IsPlainNet (5000 * (card Kd + 1) * (card Bl + 1)) fun x => ind (S.FlagCountCondition₂ Q (cd x)) := by
  refine isPlainNet_mono (plainNet_block_table_bits hS.flag hc (isPlainNet_forall fun k : Kd => plainNet_pred_wt (a := fun x b => x (.inr (b, k)))
    (fun b => Lit.var _) (Q k))) ?_
  rw [Fintype.card_prod]
  nlinarith [Nat.zero_le (card Bl * card Kd)]

lemma plainNet_blockSystem_tb (hS : S.Ready V i) (hc : ∀ b k, Lit (cd · b k)) (v : Fin 4) {y : (ι → F) → Bl → Y → F}
    (hy : ∀ b k, Lit (y · b k)) {d : (ι → F) → Bl × E → F} (hd : ∀ p, Lit (d · p)) :
    IsPlainNet (card Bl) fun x => S.tb i v (cd x) (y x) (d x) :=
  isPlainNet_mono (isPlainNet_prod fun b => hS.τ v ι (fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k); exacts [hc _ _, hy _ _, hd _])) (by simp)

lemma plainNet_con_msk (hS : S.Ready V i) (hc : ∀ b k, Lit (cd · b k)) {d : (ι → F) → Fin 4 → Bl × E → F}
    (hd : ∀ v p, Lit (d · v p)) : IsPlainNet (3 * card Bl + 51 * card (Bl × E)) fun x => ind (Con (S.blockMasks (cd x)) (d x)) := by
  have := isPlainNet_forall fun ch : Option Bool => plainNet_block_table_bits (hS.mask ch) hc (isPlainNet_forall fun p : Bl × E =>
    isPlainNet_forall fun v : Fin 4 => isPlainNet_forall fun v' : Fin 4 => isPlainNet_one_ind (Lit.var (.inr p)) ((hd v p).ren Sum.inl)
      ((hd v' p).ren Sum.inl) fun m a b => m = 1 → ChannelJoins ch v v' → a = b)
  refine plainNet_congr (isPlainNet_mono this (by simp only [Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; omega))
    fun x => ind_congr ⟨fun h ch p v v' hm => h ch p hm v v', fun h ch p hm v v' => h ch p v v' hm⟩

lemma plainNet_blockSystem_word [Fintype Cd] (hS : S.Ready V i) (Q : Kd → ℕ → Prop) {y : (ι → F) → Bl → Fin 4 → Y → F}
    (hy : ∀ b v k, Lit (y · b v k)) : IsPlainNet (card (Bl × Cd) + 5000 * (card Kd + 2) * (card Bl + 1) + 55 * card (Bl × E))
      fun x => S.word i Q (y x) := by
  let A := (ι ⊕ Bl × Cd) ⊕ Fin 4 × Bl × E
  have h1 : IsPlainNet _ fun x : A → F => ind (Con (S.blockMasks fun b k => x (.inl (.inr (b, k)))) fun v p => x (.inr (v, p))) *
      ∏ v, S.tb i v (fun b k => x (.inl (.inr (b, k)))) (fun b => y (fun j => x (.inl (.inl j))) b v)
        fun p => x (.inr (v, p)) :=
    (plainNet_con_msk hS (fun _ _ => Lit.var _) fun _ _ => Lit.var _).mul (isPlainNet_prod fun v => plainNet_blockSystem_tb hS (fun _ _ => Lit.var _) v
      (fun b k => (hy b v k).ren fun j => (.inl (.inl j) : A)) fun _ => Lit.var _)
  have h2 := isPlainNet_sum ((plainNet_blockSystem_Al (ι := ι ⊕ Bl × Cd) (cd := fun x b k => x (.inr (b, k))) hS (fun _ _ => Lit.var _) Q).mul
    (isPlainNet_sum h1))
  refine plainNet_congr (isPlainNet_mono h2 ?_) fun x => ?_
  · rw [Fintype.card_prod (Fin 4)]
    simp only [Fintype.card_fin]
    nlinarith
  · simp only [word, prod_term, Sum.elim_inl, Sum.elim_inr]
    rw [← sum_curry]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_curry (A := Fin 4)]
end nets
end Sys
end FourWordCrossing
end
end AbcFoundations.Diagonal
