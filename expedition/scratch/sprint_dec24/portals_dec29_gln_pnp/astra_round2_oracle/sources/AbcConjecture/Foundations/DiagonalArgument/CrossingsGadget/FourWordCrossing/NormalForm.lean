module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.FourWordCrossing.RingOfNets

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
variable {n J z : ℕ}

def nf (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev Fld (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def wireLength (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma exists_short {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => pad n ((nf l).symm y), fun a => nf l fun r => a (r.castLE h), fun y => ?_,
    fun y r hr => dif_neg hr, fun a ha => funext fun r => ?_⟩
  · simp [pad]
  · by_cases hr : r < l
    · simp [pad, hr]
    · simp [pad, hr, ha r hr]

def goodMask (n p : ℕ) (ch : Option Bool) (e : Fld n) : F := ind (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < wireLength n p b)
def failMask (n : ℕ) (ch : Option Bool) (e : Fld n) : F := ind (ch = none ∧ ∃ k, e.1 = .inr k)

lemma wt_goodMask (p : ℕ) (b : Bool) : wt (goodMask n p (some b)) ≤ wireLength n p b := by
  refine (card_le_card_of_injOn (t := range (wireLength n p b)) (fun e => e.2.1) (fun e he => ?_)
    fun e he e' he' k => ?_).trans_eq (card_range _)
  · obtain ⟨_, ⟨⟩, -, k⟩ := (@ind_eq_one Val.nil _).1 (mem_filter.1 he).2
    exact mem_range.2 k
  · obtain ⟨_, ⟨⟩, k1, -⟩ := (@ind_eq_one Val.nil _).1 (mem_filter.1 he).2
    obtain ⟨_, ⟨⟩, k2, -⟩ := (@ind_eq_one Val.nil _).1 (mem_filter.1 he').2
    exact Prod.ext (k1.trans k2.symm) (Fin.ext k)
lemma wt_goodMask_none (p : ℕ) : wt (goodMask n p none) = 0 := by simp [wt, goodMask]
lemma wt_failMask (b : Bool) : wt (failMask n (some b)) = 0 := by simp [wt, failMask]
lemma wt_failMask_none : wt (failMask n none) ≤ 4 * n := by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 4 × Fin n))) (fun e => (e.1.elim (fun _ => 0) id, e.2))
    (fun e he => mem_univ _) fun e he e' he' k => ?_).trans_eq (by simp)
  obtain ⟨-, a, k1⟩ := (@ind_eq_one Val.nil _).1 (mem_filter.1 he).2
  obtain ⟨-, b, k2⟩ := (@ind_eq_one Val.nil _).1 (mem_filter.1 he').2
  simp only [k1, k2, Sum.elim_inr, id, Prod.mk.injEq] at k
  exact Prod.ext (by rw [k1, k2, k.1]) k.2

lemma good_fields {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : IsSignTensorNetworkContractionWire (Leg := fun _ => X) side ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (Fld n → F) → SignType, ∀ x, (t x : WeightRing) =
      ∑ d : Fin 4 → Fld n → F, ind (Con (goodMask n p) d) * ∏ v, (T v (x v) (d v) : WeightRing) := by
  obtain ⟨A, h1, h2⟩ := h
  generalize hl : (![p, p, n - p, n - p] : Fin 4 → ℕ) = ld at A h1 h2
  have hld : ∀ s, ld s = wireLength n p (rb s) := fun s => by subst hl; fin_cases s <;> rfl
  choose enc dec e1 e2 e3 using fun s => exists_short (n := n) (l := ld s) (by
    rw [hld]; cases rb s <;> simp [wireLength, hp])
  let dead : Fld n → Prop := fun e => ∀ b, e.1 = .inl b → ¬ e.2 < wireLength n p b
  let H : ((s : Fin 4) → Fin (2 ^ ld s)) → Fin 4 → Fin n → F := fun y s => enc s (y s)
  refine ⟨fun v x d => if ∀ e, dead e → d e = 0 then A v x fun s => dec s fun r => d (.inl (rb s), r) else 0,
    fun x => ?_⟩
  rw [show (t x : WeightRing) = ∑ y : (s : Fin 4) → Fin (2 ^ ld s), ∏ v, (A v (x v) y : WeightRing) by
    rw [h2]; push_cast; congr!]
  refine Fintype.sum_of_injective (fun y v e => e.1.elim (fun b => H y (sdOf v b) e.2) fun _ => 0)
    (fun y y' k => funext fun s => ?_) _ _ (fun d hd => ?_) fun y => ?_
  · have : H y s = H y' s := funext fun r => by
      simpa only [Sum.elim_inl, sdOf_rv_rb] using congrFun₂ k (rv s) (.inl (rb s), r)
    rw [← e1 s (y s), ← e1 s (y' s)]
    exact congrArg (dec s) this
  · by_contra hne
    have hc := ind_ne (left_ne_zero_of_mul hne)
    have hz : ∀ v e, dead e → d v e = 0 := fun v => by
      by_contra k
      exact prod_ne_zero_iff.1 (right_ne_zero_of_mul hne) v (mem_univ _) (by beta_reduce; rw [if_neg k]; rfl)
    refine hd ⟨fun s => dec s fun r => d (rv s) (.inl (rb s), r), funext₂ fun v e => ?_⟩
    rcases e with ⟨b | k, r⟩
    swap
    · exact (hz v _ (by rintro _ ⟨⟩)).symm
    have k : ∀ s, H (fun s => dec s fun r => d (rv s) (.inl (rb s), r)) s = fun r => d (rv s) (.inl (rb s), r) :=
      fun s => e3 s _ fun r hr => hz _ _ (by rintro _ ⟨⟩; rwa [← hld])
    simp only [Sum.elim_inl, k, rb_sdOf]
    by_cases hr : r < wireLength n p b
    · refine hc (some b) _ (ind_pos ⟨b, rfl, rfl, hr⟩) _ _ ?_
      have := sdOf_rv_rb (sdOf v b)
      rwa [rb_sdOf] at this
    · rw [hz _ _ (by rintro _ ⟨⟩; exact hr), hz _ _ (by rintro _ ⟨⟩; exact hr)]
  · rw [ind_pos, one_mul]
    · refine prod_congr rfl fun v _ => ?_
      beta_reduce
      rw [if_pos, h1 v (x v) y fun s => dec s fun r => H y (sdOf v (rb s)) r]
      · rfl
      · intro s hs
        rw [(by decide : ∀ v s, (∃ b, side s b = v) → sdOf v (rb s) = s) v s hs]
        exact (e1 ..).symm
      · rintro ⟨b | k, r⟩ hd
        exacts [e2 _ _ r (by rw [hld, rb_sdOf]; exact hd b rfl), rfl]
    · rintro ch ⟨a, r⟩ hm v v' hl
      obtain ⟨b, rfl, rfl, -⟩ := (@ind_eq_one Val.nil _).1 hm
      exact congrArg (H y · r) hl

def failTable (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : Fld n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma fail_fields (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → Fld n → F, ind (Con (failMask n) d) * ∏ v, mono i (failTable f v (x v) (d v)) = mono i (f x) := by
  rw [Fintype.sum_eq_single (fun _ e => e.1.elim (fun _ => 0) fun k => x k e.2) fun d hd => ?_]
  · rw [ind_pos, one_mul]
    · simp [failTable, Fin.prod_univ_four, mono_zero]
    · exact fun _ _ _ _ _ _ => rfl
  · by_contra hne
    have hc := ind_ne (left_ne_zero_of_mul hne)
    have hz := fun v => prod_ne_zero_iff.1 (right_ne_zero_of_mul hne) v (mem_univ _)
    simp only [failTable, mono_ite] at hz
    refine hd (funext₂ fun v e => ?_)
    rcases e with ⟨b | k, r⟩
    · exact (ind_ne (left_ne_zero_of_mul (hz v))).1 b r
    · exact (hc none _ (ind_pos ⟨rfl, k, rfl⟩) v k trivial).trans ((ind_ne (left_ne_zero_of_mul (hz k))).2 r)

def flagOf (st : BlockWordState J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => ind (∃ a, st = .inr (some (c, a)))) fun b => cond b (ind (∃ j, st = .inl j)) (ind (st = .inr none))
def flagCountCondition (κ : ℕ) (s : UseState) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma flagCountCondition_iff {Bl : Type} [Fintype Bl] (κ : ℕ) (s : UseState) (st : Bl → BlockWordState J z) :
    (∀ k, flagCountCondition κ s k (wt fun b => flagOf (st b) k)) ↔ Allowed κ s st := by
  have h1 : ∀ c, (wt fun b => flagOf (st b) (.inl c)) = nd st c := fun c => by
    simp only [wt, nd, flagOf, Sum.elim_inl, @ind_eq_one Val.nil]
  have h2 : (wt fun b => flagOf (st b) (.inr false)) = 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [wt, flagOf, @ind_eq_one Val.nil]
  have h3 : (wt fun b => flagOf (st b) (.inr true)) = 0 ↔ ∀ b j, st b ≠ .inl j := by
    simp [wt, flagOf, @ind_eq_one Val.nil]
  rcases s with _ | _ | _ <;>
    simp only [flagCountCondition, Allowed, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, h1, Option.elim, cond, Sum.elim_inl,
      Sum.elim_inr, h2, h3] <;> simp <;> tauto

lemma card_fail {Bl : Type} [Fintype Bl] {κ : ℕ} {st : Bl → BlockWordState J z} (h : Allowed κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (card_le_card (t := univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
    univ.filter fun b => ∃ k, st b = .inr (some (1, k))) fun b hb => ?_).trans
    ((card_union_le _ _).trans (by unfold nd at h3 h4; omega))
  have h5 : ¬ ∃ k, st b = .inr (some (2, k)) := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 h2) (mem_univ b)
  have h6 := h1 b
  simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
  rcases e : st b with j | _ | ⟨c, k⟩
  · simp [e] at hb
  · exact absurd e h6
  · fin_cases c <;> simp_all

theorem exists_sys {B : Blk (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, IsSignTensorNetworkContractionWire (Leg := fun _ => Fin (2 ^ n)) side ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : Sys (BlockWordState J z) (Fld n) (Fin 3 ⊕ Bool) (Fin n), S.flag = flagOf ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => nf n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hw using hG
  choose T hT using fun j => good_fields (hp j) (hw j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o x =>
    o.elim (if I fun v => nf n (x v) then (1, 0) else (0, 0)) fun d => B.digit lo hi d.1 d.2 fun v => nf n (x v)
  have hf : ∀ o x, |(f o x).2| ≤ R := by
    rintro (_ | ⟨c, k⟩) x
    · simp only [f, Option.elim]
      split_ifs <;> simp
    · have := k.2
      fin_cases c <;> simp [f, Blk.digit, abs_le] <;> omega
  refine ⟨⟨Sum.elim (fun j => goodMask n (p j)) fun _ => failMask n, flagOf, fun v => Sum.elim
    (fun j x d => (T j v (nf n x) d, if v = 0 then -B.h j else 0)) fun o => failTable (f o) v⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rintro i (j | o) x
    · simp only [Sys.term, Blk.term, Sum.elim_inl, hT, sum_mul, mul_assoc]
      refine sum_congr rfl fun d _ => congrArg _ ?_
      simp only [mono_eq i (T ..), prod_mul_distrib]
      simp [Fin.prod_univ_four, mono_zero]
    · refine (fail_fields i (f o) x).trans ?_
      rcases o with _ | d
      · exact (mono_ite ..).trans (by rw [mono_zero]; exact mul_one _)
      · rfl
  · rintro (j | o)
    · have := hp j
      exact (add_le_add (wt_goodMask _ false) (wt_goodMask _ true)).trans (by simp only [wireLength, cond]; omega)
    · simp [wt_failMask]
  · rintro (j | o)
    · exact (wt_goodMask_none _).le
    · exact wt_failMask_none
  · rintro v (j | o) x d
    · have := hB.1 j
      simp only [Sum.elim_inl]
      split_ifs
      · rw [abs_le]; omega
      · simp
    · simp only [Sum.elim_inr, failTable]
      split_ifs
      exacts [hf _ _, by simp, by simp]

end FourWordCrossing
end
end AbcFoundations.Diagonal
