module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Balancing.LabelMap
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Balancing.FunctionsOnGoodInputs
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Balancing.ControlSizes

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.nil

namespace WindowBalancing
variable {𝓛 : CellLayout} {Lg Tg Tw ι κ : Type}

def optionNameCode (z : Option 𝓛.SlotSourceLabel) : Option 𝓛.LayoutTagIndex → F := z.elim 0 fun n k => k.elim 1 (𝓛.code n)
def optionCellCode (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (vn 𝓛.b c)

lemma code_inj : (𝓛.code).Injective := fun _ _ h => Prod.ext (funext fun k => congrFun h (.inl k))
  (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma optionNameCode_injective : (optionNameCode (𝓛 := 𝓛)).Injective := by
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (code_inj (funext fun k => congrFun h (some k)))

def wordCode (ν : Lg ≃ In 𝓛) : Option Lg ↪ (Bool ⊕ 𝓛.LayoutTagIndex → F) where
  toFun o k := k.elim (fun b => cond b (optionNameCode (o.map fun o => inN (ν o)) none) (strand ν o))
    fun k => optionNameCode (o.map fun o => inN (ν o)) (some k)
  inj' o o' h := Option.map_injective (inN_injective.comp ν.injective) (optionNameCode_injective (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma wordCode_none (ν : Lg ≃ In 𝓛) : wordCode ν none = 0 := by
  funext k; rcases k with (_ | _) | k
  exacts [ind_neg (by simp), rfl, rfl]

lemma tagCode [Fintype Tg] [Fintype Tw] (h : card Tg ≤ 2 ^ card Tw) :
    ∃ cw : Option Tg ↪ (Option Tw → F), cw none = 0 ∧ ∀ t, cw (some t) none = 1 := by
  obtain ⟨e⟩ : Nonempty (Tg ↪ (Tw → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨fun o => o.elim 0 fun t k => k.elim 1 (e t), ?_⟩, rfl, fun _ => rfl⟩
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (e.injective (funext fun k => congrFun h (some k)))

def slotKey {Tc : Type} (cL : Option Lg → Tc → F) (cw : Option Tg → Tw → F) (z : Option (Lg ⊕ Tg × Bool)) :
    Tc ⊕ Tw ⊕ Unit → F :=
  Sum.elim (cL (z.bind Sum.getLeft?)) (Sum.elim (cw ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    ind ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma slotKey_inj {Tc : Type} (cL : Option Lg ↪ (Tc → F)) (cw : Option Tg ↪ (Tw → F)) :
    (slotKey cL cw).Injective := fun z z' h => by
  have h1 := cL.injective (funext fun k => congrFun h (.inl k))
  have h2 := cw.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  simp only [slotKey, Sum.elim_inr, eq_ind, ind_eq_one] at h3
  rcases z with _ | o | ⟨t, _ | _⟩ <;> rcases z' with _ | o' | ⟨t', _ | _⟩ <;> simp_all

def tagOccurrence (tg : 𝓛.WindowIndex₃ → 𝓛.Sl → Option (Lg ⊕ Tg × Bool)) (i : Pos 𝓛) : Option Tg :=
  (nth (fun s : 𝓛.WindowIndex₃ × 𝓛.Sl => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma isTagOccurrence_tagOccurrence [Fintype Tg] {ls : 𝓛.WindowIndex₃ → 𝓛.Ls → F} {tg : 𝓛.WindowIndex₃ → 𝓛.Sl → Option (Lg ⊕ Tg × Bool)}
    {E : (𝓛.WindowVariable → F) → WeightRing} {v : (Lg → BitWord (𝓛.l + 1)) → WeightRing} (hw : IsValidWindowSystem E ls tg v)
    (h : #{s : 𝓛.WindowIndex₃ × 𝓛.Sl | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.Rt * 2 ^ 𝓛.T) :
    IsTagOccurrence tg (tagOccurrence tg) := by
  let S := fun s : 𝓛.WindowIndex₃ × 𝓛.Sl => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true
  have k : ∀ i t, tagOccurrence tg i = some t ↔
      ∃ s : 𝓛.WindowIndex₃ × 𝓛.Sl, tg s.1 s.2 = some (.inr (t, true)) ∧ rk S s = Fintype.equivFin _ i := fun i t => by
    simp only [tagOccurrence, Option.bind_eq_some_iff (f := fun s : 𝓛.WindowIndex₃ × 𝓛.Sl => Option.map _ _), nth_eq]
    refine exists_congr fun s => ?_
    rcases tg s.1 s.2 with _ | o | ⟨t', _ | _⟩ <;> simp [S, and_comm]
  refine ⟨fun i i' t a a' => ?_, fun t => ⟨fun ⟨i, a⟩ => let ⟨s, b, _⟩ := (k i t).1 a; ⟨_, _, b⟩, fun ⟨j, s, a⟩ => ?_⟩⟩
  · obtain ⟨s, b, c⟩ := (k i t).1 a
    obtain ⟨s', b', c'⟩ := (k i' t).1 a'
    obtain rfl : s = s' := Prod.ext (slot_uniq hw b b').1 (slot_uniq hw b b').2
    exact (Fintype.equivFin _).injective (Fin.ext (c.symm.trans c'))
  · have : rk S (j, s) < card (Pos 𝓛) := by
      refine (rk_lt (by simp [S, a])).trans_le ((card_le_card fun p => ?_).trans (h.trans_eq (by simp [mul_comm])))
      simp only [mem_filter, mem_univ, true_and, S]
      rcases tg p.1 p.2 with _ | o | t' <;> simp
    exact ⟨(Fintype.equivFin _).symm ⟨_, this⟩, (k _ t).2 ⟨(j, s), a, by simp⟩⟩

variable [Fintype Tg] [Fintype Tw] {ν : Lg ≃ In 𝓛} {cw : Option Tg ↪ (Option Tw → F)} {Gd : (ι → F) → Prop}
  {ls : (ι → F) → 𝓛.WindowIndex₃ → 𝓛.Ls → F} {tg : (ι → F) → 𝓛.WindowIndex₃ → 𝓛.Sl → Option (Lg ⊕ Tg × Bool)}
  {E : (𝓛.WindowVariable → F) → WeightRing} {v : (ι → F) → (Lg → BitWord (𝓛.l + 1)) → WeightRing} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {occ : (ι → F) → Pos 𝓛 → Option Tg}

lemma tagOccurrence_codes_compaction (h : FnOn Gd s a) (c0 : cw none = 0) (rk : 𝓛.WindowIndex₃ × 𝓛.Sl → (Bool ⊕ 𝓛.LayoutTagIndex) ⊕ Option Tw ⊕ Unit → κ)
    (hk : ∀ x, Gd x → ∀ p k, a x (rk p k) = slotKey (wordCode ν) cw (tg x p.1 p.2) k)
    (h1 : card (𝓛.WindowIndex₃ × 𝓛.Sl) + card (Pos 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card Tw + σ + 10 ^ 5 ≤ q) :
    FnOn Gd (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (Pos 𝓛)) × Option Tw =>
      cw (tagOccurrence (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  refine (h.extFn (Fn.pack (J := 𝓛.WindowIndex₃ × 𝓛.Sl) (h1.trans h2) (fun p => rk p (.inr (.inr ())))
    fun p (k : Option Tw) => rk p (.inr (.inl k)))
    fun x hx => funext fun p => ?_).le ?_ fun _ _ => rfl
  · simp only [hk x hx, slotKey, Sum.elim_inr, Sum.elim_inl, ind_eq_one', pack_nth, tagOccurrence, Equiv.apply_symm_apply]
    cases nth (J := 𝓛.WindowIndex₃ × 𝓛.Sl) _ p.1.1 <;> simp [c0]
  · calc _ ≤ s + q * N * q * q ^ 2 := by rw [Fintype.card_option]; gcongr <;> omega
      _ = _ := by ring

variable (hw : ∀ x, Gd x → IsValidWindowSystem E (ls x) (tg x) (v x)) (ho : ∀ x, Gd x → IsTagOccurrence (tg x) (occ x))
  (c0 : cw none = 0) (c1 : ∀ t, cw (some t) none = 1) (ro : Pos 𝓛 → Option Tw → κ)
  (hr : ∀ x, Gd x → ∀ i k, a x (ro i k) = cw (occ x i) k)
include hw ho c0 c1 hr

lemma src_layer (h : FnOn Gd s a) (k₀ : κ)
    (rk : 𝓛.WindowIndex₃ × 𝓛.Sl → (Bool ⊕ 𝓛.LayoutTagIndex) ⊕ Option Tw ⊕ Unit → κ)
    (hk : ∀ x, Gd x → ∀ p k, a x (rk p k) = slotKey (wordCode ν) cw (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.WindowIndex₃ × 𝓛.Sl) + card (Pos 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card Tw + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : FnOn Gd (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.WindowIndex₃ × 𝓛.Sl) × Option 𝓛.LayoutTagIndex =>
      optionNameCode ((windowPlan ν (occ x) (ls x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.look (D := 𝓛.WindowIndex₃ × 𝓛.Sl ⊕ Pos 𝓛 × Bool) (fun y p k => y (rk p k))
    (fun y => Sum.elim (fun p => Sum.elim (fun k => y (rk p (.inl k))) 0) fun i =>
      Sum.elim 0 (Sum.elim (fun k => y (ro i.1 k)) fun _ => y (ro i.1 none) * ind (i.2 = true)))
    (fun y => Sum.elim (fun p k => y (rk p (.inl (k.elim (.inl true) .inr)))) fun i k =>
      y (ro i.1 none) * optionNameCode (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun _ _ => .var _) ?_ ?_ (slotKey_inj (wordCode ν) cw) (fun x z => optionNameCode (z.bind (nameOf ν (occ x))))
    (fun x p => tg x p.1 p.2) (fun x => Sum.elim (fun p => ((tg x p.1 p.2).bind Sum.getLeft?).map .inl)
      fun i => (occ x i.1).map fun t => .inr (t, i.2))
    (fun x hx p => funext (hk x hx p)) (fun x hx => ?_) (fun x hx p => ?_) (by simp at h1 ⊢; omega) h2
    (by simp; omega) h4 (by omega)
  · rintro (p | i) (k | k | k)
    exacts [.var _, .const _, .const _, .const _, .var _, (Lit.var _).map (· * _)]
  · rintro (p | i) k
    exacts [.var _, (Lit.var _).map (· * _)]
  · rintro (p | ⟨i, b⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, hk x hx, hr x hx, slotKey]
    · rcases (tg x p.1 p.2).bind Sum.getLeft? with _ | o
      · refine ⟨funext ?_, funext fun k => congrFun (wordCode_none ν) _⟩
        rintro (k | k | k) <;> simp [c0]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c0]
        · rw [Option.map_some, Option.bind_some, nameOf_inl (ho x hx)]; cases k <;> rfl
    · rcases e : occ x i with _ | t
      · refine ⟨funext ?_, funext fun k => by simp [c0, optionNameCode]⟩
        rintro (k | k | k) <;> simp [c0, wordCode_none]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c1, wordCode_none]
        · rw [Option.map_some, Option.bind_some, nameOf_inr (ho x hx) e, c1, one_mul]
  · rcases e : tg x p.1 p.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl p, by simp [e]⟩
    · exact ⟨.inl p, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (used_iff (ho x hx) (hw x hx) t b).2 ⟨_, _, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩

lemma cell_layer (h : FnOn Gd s a) (k₀ : κ) (rs : 𝓛.WindowIndex₃ × 𝓛.Sl → Option 𝓛.LayoutTagIndex → κ)
    (hs : ∀ x, Gd x → ∀ p k, a x (rs p k) = optionNameCode ((windowPlan ν (occ x) (ls x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.SlotSourceLabel + card (𝓛.WindowIndex₃ × 𝓛.Sl) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : FnOn Gd (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.SlotSourceLabel × Option (Fin 𝓛.b) =>
      optionCellCode ((windowPlan ν (occ x) (ls x) (tg x)).cellOf p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.look (D := Option (𝓛.WindowIndex₃ × 𝓛.Sl)) (σ := σ) (N := N) (q := q)
    (fun y (n : 𝓛.SlotSourceLabel) k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (ro (n.1, r.1) none)) fun _ => 1) *
      optionNameCode (some n) k)
    (fun y d => d.elim 0 fun p k => y (rs p k)) (fun y d => d.elim 0 fun p k => y (rs p none) * optionCellCode (some p.1.2.1) k)
    ?_ ?_ ?_ optionNameCode_injective (fun x z => optionCellCode (z.bind (windowPlan ν (occ x) (ls x) (tg x)).cellOf))
    (fun x n => (item ν (occ x) n).map fun _ => n)
    (fun x d => d.bind fun p => (windowPlan ν (occ x) (ls x) (tg x)).src p.1 p.2)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx n => ?_) (by rw [Fintype.card_option]; omega) h2
    (by simp; omega) h4 (by omega)).le le_rfl fun x hx => congrArg _ (funext fun p => ?_)
  · rintro ⟨g, w | r | c⟩ k
    exacts [.const _, (Lit.var _).map (· * _), .const _]
  · rintro (_ | p) k
    exacts [.const _, .var _]
  · rintro (_ | p) k
    exacts [.const _, (Lit.var _).map (· * _)]
  · rintro ⟨g, w | r | c⟩ <;> funext k <;> simp only [item, Sum.elim_inl, Sum.elim_inr, hr x hx]
    · simp
    · cases occ x (g, r.1) <;> simp [c0, c1, optionNameCode]
    · simp
  · rintro (_ | p)
    · exact ⟨rfl, rfl⟩
    refine ⟨funext (hs x hx p), funext fun k => ?_⟩
    simp only [Option.elim_some, Option.bind_some, hs x hx]
    rcases e : (windowPlan ν (occ x) (ls x) (tg x)).src p.1 p.2 with _ | n
    · simp [optionNameCode, optionCellCode]
    · simp [optionNameCode, cellOf_src (ho x hx) (hw x hx) e]
  · rcases e : item ν (occ x) n with _ | z
    · exact ⟨none, rfl⟩
    · obtain ⟨j, t, b⟩ := exists_tag_eq_of_item_eq_some (ho x hx) (hw x hx) e
      exact ⟨some (j, t), (src_eq (ho x hx)).2 ⟨z, b, e⟩⟩
  · rcases e : item ν (occ x) p.1 with _ | z
    · rw [(cellOf_none (ho x hx) (hw x hx)).2 e]; rfl
    · rfl

omit ho ro hr in
theorem control (hF : Fn s fun x => windowControl (wordCode ν) cw (ls x) (tg x))
    (hc : ∀ x, Gd x → #{p : 𝓛.WindowIndex₃ × 𝓛.Sl | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.Rt * 2 ^ 𝓛.T)
    (h1 : Vol 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card Tw + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    FnOn Gd (s + N * q ^ 100) fun x (y : Bits 𝓛.T × Option _) =>
      y.2.elim 1 ((windowPlan ν (tagOccurrence (tg x)) (ls x) (tg x)).raw y.1) := by
  have ho := fun x hx => isTagOccurrence_tagOccurrence (hw x hx) (hc x hx)
  have n1 := h1.slots
  have n2 := h1.names
  have g0 := (hF.on (Gd := Gd)).extFn (g := fun _ (_ : Unit) => 1) (Fn.fn_junta Empty.elim fun _ => 1) fun _ _ => rfl
  have g1 := tagOccurrence_codes_compaction (tg := tg) (ν := ν) (N := 3 * N) (q := q) g0 c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have g2 := src_layer (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) g1 (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have g3 := cell_layer (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) g2 (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (g3.proj fun y : Bits 𝓛.T × Option _ => y.2.elim (.inl (.inl (.inl (.inr ())))) (Sum.elim
    (fun k => k.2.elim (fun i => .inl (.inl (.inl (.inl ((y.1, k.1), .inl i)))))
      fun i => .inl (.inr (((y.1, k.1), i.1), i.2))) fun k => .inr ((y.1, k.1), k.2))).le
    (h1.total (by omega)) fun x _ => funext ?_
  rintro ⟨g, _ | ⟨j, i | ⟨i, k⟩⟩ | ⟨n, k⟩⟩
  · rfl
  · rfl
  · simp only [SlotAssignment.raw, optionNameCode, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    cases SlotAssignment.src _ _ _ <;> rfl
  · simp only [SlotAssignment.raw, optionCellCode, Option.elim_some, Sum.elim_inr]
    cases SlotAssignment.cellOf _ _ <;> rfl

end WindowBalancing
end
end AbcFoundations.Diagonal
