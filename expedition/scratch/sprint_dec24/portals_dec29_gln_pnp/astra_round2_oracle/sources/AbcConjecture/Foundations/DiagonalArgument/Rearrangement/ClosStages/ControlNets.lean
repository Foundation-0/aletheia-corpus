module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages.StageConditions
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.StableSort

@[expose] public section

namespace AbcFoundations.Diagonal.ClosStages
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

variable {ι I J S N T V R Kk Kt Kw : Type}

def mkI (fa ro : N → F) (tg : N → T → F) (vl : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (ro p.1)) (tg p.1)) (vl p.1)
lemma pairCheckIndicator_mkI (fa ro : N → F) (tg : N → T → F) (vl : N → V → F) :
    PairCheckIndicator (mkI fa ro tg vl) = ind (PrP (fun n => fa n = 1) ro tg vl) := pairCheckIndicator_eq _
lemma literal_mkI {fa ro : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {vl : (ι → F) → N → V → F}
    (h1 : ∀ n, Lit (fa · n)) (h2 : ∀ n, Lit (ro · n)) (h3 : ∀ n k, Lit (tg · n k)) (h4 : ∀ n k, Lit (vl · n k)) (p) :
    Lit fun x => mkI (fa x) (ro x) (tg x) (vl x) p := by
  rcases p with ⟨n, ((_ | _) | k) | k⟩
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype Kk] [Fintype Kt]
  [Fintype Kw] {M k b : ℕ}

lemma plainNet_pairCheck {fa ro : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {vl : (ι → F) → N → V → F}
    (h1 : ∀ n, Lit (fa · n)) (h2 : ∀ n, Lit (ro · n)) (h3 : ∀ n k, Lit (tg · n k)) (h4 : ∀ n k, Lit (vl · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    IsPlainNet (1002 * (M * b ^ 3)) fun x => ind (PrP (fun n => fa x n = 1) (ro x) (tg x) (vl x)) := by
  refine ((isPlainNet_pairCheckIndicator hN hM hb).comp (literal_mkI h1 h2 h3 h4)).mono ?_ fun x => pairCheckIndicator_mkI ..
  have : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 1002 * (M * b * (k + 1) ^ 2) ≤ 1002 * (M * b * b ^ 2) := by gcongr
    _ = _ := by ring

lemma le_cube (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 :=
  Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by omega) b))

def prependFlag (v : R → F) (o : Option R) : F := o.elim 1 v

def IsScatter (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → Kk → F) (out : S → Option R → F) : Prop :=
  PrP (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma isScatter_iff {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → Kk → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    IsScatter act ν val nm out ↔ out = mv (act · = 1) ν fun i => prependFlag (val i) := by
  have hop := fun hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s =>
    pairCheck_hop_iff (G := Unit) (ac := (act · = 1)) (fun _ => ()) id ν (fa := fun _ => act) (fb := fun _ s => out s none)
      (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val) (vb := fun _ s r => out s (some r))
      (by simp) (by simpa using hb) (fun _ _ => rfl) fun i j a b _ e => hν i j a b (hn e)
  constructor
  · rintro ⟨H, Z⟩
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => by
      constructor
      · intro a
        obtain ⟨i | s', b, e, r, -⟩ := H (.inr s) a
        exacts [⟨i, b, hn e.symm⟩, absurd rfl r]
      · rintro ⟨i, a, rfl⟩
        obtain ⟨i' | s', b, e, r, -⟩ := H (.inl i) a
        exacts [absurd rfl r, hn e ▸ b]
    refine (eq_mv hν).2 ⟨fun i a => funext ?_, fun s a => funext ?_⟩
    · rintro (_ | r)
      exacts [(hb _).2 ⟨i, a, rfl⟩, (congrFun ((hop hb).1 (fun _ => H) i a) r).symm]
    · rintro (_ | r)
      exacts [(f01 _).resolve_right (a ∘ (hb s).1), Z s r (a ∘ (hb s).1)]
  · intro e
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => e ▸ mv_flag (r := none) (fun _ => rfl) s
    obtain ⟨e1, e2⟩ := (eq_mv hν).1 e
    exact ⟨(hop hb).2 (fun i a => funext fun r => (congrFun (e1 i a) (some r)).symm) (),
      fun s r a => congrFun (e2 s (a ∘ (hb s).2)) _⟩

lemma plainNet_isScatter [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → Kk → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, Lit (act · i))
    (h2 : ∀ i t, Lit fun x => nm (ν x i) t) (h3 : ∀ i r, Lit (val · i r)) (h4 : ∀ s o, Lit (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card Kk + card R + 2 * k + 4 ≤ b) :
    IsPlainNet (1003 * (M * b ^ 3)) fun x => ind (IsScatter (act x) (ν x) (val x) nm (out x)) := by
  refine isPlainNet_mono (plainNet_and (plainNet_pairCheck (fa := fun x => Sum.elim (act x) fun s => out x s none) ?_ ?_ ?_ ?_ (by simpa) hM hb)
    (isPlainNet_forall fun s => isPlainNet_forall fun r => isPlainNet_one_ind (h4 s none) (h4 s (some r)) (h4 s none) fun a b _ => a ≠ 1 → b = 0)) ?_
  · rintro (i | s)
    exacts [h1 i, h4 s none]
  · rintro (i | s) <;> exact .const _
  · rintro (i | s) t
    exacts [h2 i t, .const _]
  · rintro (i | s) r
    exacts [h3 i r, h4 s _]
  · have := le_cube (N := S) (M := M) (b := b) (a := card R * 1) (by omega) (by omega)
    omega

def Lead (c : J → Bool ⊕ Kt → F) (lab w : J → Kw → F) : Prop :=
  PrP (Act c) (auxiliaryAssignment c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ Act c j → w j t = 0) ∧ (Act c j → (auxiliaryAssignment c j = 0 → w j t = lab j t))

lemma lead_iff {c : J → Bool ⊕ Kt → F} {lab w : J → Kw → F} : Lead c lab w ↔ w = lead c lab ∧ IsValidPairControl c := by
  rw [Lead, pairCheck_iff_mate]
  constructor
  · rintro ⟨⟨h, H⟩, Z⟩
    refine ⟨funext₂ fun j t => ?_, h⟩
    by_cases a : Act c j
    · rw [lead, ite_eq_left a, ← (Z _ t).2 (active_leader h a) (role_ld_eq_zero h a)]
      rcases ld_eq_self_or_eq_mate (c := c) j with e | e <;> rw [e]
      exact congrFun (H j a) t
    · rw [lead, ite_eq_right a]
      exact (Z j t).1 a
  · rintro ⟨rfl, h⟩
    refine ⟨⟨h, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · simp only [lead, ite_eq_left a, ite_eq_left (active_chosenMate h a), ld_mate h a]
    · simp only [lead, ite_eq_right a, Pi.zero_apply]
    · simp only [lead, ite_eq_left a, ld, ite_eq_left r]

lemma isPlainNet_lead {c : (ι → F) → J → Bool ⊕ Kt → F} {lab w : (ι → F) → J → Kw → F} (h1 : ∀ j t, Lit (c · j t))
    (h2 : ∀ j t, Lit (lab · j t)) (h3 : ∀ j t, Lit (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card Kt + card Kw + 2 * k + 4 ≤ b) :
    IsPlainNet (1131 * (M * b ^ 3)) fun x => ind (Lead (c x) (lab x) (w x)) := by
  refine isPlainNet_mono (plainNet_and (plainNet_pairCheck (fun j => h1 j _) (fun j => h1 j _) (fun j t => h1 j _) h3 hN hM hb)
    (isPlainNet_forall fun j => isPlainNet_forall fun t => plainNet_and
      (isPlainNet_one_ind (h1 j (.inl true)) (h3 j t) (h3 j t) fun a b _ => ¬ a = 1 → b = 0)
      (pc4 (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t) fun a r p q => a = 1 → (r = 0 → p = q)))) ?_
  have := le_cube (N := J) (M := M) (b := b) (a := card Kw) hN (by omega)
  rw [← mul_assoc (card J)]
  omega

def ColourSt : Prop := ∀ (J Kt Kg : Type) [Fintype J] [Fintype Kt] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ Kt) ⊕ Kg) → F) → J × Fin η → F,
      Fn (10 ^ 12 * card J * (card Kt + card Kg + σ + 1) ^ 5) col ∧ ∀ c, IsValidPairControl (fun j k => c (j, .inl k)) →
        (∀ i j, Mate (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def DeterminesActiveItem {A B : Type} (c : J → Bool ⊕ Kt → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, Act c i → Act c j → γ i = γ j → auxiliaryAssignment c i = auxiliaryAssignment c j → nm i = nm j → i = j

lemma eq_of_count {η : ℕ} {A B : Finset J} (nm : J → Bits η) (h : 2 ^ η * #A < #B + 2 ^ η)
    (hn : ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j : J} (hi : i ∈ A) (hj : j ∈ A) : i = j := by
  have k : #B ≤ 2 ^ η := (card_le_card_of_injOn nm (fun _ _ => mem_univ _) hn).trans (by simp)
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le (show _ ≤ 2 ^ η * 2 by omega))
  exact card_le_one.1 (Nat.le_of_lt_succ this) i hi j hj

lemma names_col_of_names (hc : ColourSt) (J Kt Kg : Type) [Fintype J] [Fintype Kt] [Fintype Kg] {σ η : ℕ}
    (hJ : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ Kt → F) → (J → Kg → F) → J → Bits η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ Kt → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → Bits η),
        (∀ j t, Lit (c · j t)) → (∀ j t, Lit (γ · j t)) → (∀ j t, Lit (o · j t)) →
        IsPlainNet (10 ^ 12 * card J * (card Kt + card Kg + σ + 1) ^ 5) fun x => ind (o x = col (c x) (γ x))) ∧
      ∀ c γ, IsValidPairControl c → (∀ i, Act c i → col c γ (mt c i) = col c γ i) ∧
        ∀ nm : J → Bits η, DeterminesActiveItem c γ nm → DeterminesActiveItem c γ (col c γ) := by
  obtain ⟨col, h1, h2⟩ := hc J Kt Kg σ η hJ hη
  refine ⟨fun c γ j t => col (fun p => p.2.elim (c p.1) (γ p.1)) (j, t), fun ι c γ o l1 l2 l3 => ?_, fun c γ h => ?_⟩
  · refine (IsPlainNet.comp h1 (g := fun x => Sum.elim (fun p => p.2.elim (c x p.1) (γ x p.1)) fun p => o x p.1 p.2) ?_).mono
      le_rfl fun x => ind_congr ?_
    · rintro (⟨j, t | t⟩ | ⟨j, t⟩)
      exacts [l1 j t, l2 j t, l3 j t]
    · simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Prod.forall]
  · obtain ⟨k1, k2⟩ := h2 (fun p => p.2.elim (c p.1) (γ p.1)) h
    refine ⟨fun i a => funext fun t => (k1 i _ (mate_chosenMate h a) t).symm, fun nm hn i j a b e r m => ?_⟩
    refine eq_of_count nm (k2 (γ i) (fun t => col (fun p => p.2.elim (c p.1) (γ p.1)) (i, t)) (auxiliaryAssignment c i))
      (fun p hp q hq e => ?_) (mem_filter.2 ⟨mem_univ _, ⟨a, rfl, fun _ => rfl⟩, fun _ => rfl⟩)
      (mem_filter.2 ⟨mem_univ _, ⟨b, r.symm, fun t => (congrFun e t).symm⟩, fun t => (congrFun m t).symm⟩)
    obtain ⟨-, p1, p2, p3⟩ := mem_filter.1 hp
    obtain ⟨-, q1, q2, q3⟩ := mem_filter.1 hq
    exact hn p q p1 q1 (funext fun t => (p3 t).trans (q3 t).symm) (p2.trans q2.symm) e

def nm3 {a η : ℕ} (s : Bits a × F × Bits η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma nm3_injective {a η : ℕ} : Function.Injective (nm3 (a := a) (η := η)) := fun s s' e =>
  Prod.ext (funext fun t => congrFun e (.inl t))
    (Prod.ext (congrFun e (.inr (.inl ()))) (funext fun t => congrFun e (.inr (.inr t))))
lemma literal_nm3 {a η : ℕ} {g : (ι → F) → Bits a} {r : (ι → F) → F} {m : (ι → F) → Bits η} (hg : ∀ t, Lit (g · t))
    (hr : Lit r) (hm : ∀ t, Lit (m · t)) (t) : Lit fun x => nm3 (g x, r x, m x) t := by
  rcases t with t | t | t
  exacts [hg t, hr, hm t]

def rcd {η : ℕ} (nm w : Bits η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma literal_record {η : ℕ} {nm w : (ι → F) → Bits η} (hn : ∀ t, Lit (nm · t)) (hw : ∀ t, Lit (w · t)) (r) :
    Lit fun x => rcd (nm x) (w x) r := by
  rcases r with ⟨_ | _, t⟩
  exacts [hn t, hw t]

end
end AbcFoundations.Diagonal.ClosStages
