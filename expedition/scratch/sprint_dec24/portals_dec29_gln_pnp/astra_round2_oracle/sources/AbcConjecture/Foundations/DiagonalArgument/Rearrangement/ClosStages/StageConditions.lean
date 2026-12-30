module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Cycles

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

section img
variable {I G N A B T V : Type} {ac : I → Prop}

lemma pairCheck_iff_partners_eq (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {ro : G → N → F} {tg : G → N → T}
    {vl : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ ro (p i) (k i) ≠ ro (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, PrP (fa g) (ro g) (tg g) (vl g)) ↔ ∀ i, ac i → vl (p i) (k i) = vl (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, hn, e, r, v, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl
    exacts [absurd rfl r, v]
  · intro H g n hn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha _ _).1 hn
    obtain ⟨s1, s2, s3⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨_, s1, s2, rfl⟩, (ht i _ hi s1 s2.symm).2 (.inr rfl), s3, H i hi, fun n hn e => ?_⟩
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    exact ((ht i j hi hj pj.symm).1 e).imp (congrArg k) (congrArg k)

lemma pairCheck_hop_iff (p : I → G) (ka : I → A) (kb : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ ka i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ kb i = n)
    (ht : ∀ i, ac i → tb (p i) (kb i) = ta (p i) (ka i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (ka i) = ta (p j) (ka j) → i = j) :
    (∀ g, PrP (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (ka i) = vb (p i) (kb i) := by
  have tag : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (ka i) = ta (p j) (ka j) ↔ j = i) :=
    fun i j a b e => ⟨fun t => (hi i j a b e t).symm, by rintro rfl; rfl⟩
  refine (pairCheck_iff_partners_eq (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map ka kb) ?_ ?_ ?_).trans ?_
  · rintro g (n | n)
    · simpa using ha g n
    · simpa using hb g n
  · rintro (i | i) a <;> simpa using a
  · rintro (i | i) (j | j) a b e <;> simp only [Sum.elim_inl, Sum.elim_inr] at a b e <;>
      have t := tag i j a b e <;> have ti := ht i a <;> have tj := ht j b <;>
      simp only [← e] at t tj <;> simp [t, ti, tj]
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, Sum.map_inl, Sum.map_inr]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i a => (h i a).symm⟩⟩
end img

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def mv (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma mv_at (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : mv ac ν v (ν i) = v i := by
  have e : ∃ j, ac j ∧ ν j = ν i := ⟨i, h, rfl⟩
  rw [mv, dite_eq_left e, hν _ _ e.choose_spec.1 h e.choose_spec.2]
lemma mv_none {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : mv ac ν v s = 0 := dite_eq_right h
lemma eq_mv (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = mv ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  refine ⟨?_, fun h => funext fun s => ?_⟩
  · rintro rfl
    exact ⟨fun i => mv_at hν, fun s => mv_none⟩
  · by_cases e : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, a, rfl⟩ := e
      rw [mv_at hν a, h.1 i a]
    · rw [mv_none e, h.2 s e]
lemma mv_flag {R : Type} {v : I → R → F} {r : R} (hv : ∀ i, v i r = 1) (s : S) :
    mv ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold mv
  split_ifs with h <;> simp [h, hv]
end mv

section mate
variable {J Kt Kv L : Type} {c : J → Bool ⊕ Kt → F} {i j : J}

abbrev Act (c : J → Bool ⊕ Kt → F) (i : J) : Prop := c i (.inl true) = 1
abbrev auxiliaryAssignment (c : J → Bool ⊕ Kt → F) (i : J) : F := c i (.inl false)
def mt (c : J → Bool ⊕ Kt → F) : J → J := (inv c).choose
def ld (c : J → Bool ⊕ Kt → F) (i : J) : J := if auxiliaryAssignment c i = 0 then i else mt c i
def lead [Zero L] (c : J → Bool ⊕ Kt → F) (lab : J → L) (i : J) : L := if Act c i then lab (ld c i) else 0

lemma inv_mt (h : IsValidPairControl c) : Inv c (mt c) := (inv c).choose_spec h
lemma mate_mate₂ (h : IsValidPairControl c) (i : J) : mt c (mt c i) = i := (inv_mt h i).1
lemma mate_iff (h : IsValidPairControl c) (a : Act c i) : Mate c i j ↔ j = i ∨ j = mt c i := (((inv_mt h) i).2.2 a).2 j
lemma mate_chosenMate (h : IsValidPairControl c) (a : Act c i) : Mate c i (mt c i) := (mate_iff h a).2 (.inr rfl)
lemma active_chosenMate (h : IsValidPairControl c) (a : Act c i) : Act c (mt c i) := (mate_chosenMate h a).2.1
lemma role_ne_role_mate (h : IsValidPairControl c) (a : Act c i) : auxiliaryAssignment c i ≠ auxiliaryAssignment c (mt c i) := (((inv_mt h) i).2.2 a).1
lemma ld_eq_self_or_eq_mate (i : J) : ld c i = i ∨ ld c i = mt c i := by
  unfold ld
  split_ifs <;> simp
lemma active_leader (h : IsValidPairControl c) (a : Act c i) : Act c (ld c i) := by
  rcases ld_eq_self_or_eq_mate (c := c) i with e | e <;> rw [e]
  exacts [a, active_chosenMate h a]
lemma role_ld_eq_zero (h : IsValidPairControl c) (a : Act c i) : auxiliaryAssignment c (ld c i) = 0 := by
  have := role_ne_role_mate h a
  unfold ld
  split_ifs with r
  · exact r
  · exact (by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this
lemma ld_mate (h : IsValidPairControl c) (a : Act c i) : ld c (mt c i) = ld c i := by
  have := role_ne_role_mate h a
  unfold ld
  rw [mate_mate₂ h]
  by_cases r : auxiliaryAssignment c i = 0
  · rw [ite_eq_left r, ite_eq_right fun e => this (r.trans e.symm)]
  · rw [ite_eq_right r, ite_eq_left ((by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this)]
lemma eq_or_eq_mt_of_ld_eq (h : IsValidPairControl c) (e : ld c i = ld c j) : j = i ∨ j = mt c i := by
  rcases ld_eq_self_or_eq_mate (c := c) i with a | a <;> rcases ld_eq_self_or_eq_mate (c := c) j with b | b <;> rw [a, b] at e
  · exact .inl e.symm
  · exact .inr (by rw [e, mate_mate₂ h])
  · exact .inr e.symm
  · exact .inl (by rw [← mate_mate₂ h j, ← e, mate_mate₂ h])

lemma pairCheck_iff_mate {V : Type} (w : J → V) : PrP (Act c) (auxiliaryAssignment c) (fun j k => c j (.inr k)) w ↔
    IsValidPairControl c ∧ ∀ i, Act c i → w i = w (mt c i) := by
  by_cases h : IsValidPairControl c
  · simp only [h, true_and]
    refine pairCheck_iff_of_involution (mt c) fun i a => ⟨active_chosenMate h a, role_ne_role_mate h a, fun k b => ?_⟩
    rw [← mate_iff h a, funext_iff]
    exact ⟨fun e => ⟨a, b, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, b, e, r, -, u⟩ := H i a
    exact ⟨j, ⟨a, b, congrFun e⟩, r, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma proj_auxMap_eq (x : J × ((Bool ⊕ Kt) ⊕ Kv) → F) : PairCheckIndicator x = ind (IsValidPairControl (fun j k => x (j, .inl k)) ∧
    ∀ i, Act (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (mt (fun j k => x (j, .inl k)) i, .inr k)) :=
  (pairCheckIndicator_eq x).trans (ind_congr (pairCheck_iff_mate (c := fun j k => x (j, .inl k)) fun j k => x (j, .inr k)))

lemma pairCheck_last_stage_iff {G X Nm V : Type} [Zero L] (h : IsValidPairControl c) (p : J → G) (k : J → Nm) (lab : J → L) {fb : G → F × Nm → F}
    {ta : G → X → L} {tb : G → F × Nm → L} {va : G → X → V} {vb : G → F × Nm → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, Act c i ∧ p i = g ∧ (auxiliaryAssignment c i, k i) = n)
    (hp : ∀ i, Act c i → p (mt c i) = p i) (ht : ∀ i, Act c i → tb (p i) (auxiliaryAssignment c i, k i) = lead c lab i)
    (hi : ∀ i j, Act c i → Act c j → p i = p j → auxiliaryAssignment c i = auxiliaryAssignment c j → lab i = lab j → i = j) :
    (∀ g, PrP (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, Act c i → vb (p i) (auxiliaryAssignment c i, k i) = vb (p (mt c i)) (auxiliaryAssignment c (mt c i), k (mt c i)) := by
  have pl : ∀ i, Act c i → p (ld c i) = p i := fun i a => by
    rcases ld_eq_self_or_eq_mate (c := c) i with e | e <;> rw [e]
    exact hp i a
  refine (pairCheck_iff_partners_eq (mt c) p (fun i => .inr (auxiliaryAssignment c i, k i)) ?_ (fun i a => ⟨active_chosenMate h a, hp i a, role_ne_role_mate h a⟩) ?_).trans
    (forall₂_congr fun i a => by rw [hp i a]; rfl)
  · rintro g (n | n)
    · simp
    · simpa only [Sum.elim_inr, Sum.inr.injEq] using hb g n
  · intro i j a b e
    have tj := ht j b
    rw [← e] at tj
    simp only [Sum.elim_inr, ht i a, tj, lead, ite_eq_left a, ite_eq_left b]
    refine ⟨fun t => eq_or_eq_mt_of_ld_eq h (hi _ _ (active_leader h a) (active_leader h b) ?_ ?_ t), ?_⟩
    · rw [pl i a, pl j b, e]
    · rw [role_ld_eq_zero h a, role_ld_eq_zero h b]
    · rintro (rfl | rfl)
      exacts [rfl, by rw [ld_mate h a]]
end mate

end
end AbcFoundations.Diagonal.ClosStages
