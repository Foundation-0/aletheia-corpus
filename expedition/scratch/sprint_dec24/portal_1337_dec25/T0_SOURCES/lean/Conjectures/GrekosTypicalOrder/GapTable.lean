import Conjectures.GrekosTypicalOrder.GapUnF2

/-!
# The concrete index table (`finite.md`, "Coefficients of the auxiliary variables")
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical

def tIdx : RL → ℕ
  | RL.t i => i
  | _ => 0

def encY : Y → ℕ
  | Sum.inl o => 2 * o
  | Sum.inr p => 2 * p + 1

def enc : RL → ℕ
  | RL.y a => 5 * encY a
  | RL.z => 1
  | RL.u a => 5 * encY a + 2
  | RL.v a => 5 * encY a + 3
  | RL.t i => 5 * i + 4

theorem encY_inj : Function.Injective encY := by
  intro a c h
  rcases a with a | a <;> rcases c with c | c <;> simp only [encY] at h <;> first | omega | (congr 1; omega)

theorem enc_inj : Function.Injective enc := by
  intro a c h
  cases a with
  | y a =>
    cases c with
    | y c => have := encY_inj (show encY a = encY c by simp only [enc] at h; omega); rw [this]
    | z => simp only [enc] at h; omega
    | u c => simp only [enc] at h; omega
    | v c => simp only [enc] at h; omega
    | t c => simp only [enc] at h; omega
  | z =>
    cases c with
    | y c => simp only [enc] at h; omega
    | z => rfl
    | u c => simp only [enc] at h; omega
    | v c => simp only [enc] at h; omega
    | t c => simp only [enc] at h; omega
  | u a =>
    cases c with
    | y c => simp only [enc] at h; omega
    | z => simp only [enc] at h; omega
    | u c => have := encY_inj (show encY a = encY c by simp only [enc] at h; omega); rw [this]
    | v c => simp only [enc] at h; omega
    | t c => simp only [enc] at h; omega
  | v a =>
    cases c with
    | y c => simp only [enc] at h; omega
    | z => simp only [enc] at h; omega
    | u c => simp only [enc] at h; omega
    | v c => have := encY_inj (show encY a = encY c by simp only [enc] at h; omega); rw [this]
    | t c => simp only [enc] at h; omega
  | t a =>
    cases c with
    | y c => simp only [enc] at h; omega
    | z => simp only [enc] at h; omega
    | u c => simp only [enc] at h; omega
    | v c => simp only [enc] at h; omega
    | t c => have : a = c := by simp only [enc] at h; omega
             rw [this]

def pcode (h1 h2 : RL) : ℕ := Nat.pair (min (enc h1) (enc h2)) (max (enc h1) (enc h2))

theorem pcode_symm (h1 h2 : RL) : pcode h1 h2 = pcode h2 h1 := by
  simp [pcode, min_comm, max_comm]

theorem pcode_inj {h1 h2 g1 g2 : RL} (h : pcode h1 h2 = pcode g1 g2) :
    PEq (h1, h2) (g1, g2) := by
  unfold pcode at h
  have h' := Nat.pair_eq_pair.1 h
  obtain ⟨e1, e2⟩ := h'
  unfold PEq
  rcases le_total (enc h1) (enc h2) with a | a <;> rcases le_total (enc g1) (enc g2) with c | c
  · left
    rw [min_eq_left a, min_eq_left c] at e1
    rw [max_eq_right a, max_eq_right c] at e2
    simp only [Prod.mk.injEq]; exact ⟨enc_inj e1.symm, enc_inj e2.symm⟩
  · right
    rw [min_eq_left a, min_eq_right c] at e1
    rw [max_eq_right a, max_eq_left c] at e2
    simp only [Prod.mk.injEq]; exact ⟨enc_inj e2.symm, enc_inj e1.symm⟩
  · right
    rw [min_eq_right a, min_eq_left c] at e1
    rw [max_eq_left a, max_eq_right c] at e2
    simp only [Prod.mk.injEq]; exact ⟨enc_inj e1.symm, enc_inj e2.symm⟩
  · left
    rw [min_eq_right a, min_eq_right c] at e1
    rw [max_eq_left a, max_eq_left c] at e2
    simp only [Prod.mk.injEq]; exact ⟨enc_inj e2.symm, enc_inj e1.symm⟩

def sig (L i : ℕ) : ℕ := if i + 1 < L then i + 1 else 0

def kk (i j : ℕ) : ℕ := if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

/-- The index assignment `P ↦ Q_P = t_i + t_j`. -/
def QfC (L : ℕ) (h1 h2 : RL) : ℕ × ℕ :=
  if IsT h1 then
    (if IsT h2 then
      (if tIdx h1 = tIdx h2 then (sig L (tIdx h1), sig L (tIdx h1))
        else (kk (tIdx h1) (tIdx h2), kk (tIdx h1) (tIdx h2)))
    else (tIdx h1, tIdx h1))
  else if IsT h2 then (tIdx h2, tIdx h2)
  else (3 + 2 * pcode h1 h2, 3 + 2 * pcode h1 h2 + 1)

theorem IsT_t (i : ℕ) : IsT (RL.t i) := ⟨i, rfl⟩

theorem W_nn (L : ℕ) (h1 h2 : RL) (n1 : ¬ IsT h1) (n2 : ¬ IsT h2) (m : ℕ) :
    Wv (QfC L) h1 h2 m = (if m = 3 + 2 * pcode h1 h2 then 1 else 0) +
      (if m = 3 + 2 * pcode h1 h2 + 1 then 1 else 0) := by
  have a1 : ¬ h1 = RL.t m := fun e => n1 ⟨m, e⟩
  have a2 : ¬ h2 = RL.t m := fun e => n2 ⟨m, e⟩
  simp [Wv, wv, QfC, n1, n2, a1, a2]

theorem W_tn (L : ℕ) (i : ℕ) (h2 : RL) (n2 : ¬ IsT h2) (m : ℕ) :
    Wv (QfC L) (RL.t i) h2 m = 3 * (if m = i then 1 else 0) := by
  have a2 : ¬ h2 = RL.t m := fun e => n2 ⟨m, e⟩
  by_cases hm : m = i
  · subst hm; simp [Wv, wv, QfC, n2, a2, IsT_t, tIdx]
  · have : ¬ RL.t i = RL.t m := fun e => hm (RL.t.inj e).symm
    simp [Wv, wv, QfC, n2, a2, IsT_t, tIdx, hm, this]

theorem W_nt (L : ℕ) (i : ℕ) (h1 : RL) (n1 : ¬ IsT h1) (m : ℕ) :
    Wv (QfC L) h1 (RL.t i) m = 3 * (if m = i then 1 else 0) := by
  have a1 : ¬ h1 = RL.t m := fun e => n1 ⟨m, e⟩
  by_cases hm : m = i
  · subst hm; simp [Wv, wv, QfC, n1, a1, IsT_t, tIdx]
  · have : ¬ RL.t i = RL.t m := fun e => hm (RL.t.inj e).symm
    simp [Wv, wv, QfC, n1, a1, IsT_t, tIdx, hm, this]

theorem W_tt_eq (L : ℕ) (i : ℕ) (m : ℕ) :
    Wv (QfC L) (RL.t i) (RL.t i) m = 2 * (if m = i then 1 else 0) +
      2 * (if m = sig L i then 1 else 0) := by
  by_cases hm : m = i
  · subst hm; simp [Wv, wv, QfC, IsT_t, tIdx]; split_ifs <;> omega
  · have : ¬ RL.t i = RL.t m := fun e => hm (RL.t.inj e).symm
    simp [Wv, wv, QfC, IsT_t, tIdx, hm, this]
    split_ifs <;> omega

theorem W_tt_ne (L : ℕ) (i j : ℕ) (hij : i ≠ j) (m : ℕ) :
    Wv (QfC L) (RL.t i) (RL.t j) m = (if m = i then 1 else 0) + (if m = j then 1 else 0) +
      2 * (if m = kk i j then 1 else 0) := by
  have e1 : (RL.t i = RL.t m) ↔ m = i := ⟨fun e => (RL.t.inj e).symm, fun e => by rw [e]⟩
  have e2 : (RL.t j = RL.t m) ↔ m = j := ⟨fun e => (RL.t.inj e).symm, fun e => by rw [e]⟩
  simp [Wv, wv, QfC, IsT_t, tIdx, hij, e1, e2]
  split_ifs <;> omega

theorem kk_spec (i j : ℕ) : kk i j ≠ i ∧ kk i j ≠ j ∧ kk i j ≤ 2 := by
  unfold kk
  split_ifs <;> omega

/-- `f` has finite support with total `s`. -/
def SumEq (f : ℕ → ℤ) (s : ℤ) : Prop := ∃ N, ∀ N', N ≤ N' → ∑ m ∈ Finset.range N', f m = s

theorem SumEq.unique {f : ℕ → ℤ} {s s' : ℤ} (h : SumEq f s) (h' : SumEq f s') : s = s' := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  rw [← hN (max N N') (le_max_left _ _), ← hN' (max N N') (le_max_right _ _)]

theorem SumEq.add {f g : ℕ → ℤ} {s t : ℤ} (h : SumEq f s) (h' : SumEq g t) :
    SumEq (fun m => f m + g m) (s + t) := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  refine ⟨max N N', fun K hK => ?_⟩
  rw [Finset.sum_add_distrib, hN K (le_trans (le_max_left _ _) hK),
    hN' K (le_trans (le_max_right _ _) hK)]

theorem SumEq.congr {f g : ℕ → ℤ} {s : ℤ} (h : ∀ m, f m = g m) (hg : SumEq g s) : SumEq f s := by
  obtain ⟨N, hN⟩ := hg
  exact ⟨N, fun K hK => by rw [Finset.sum_congr rfl (fun m _ => h m)]; exact hN K hK⟩

theorem SumEq.unit (a : ℕ) : SumEq (fun m => if m = a then (1 : ℤ) else 0) 1 := by
  refine ⟨a + 1, fun K hK => ?_⟩
  rw [Finset.sum_ite_eq' (Finset.range K) a (fun _ => (1 : ℤ))]
  simp only [Finset.mem_range]
  simp only [show a < K by omega, ite_true]

theorem SumEq.smul {f : ℕ → ℤ} {s : ℤ} (c : ℤ) (h : SumEq f s) : SumEq (fun m => c * f m) (c * s) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun K hK => by rw [← Finset.mul_sum, hN K hK]⟩

theorem sig_lt {L i : ℕ} (hL : 3 ≤ L) (hi : i < L) : sig L i < L := by
  unfold sig; split_ifs <;> omega

theorem sig_ne {L i : ℕ} (hL : 3 ≤ L) (hi : i < L) : sig L i ≠ i := by
  unfold sig; split_ifs <;> omega

theorem sig_sig_ne {L i : ℕ} (hL : 3 ≤ L) (hi : i < L) : sig L (sig L i) ≠ i := by
  unfold sig; split_ifs <;> omega

/-- Admissible members: auxiliary variables only with index below `L`. -/
def Rm (L : ℕ) (h : RL) : Prop := ¬ IsT h ∨ ∃ i < L, h = RL.t i

def SelC (L : ℕ) (Cls : RL → Prop) (h1 h2 : RL) : Prop :=
  Rm L h1 ∧ Rm L h2 ∧ (IsT h1 → ¬ IsT h2 → Cls h2) ∧ (IsT h2 → ¬ IsT h1 → Cls h1)

def TyA (L : ℕ) (h1 h2 : RL) : Prop :=
  ¬ IsT h1 ∧ ¬ IsT h2 ∧ SumEq (Wv (QfC L) h1 h2) 2

def TyB (L : ℕ) (h1 h2 : RL) (i : ℕ) : Prop :=
  ((h1 = RL.t i ∧ ¬ IsT h2) ∨ (h2 = RL.t i ∧ ¬ IsT h1)) ∧
    (∀ m, Wv (QfC L) h1 h2 m = 3 * (if m = i then 1 else 0)) ∧ SumEq (Wv (QfC L) h1 h2) 3

def TyC (L : ℕ) (h1 h2 : RL) (i : ℕ) : Prop :=
  h1 = RL.t i ∧ h2 = RL.t i ∧ i < L ∧
    (∀ m, Wv (QfC L) h1 h2 m = 2 * (if m = i then 1 else 0) + 2 * (if m = sig L i then 1 else 0)) ∧
    SumEq (Wv (QfC L) h1 h2) 4

def TyD (L : ℕ) (h1 h2 : RL) (i j : ℕ) : Prop :=
  h1 = RL.t i ∧ h2 = RL.t j ∧ i ≠ j ∧ i < L ∧ j < L ∧
    (∀ m, Wv (QfC L) h1 h2 m = (if m = i then 1 else 0) + (if m = j then 1 else 0) +
      2 * (if m = kk i j then 1 else 0)) ∧ SumEq (Wv (QfC L) h1 h2) 4

theorem Wcases (L : ℕ) (Cls : RL → Prop) (h1 h2 : RL) (hs : SelC L Cls h1 h2) :
    TyA L h1 h2 ∨ (∃ i, TyB L h1 h2 i) ∨ (∃ i, TyC L h1 h2 i) ∨ ∃ i j, TyD L h1 h2 i j := by
  obtain ⟨r1, r2, _, _⟩ := hs
  by_cases t1 : IsT h1 <;> by_cases t2 : IsT h2
  · obtain ⟨i, rfl⟩ := t1
    obtain ⟨j, rfl⟩ := t2
    have li : i < L := by
      rcases r1 with r | ⟨k, hk, e⟩
      · exact absurd (IsT_t i) r
      · exact (RL.t.inj e) ▸ hk
    have lj : j < L := by
      rcases r2 with r | ⟨k, hk, e⟩
      · exact absurd (IsT_t j) r
      · exact (RL.t.inj e) ▸ hk
    by_cases hij : i = j
    · subst hij
      refine Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, li, fun m => W_tt_eq L i m, ?_⟩))
      refine SumEq.congr (fun m => (W_tt_eq L i m)) ?_
      have := ((SumEq.unit i).smul 2).add ((SumEq.unit (sig L i)).smul 2)
      simpa using this
    · refine Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl, hij, li, lj, fun m => W_tt_ne L i j hij m, ?_⟩))
      refine SumEq.congr (fun m => (W_tt_ne L i j hij m)) ?_
      have := ((SumEq.unit i).add (SumEq.unit j)).add ((SumEq.unit (kk i j)).smul 2)
      simpa using this
  · obtain ⟨i, rfl⟩ := t1
    refine Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, t2⟩, fun m => W_tn L i h2 t2 m, ?_⟩)
    refine SumEq.congr (fun m => W_tn L i h2 t2 m) ?_
    simpa using (SumEq.unit i).smul 3
  · obtain ⟨i, rfl⟩ := t2
    refine Or.inr (Or.inl ⟨i, Or.inr ⟨rfl, t1⟩, fun m => W_nt L i h1 t1 m, ?_⟩)
    refine SumEq.congr (fun m => W_nt L i h1 t1 m) ?_
    simpa using (SumEq.unit i).smul 3
  · refine Or.inl ⟨t1, t2, ?_⟩
    refine SumEq.congr (fun m => W_nn L h1 h2 t1 t2 m) ?_
    simpa using (SumEq.unit (3 + 2 * pcode h1 h2)).add (SumEq.unit (3 + 2 * pcode h1 h2 + 1))

theorem kk_symm (i j : ℕ) : kk i j = kk j i := by
  unfold kk
  by_cases a : i = 0 <;> by_cases b : j = 0 <;> by_cases c : i = 1 <;> by_cases d : j = 1 <;> simp [a, b, c, d]

theorem QfC_symm (L : ℕ) (h1 h2 : RL) : QfC L h2 h1 = QfC L h1 h2 := by
  by_cases t1 : IsT h1 <;> by_cases t2 : IsT h2
  · obtain ⟨i, rfl⟩ := t1
    obtain ⟨j, rfl⟩ := t2
    by_cases e : i = j
    · subst e; rfl
    · have e' : ¬ j = i := fun h => e h.symm
      simp [QfC, IsT_t, tIdx, e, e', kk_symm]
  · unfold QfC; simp [t1, t2]
  · unfold QfC; simp [t1, t2]
  · unfold QfC; simp [t1, t2, pcode_symm]

theorem Qf_tn (L i : ℕ) (h2 : RL) (n2 : ¬ IsT h2) : QfC L (RL.t i) h2 = (i, i) := by
  simp [QfC, IsT_t, n2, tIdx]

theorem Qf_nt (L i : ℕ) (h1 : RL) (n1 : ¬ IsT h1) : QfC L h1 (RL.t i) = (i, i) := by
  simp [QfC, IsT_t, n1, tIdx]

theorem sizeRel {f g : ℕ → ℤ} (k : ℕ) (hfg : ∀ m, f m = g m + (if m = k then 1 else 0)) {s s' : ℤ}
    (hf : SumEq f s) (hg : SumEq g s') : s = s' + 1 := by
  have h1 : SumEq f (s' + 1) := SumEq.congr hfg (hg.add (SumEq.unit k))
  exact hf.unique h1

theorem Wone (L : ℕ) (Cls : RL → Prop) (h1 h2 : RL) (hs : SelC L Cls h1 h2) :
    ∃ a b, ∀ m, Wv (QfC L) h1 h2 m = 1 → m = a ∨ m = b := by
  rcases Wcases L Cls h1 h2 hs with ⟨n1, n2, _⟩ | ⟨i, _, hw, _⟩ | ⟨i, _, _, _, hw, _⟩ |
    ⟨i, j, _, _, _, _, _, hw, _⟩
  · refine ⟨3 + 2 * pcode h1 h2, 3 + 2 * pcode h1 h2 + 1, fun m hm => ?_⟩
    rw [W_nn L h1 h2 n1 n2] at hm
    split_ifs at hm <;> omega
  · exact ⟨0, 0, fun m hm => by rw [hw] at hm; split_ifs at hm <;> omega⟩
  · exact ⟨0, 0, fun m hm => by rw [hw] at hm; split_ifs at hm <;> omega⟩
  · refine ⟨i, j, fun m hm => ?_⟩
    rw [hw] at hm
    split_ifs at hm <;> omega

set_option linter.unusedTactic false in
theorem tab_t1 (L : ℕ) (hL : 3 ≤ L) (Cls : RL → Prop) (h1 h2 h1' h2' : RL) (k : ℕ)
    (s : SelC L Cls h1 h2) (s' : SelC L Cls h1' h2')
    (h : ∀ m, Wv (QfC L) h1 h2 m = Wv (QfC L) h1' h2' m + (if m = k then 1 else 0)) : False := by
  rcases Wcases L Cls h1 h2 s with ⟨n1, n2, sa⟩ | ⟨i, ⟨_, hw, sa⟩⟩ | ⟨i, _, _, li, hw, sa⟩ |
    ⟨i, j, _, _, hij, li, lj, hw, sa⟩ <;>
  rcases Wcases L Cls h1' h2' s' with ⟨n1', n2', sa'⟩ | ⟨i', ⟨_, hw', sa'⟩⟩ |
    ⟨i', _, _, li', hw', sa'⟩ | ⟨i', j', _, _, hij', li', lj', hw', sa'⟩
  all_goals first
    | (have := sizeRel k h sa sa'; omega)
    | skip
  · have := h (3 + 2 * pcode h1' h2')
    rw [hw, W_nn L h1' h2' n1' n2'] at this
    split_ifs at this <;> omega
  · have := h i'
    rw [hw, hw'] at this
    have := sig_ne hL li
    split_ifs at * <;> omega
  · have := h i'
    rw [hw, hw'] at this
    have := kk_spec i j
    split_ifs at * <;> omega

theorem tab_t2 (L : ℕ) (Cls : RL → Prop) (h1 h2 h1' h2' h1'' h2'' : RL)
    (s : SelC L Cls h1 h2) (n1' : ¬ IsT h1') (n2' : ¬ IsT h2') (n1'' : ¬ IsT h1'')
    (n2'' : ¬ IsT h2'')
    (h : ∀ m, Wv (QfC L) h1 h2 m = Wv (QfC L) h1' h2' m + Wv (QfC L) h1'' h2'' m) :
    PEq (h1', h2') (h1'', h2'') := by
  by_cases hc : pcode h1' h2' = pcode h1'' h2''
  · exact pcode_inj hc
  · exfalso
    obtain ⟨a, b, hab⟩ := Wone L Cls h1 h2 s
    have key : ∀ m, (m = 3 + 2 * pcode h1' h2' ∨ m = 3 + 2 * pcode h1' h2' + 1 ∨
        m = 3 + 2 * pcode h1'' h2'' ∨ m = 3 + 2 * pcode h1'' h2'' + 1) → m = a ∨ m = b := by
      intro m hm
      apply hab
      rw [h m, W_nn L h1' h2' n1' n2', W_nn L h1'' h2'' n1'' n2'']
      split_ifs <;> omega
    have k1 := key (3 + 2 * pcode h1' h2') (by omega)
    have k2 := key (3 + 2 * pcode h1' h2' + 1) (by omega)
    have k3 := key (3 + 2 * pcode h1'' h2'') (by omega)
    have k4 := key (3 + 2 * pcode h1'' h2'' + 1) (by omega)
    omega

theorem Bdata (L : ℕ) (Cls : RL → Prop) (h1 h2 : RL) (i : ℕ) (s : SelC L Cls h1 h2)
    (hm : (h1 = RL.t i ∧ ¬ IsT h2) ∨ (h2 = RL.t i ∧ ¬ IsT h1)) :
    ∃ f', PEq (h1, h2) (RL.t i, f') ∧ Cls f' ∧ ¬ IsT f' ∧ QfC L h1 h2 = (i, i) := by
  rcases hm with ⟨e, n⟩ | ⟨e, n⟩
  · subst e
    exact ⟨h2, Or.inl rfl, s.2.2.1 (IsT_t i) n, n, Qf_tn L i h2 n⟩
  · subst e
    exact ⟨h1, Or.inr rfl, s.2.2.2 (IsT_t i) n, n, Qf_nt L i h1 n⟩

theorem D_eval_i (i j : ℕ) (hij : i ≠ j) :
    ((if i = i then 1 else 0) + (if i = j then 1 else 0) + 2 * (if i = kk i j then 1 else 0) : ℤ)
      = 1 := by
  have := kk_spec i j
  have h2 : ¬ i = kk i j := fun e => this.1 e.symm
  simp [hij, h2]

theorem D_eval_j (i j : ℕ) (hij : i ≠ j) :
    ((if j = i then 1 else 0) + (if j = j then 1 else 0) + 2 * (if j = kk i j then 1 else 0) : ℤ)
      = 1 := by
  have := kk_spec i j
  have h2 : ¬ j = kk i j := fun e => this.2.1 e.symm
  have h3 : ¬ j = i := fun e => hij e.symm
  simp [h3, h2]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem tab_t3 (L : ℕ) (hL : 3 ≤ L) (Cls : RL → Prop) (h1 h2 h1' h2' : RL)
    (s : SelC L Cls h1 h2) (s' : SelC L Cls h1' h2')
    (hW : ∀ m, Wv (QfC L) h1 h2 m = Wv (QfC L) h1' h2' m) :
    PEq (h1, h2) (h1', h2') ∨ ∃ i f' g', PEq (h1, h2) (RL.t i, f') ∧ PEq (h1', h2') (RL.t i, g') ∧
      Cls f' ∧ Cls g' ∧ ¬ IsT f' ∧ ¬ IsT g' ∧
      Form.var (Var.t (QfC L h1 h2).1) + Form.var (Var.t (QfC L h1 h2).2) =
        Form.var (Var.t (QfC L h1' h2').1) + Form.var (Var.t (QfC L h1' h2').2) := by
  rcases Wcases L Cls h1 h2 s with ⟨n1, n2, sa⟩ | ⟨i, hmem, hw, sa⟩ | ⟨i, e1, e2, li, hw, sa⟩ |
    ⟨i, j, e1, e2, hij, li, lj, hw, sa⟩ <;>
  rcases Wcases L Cls h1' h2' s' with ⟨n1', n2', sa'⟩ | ⟨i', hmem', hw', sa'⟩ |
    ⟨i', e1', e2', li', hw', sa'⟩ | ⟨i', j', e1', e2', hij', li', lj', hw', sa'⟩
  · by_cases hc : pcode h1 h2 = pcode h1' h2'
    · exact Or.inl (pcode_inj hc)
    · exfalso
      have := hW (3 + 2 * pcode h1 h2)
      rw [W_nn L h1 h2 n1 n2, W_nn L h1' h2' n1' n2'] at this
      split_ifs at this <;> omega
  · exfalso
    have := hW (3 + 2 * pcode h1 h2)
    rw [W_nn L h1 h2 n1 n2, hw'] at this
    split_ifs at this <;> omega
  · exfalso
    have := hW (3 + 2 * pcode h1 h2)
    rw [W_nn L h1 h2 n1 n2, hw'] at this
    split_ifs at this <;> omega
  · exfalso
    have := hW (kk i' j')
    have := kk_spec i' j'
    rw [W_nn L h1 h2 n1 n2, hw'] at *
    split_ifs at * <;> omega
  · exfalso
    have := hW (3 + 2 * pcode h1' h2')
    rw [hw, W_nn L h1' h2' n1' n2'] at this
    split_ifs at this <;> omega
  · have hii : i = i' := by
      have := hW i
      rw [hw, hw'] at this
      split_ifs at this <;> omega
    subst hii
    obtain ⟨f', pa, cf, nf, qa⟩ := Bdata L Cls h1 h2 i s hmem
    obtain ⟨g', pb, cg, ng, qb⟩ := Bdata L Cls h1' h2' i s' hmem'
    exact Or.inr ⟨i, f', g', pa, pb, cf, cg, nf, ng, by rw [qa, qb]⟩
  · exfalso
    have := hW i
    rw [hw, hw'] at this
    split_ifs at this <;> omega
  · exfalso
    have := hW i
    have := kk_spec i' j'
    rw [hw, hw'] at *
    split_ifs at * <;> omega
  · exfalso
    have := hW (3 + 2 * pcode h1' h2')
    rw [hw, W_nn L h1' h2' n1' n2'] at this
    split_ifs at this <;> omega
  · exfalso
    have := hW i'
    rw [hw, hw'] at this
    split_ifs at this <;> omega
  · have key : i = i' ∨ (i = sig L i' ∧ i' = sig L i) := by
      have a := hW i
      have b := hW i'
      rw [hw, hw'] at a b
      have := sig_ne hL li
      have := sig_ne hL li'
      split_ifs at a b <;> omega
    rcases key with key | ⟨k1, k2⟩
    · subst key; subst e1; subst e2; subst e1'; subst e2'; exact Or.inl (Or.inl rfl)
    · exfalso
      have := sig_sig_ne hL li
      rw [← k2] at this
      exact this k1.symm
  · exfalso
    have := hW i'
    have := kk_spec i' j'
    rw [hw, hw'] at *
    split_ifs at * <;> omega
  · exfalso
    have := hW (kk i j)
    have := kk_spec i j
    rw [hw, W_nn L h1' h2' n1' n2'] at *
    split_ifs at * <;> omega
  · exfalso
    have := hW i'
    have := kk_spec i j
    rw [hw, hw'] at *
    split_ifs at * <;> omega
  · exfalso
    have := hW i
    have := kk_spec i j
    rw [hw, hw'] at *
    split_ifs at * <;> omega
  · have key : (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
      have a := hW i
      have b := hW j
      rw [hw, hw', D_eval_i i j hij] at a
      rw [hw, hw', D_eval_j i j hij] at b
      have := kk_spec i j
      have := kk_spec i' j'
      split_ifs at a b <;> omega
    rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · subst k1; subst k2; subst e1; subst e2; subst e1'; subst e2'; exact Or.inl (Or.inl rfl)
    · subst k1; subst k2; subst e1; subst e2; subst e1'; subst e2'
      exact Or.inl (Or.inr rfl)

theorem SelC_symm (L : ℕ) (Cls : RL → Prop) (h1 h2 : RL) (h : SelC L Cls h1 h2) :
    SelC L Cls h2 h1 :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- The concrete table satisfies the combinatorial facts of `finite.md`. -/
theorem ltab_C (L : ℕ) (hL : 3 ≤ L) (Cls : RL → Prop) : LTab (SelC L Cls) (QfC L) Cls where
  sel_symm := SelC_symm L Cls
  qsym := fun h1 h2 _ => QfC_symm L h1 h2
  t1 := fun h1 h2 h1' h2' i s s' h => tab_t1 L hL Cls h1 h2 h1' h2' i s s' h
  t2 := fun h1 h2 h1' h2' h1'' h2'' s _ _ h n1 n2 n3 n4 =>
    tab_t2 L Cls h1 h2 h1' h2' h1'' h2'' s n1 n2 n3 n4 h
  t3 := fun h1 h2 h1' h2' s s' h => tab_t3 L hL Cls h1 h2 h1' h2' s s' h

end

end GapForms

end GrekosTypicalOrder
