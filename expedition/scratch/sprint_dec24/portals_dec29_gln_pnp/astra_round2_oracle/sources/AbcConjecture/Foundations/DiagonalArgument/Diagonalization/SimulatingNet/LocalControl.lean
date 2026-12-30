module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section

lemma moved_apply_of_injective {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) {j : J} {p : P} (h : ν j = p) :
    moved (fun _ => 1) ν v p = v j := by
  subst h
  simp only [moved, true_and, hν.eq_iff]
  exact sum_ind' j v
lemma moved_miss {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    moved (fun _ => 1) ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [ind_neg fun e => h ⟨j, e.2⟩, zero_mul]

namespace CellLayout
variable (𝓛 : CellLayout)
abbrev NameInCopy := 𝓛.StrandWordIndex ⊕ Fin 𝓛.Rt × Bool ⊕ Fin 𝓛.qa
abbrev Raw := (Fin (𝓛.H + 1) × 𝓛.Wc) × (𝓛.Ls ⊕ 𝓛.Sl × Option 𝓛.LayoutTagIndex) ⊕ 𝓛.NameInCopy × Option (Fin 𝓛.b)
abbrev Rec := Option (Fin 𝓛.b) ⊕ 𝓛.LayoutTagIndex
abbrev Arr := (𝓛.StrandWordIndex ⊕ Fin 𝓛.Rm) × 𝓛.Rec

def nameRec (rw : 𝓛.Raw → F) (ad : Bits 𝓛.T) (u : 𝓛.NameInCopy) : 𝓛.Rec → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.code (ad, u))
def slotRec (c : Fin (𝓛.H + 1)) (rw : 𝓛.Raw → F) (s : 𝓛.Wc × 𝓛.Sl) : 𝓛.Rec → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (vn 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
def itemRecord (c : Fin (𝓛.H + 1)) (rw : 𝓛.Raw → F) (ad : Bits 𝓛.T) (ar : 𝓛.Arr → F) : 𝓛.CellPairCheckItem → 𝓛.Rec → F :=
  Sum.elim (𝓛.slotRec c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.nameRec rw ad (.inr u)))
def Act (c : Fin (𝓛.H + 1)) (d : 𝓛.Rec → F) : Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = vn 𝓛.b c
def Carries (c : Fin (𝓛.H + 1)) (d : 𝓛.Rec → F) (n : Option 𝓛.SlotSourceLabel) : Prop :=
  (𝓛.Act c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.code m k
def rule (c : Fin (𝓛.H + 1)) (rw : 𝓛.Raw → F) (d : 𝓛.CellPairCheckItem → 𝓛.Rec → F) (y : 𝓛.CellControlIndex → F) : 𝓛.CellControlIndex → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (ind (𝓛.Act c (d k.1))) (ind k.1.isLeft * y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true)) * d k.1 (.inr t)
end CellLayout

namespace SlotAssignment
variable {𝓛 : CellLayout} (p : SlotAssignment 𝓛)

def arr (g : Bits 𝓛.T) (k : 𝓛.Arr) : F :=
  moved (fun _ => 1) (𝓛.ψ p.key) (fun o => 𝓛.nameRec (p.raw o.1) o.1 (.inl o.2) k.2) (g, k.1)

lemma rule_iff {c : Fin (𝓛.H + 1)} {g : Bits 𝓛.T} {d : 𝓛.CellPairCheckItem → 𝓛.Rec → F}
    (h : ∀ i, 𝓛.Carries c (d i) (p.item c g i)) (y : 𝓛.CellControlIndex → F) :
    (∀ k, y k = 𝓛.rule c (p.raw g) d y k) ↔ ∀ k, y k = p.cellControl c g k := by
  have act : ∀ i, (ind (𝓛.Act c (d i)) : F) = p.cellControl c g (.inr (i, .inl true)) := fun i =>
    ind_congr (by simp [(h i).1])
  have key : (∀ i, y (.inr (i, .inl true)) = p.cellControl c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.rule c (p.raw g) d y k = p.cellControl c g k := by
    rintro e (k | ⟨i, (_ | _) | t⟩)
    · rfl
    · simp [CellLayout.rule, e, cellControl, ind_mul, and_comm]
    · exact act i
    · simp only [CellLayout.rule, e, cellControl, Sum.elim_inr, Sum.elim_inl]
      rcases hi : p.item c g i with _ | m
      · simp
      · simp [(h i).2 m hi]
  exact ⟨fun H k => (H k).trans (key (fun i => (H _).trans (act i)) k),
    fun H k => (H k).trans (key (fun i => H _) k).symm⟩

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma nv_vn_cell (c : Fin (𝓛.H + 1)) : nv (vn 𝓛.b c) = c := nv_vn_of_lt_two_pow (c.2.trans_le hb)

lemma act_name (c : Fin (𝓛.H + 1)) (g : Bits 𝓛.T) (u : 𝓛.NameInCopy) :
    𝓛.Act c (𝓛.nameRec (p.raw g) g u) ↔ p.cellOf (g, u) = some c := by
  simp only [CellLayout.Act, CellLayout.nameRec, raw, Sum.elim_inl, Sum.elim_inr]
  rcases p.cellOf (g, u) with _ | c'
  · simp
  · simp only [Option.elim_some, Option.elim_none, true_and, Option.some.injEq]
    refine ⟨fun e => Fin.ext ?_, fun e => e ▸ rfl⟩
    rw [← nv_vn_cell hb c, ← nv_vn_cell hb c']; exact congrArg nv e

variable {p} (ok : p.IsBalancedSlotAssignment)
include ok

omit hb in
lemma raw_eq_key (g : Bits 𝓛.T) (q : 𝓛.StrandWordIndex) (t : Fin 𝓛.b) : p.raw g (.inr (.inl q, some t)) = p.key (g, q) t := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 g q)
  simp [raw, key, e]

lemma keyValue_cellOf (o : Bits 𝓛.T × 𝓛.StrandWordIndex) (c : Fin (𝓛.H + 1)) : nv (p.key o) = c ↔ p.cellOf (o.1, .inl o.2) = some c := by
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  simp [key, e, nv_vn_cell hb, Fin.ext_iff]
lemma card_key_eq_le (c : Fin (𝓛.H + 1)) : #{o | nv (p.key o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [keyValue_cellOf hb ok] using ok.2.2.2.2 c
lemma key_lt (o : Bits 𝓛.T × 𝓛.StrandWordIndex) : nv (p.key o) < 𝓛.H + 1 := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  rw [(keyValue_cellOf hb ok o c).2 e]; exact c.2

variable (hψ : 𝓛.IsValidPlacement)
include hψ

lemma carries_arr_dite (c : Fin (𝓛.H + 1)) (g : Bits 𝓛.T) (a : 𝓛.StrandWordIndex ⊕ Fin 𝓛.Rm) {S : Bits 𝓛.T × 𝓛.StrandWordIndex → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.key o = (g, a) ∧ p.cellOf (o.1, .inl o.2) = some c) :
    𝓛.Carries c (fun k => p.arr g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (hψ p.key (card_key_eq_le hb ok) (key_lt hb ok)).1
  have hit : ∀ o, 𝓛.ψ p.key o = (g, a) → (fun k => p.arr g (a, k)) = 𝓛.nameRec (p.raw o.1) o.1 (.inl o.2) :=
    fun o e => funext fun k => moved_apply_of_injective inj _ e
  split_ifs with h
  · obtain ⟨e, e'⟩ := (hS _).1 h.choose_spec
    rw [hit _ e]
    refine ⟨by simpa using (p.act_name hb ..).2 e', ?_⟩
    rintro _ ⟨⟩ k; rfl
  · refine ⟨⟨fun a' => ?_, fun e => absurd rfl e⟩, nofun⟩
    by_cases h' : ∃ o, 𝓛.ψ p.key o = (g, a)
    · obtain ⟨o, e⟩ := h'
      rw [hit o e] at a'
      exact absurd ⟨o, (hS o).2 ⟨e, (p.act_name hb ..).1 a'⟩⟩ h
    · exact absurd ((moved_miss _ h').symm.trans a'.1) zero_ne_one

lemma carries_itemRecord (c : Fin (𝓛.H + 1)) (g : Bits 𝓛.T) (i : 𝓛.CellPairCheckItem) :
    𝓛.Carries c (𝓛.itemRecord c (p.raw g) g (p.arr g) i) (p.item c g i) := by
  rcases i with s | q | r | u
  · simp only [CellLayout.Carries, CellLayout.Act, CellLayout.itemRecord, CellLayout.slotRec, raw, item, Sum.elim_inl, Sum.elim_inr]
    rcases p.src (g, c, s.1) s.2 with _ | n <;> simp
  · simp only [CellLayout.itemRecord, item, Sum.elim_inr, Sum.elim_inl]
    exact carries_arr_dite hb ok hψ c g (.inl (c, q)) fun o => ⟨fun e => ⟨e, (keyValue_cellOf hb ok o c).1
      ((hψ p.key (card_key_eq_le hb ok) (key_lt hb ok)).2 o g _ e)⟩, And.left⟩
  · simp only [CellLayout.itemRecord, item, Sum.elim_inr, Sum.elim_inl]
    exact carries_arr_dite hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [CellLayout.Carries, CellLayout.itemRecord, item, Sum.elim_inr, p.act_name hb]
    split_ifs with e
    · refine ⟨by simp [e], ?_⟩
      rintro _ ⟨⟩ k; rfl
    · simp [e]
end SlotAssignment

end
end AbcFoundations.Diagonal
