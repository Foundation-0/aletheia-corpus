module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Defs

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

lemma pairCheck_iff_named_items {J N T V : Type} (nm : J → Option N) (lf : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {ro : J → F} {tg : J → T} {vl : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → ro i = ind (lf i))
    (htg : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (lf i ↔ lf k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (lf k ↔ ¬ lf i))
    (hval : ∀ i n, nm i = some n → ¬ lf i → vl i = val n) :
    PrP ac ro tg vl ↔ ∀ i n, nm i = some n → lf i → vl i = val n := by
  have same : ∀ i k n, nm i = some n → ac k → tg i = tg k → nm k = some n := fun i k n hi hk e => by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
    rw [htg i n hi, htg k m hm] at e
    rw [hm, hcd e]
  have act : ∀ i n, nm i = some n → ac i := fun i n hi => (hac i).2 (by simp [hi])
  constructor
  · intro h i n hi li
    obtain ⟨j, aj, e, r, v, -⟩ := h i (act i n hi)
    have hj := same i j n hi aj e
    rw [hro i n hi, hro j n hj] at r
    exact v.trans (hval j n hj fun lj => r (ind_congr (iff_of_true li lj)))
  · intro h i ai
    have all : ∀ k n, nm k = some n → vl k = val n := fun k n hk => by
      by_cases lk : lf k
      exacts [h k n hk lk, hval k n hk lk]
    obtain ⟨n, hi⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 ai)
    obtain ⟨j, hj, lj⟩ := hex i n hi
    refine ⟨j, act j n hj, by rw [htg i n hi, htg j n hj], ?_, by rw [all i n hi, all j n hj], fun k ak e => ?_⟩
    · rw [hro i n hi, hro j n hj]
      by_cases li : lf i <;> simp [lj, li]
    · have hk := same i k n hi ak e
      by_cases lk : lf k ↔ lf i
      · exact .inl (huniq k i n hk hi lk)
      · exact .inr (huniq k j n hk hj (by tauto))

lemma moved_apply {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    moved (fun _ => 1) ν v (ν j) = v j := by
  simp only [moved, true_and, hν.eq_iff, sum_ind']

lemma CellLayout.code_injective (𝓛 : CellLayout) : 𝓛.code.Injective := fun n m h =>
  Prod.ext (funext fun t => congrFun h (.inl t)) (𝓛.cn.injective (funext fun t => congrFun h (.inr t)))

namespace SlotAssignment
variable {𝓛 : CellLayout} {p : SlotAssignment 𝓛}

lemma cellOf_eq_some (hp : p.IsBalancedSlotAssignment) {n : 𝓛.SlotSourceLabel} {c : Fin (𝓛.H + 1)} :
    p.cellOf n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold cellOf
  constructor
  · intro h
    split_ifs at h with hn
    obtain rfl := Option.some.inj h
    exact ⟨_, _, _, hn.choose_spec⟩
  · rintro ⟨g, k, s, h⟩
    have hn : ∃ s : 𝓛.WindowIndex₃ × 𝓛.Sl, p.src s.1 s.2 = some n := ⟨((g, c, k), s), h⟩
    rw [dite_eq_left hn, (hp.1 n _ _ _ _ hn.choose_spec h).1]

lemma nv_key_eq_iff_cellOf (hp : p.IsBalancedSlotAssignment) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : Bits 𝓛.T × 𝓛.StrandWordIndex) (c : Fin (𝓛.H + 1)) :
    nv (p.key o) = c ↔ p.cellOf (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [key, hd, Option.elim_some, nv_vn_of_lt_two_pow (d.2.trans_le hb), Option.some_inj, Fin.val_inj]

structure Placed (p : SlotAssignment 𝓛) : Prop where
  inj : (𝓛.ψ p.key).Injective
  cell : ∀ o g q, 𝓛.ψ p.key o = (g, .inl q) → p.cellOf (o.1, .inl o.2) = some q.1

lemma placed (hp : p.IsBalancedSlotAssignment) (hψ : 𝓛.IsValidPlacement) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.Placed := by
  obtain ⟨h1, h2⟩ := hψ p.key (fun c => by simpa only [nv_key_eq_iff_cellOf hp hb] using hp.2.2.2.2 c) fun o => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
    rw [(nv_key_eq_iff_cellOf hp hb o d).2 hd]
    exact d.2
  exact ⟨h1, fun o g q h => (nv_key_eq_iff_cellOf hp hb o q.1).1 (h2 o g q h)⟩

variable {c : Fin (𝓛.H + 1)} {g : Bits 𝓛.T} {n : 𝓛.SlotSourceLabel}

lemma item_inl_eq_src {s : 𝓛.Wc × 𝓛.Sl} : p.item c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma item_place_eq_some_iff (hψ : p.Placed) {q : Fin 𝓛.π} : p.item c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.key o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [item, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec, Option.some.inj e⟩, fun ⟨o, ho, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, _⟩ => h ⟨o, ho⟩

lemma item_inr_inr_inl_eq_some_iff (hψ : p.Placed) {r : Fin 𝓛.Rm} : p.item c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.key o = (g, .inr r) ∧ p.cellOf (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [item, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, Option.some.inj e⟩, fun ⟨o, ho, _, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.1.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, hc, _⟩ => h ⟨o, ho, hc⟩

lemma item_bus_eq_some_iff {u : Fin 𝓛.Rt × Bool ⊕ Fin 𝓛.qa} : p.item c g (.inr (.inr (.inr u))) = some n ↔
    p.cellOf (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [item, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def home (p : SlotAssignment 𝓛) (n : 𝓛.SlotSourceLabel) : Bits 𝓛.T × 𝓛.CellPairCheckItem :=
  n.2.elim (fun q => ((𝓛.ψ p.key (n.1, q)).1, .inr ((𝓛.ψ p.key (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma not_home_isLeft : ¬ (p.home n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [home]

lemma item_eq_some_iff_home (hψ : p.Placed) {i : Bits 𝓛.T × 𝓛.CellPairCheckItem} (hi : ¬ i.2.isLeft) :
    p.item c i.1 i.2 = some n ↔ i = p.home n ∧ p.cellOf n = some c := by
  constructor
  · obtain ⟨g, s | q | r | u⟩ := i
    · simp at hi
    · intro h
      obtain ⟨o, ho, rfl⟩ := (item_place_eq_some_iff hψ).1 h
      exact ⟨by simp [home, ho], hψ.cell o g _ ho⟩
    · intro h
      obtain ⟨o, ho, hc, rfl⟩ := (item_inr_inr_inl_eq_some_iff hψ).1 h
      exact ⟨by simp [home, ho], hc⟩
    · intro h
      obtain ⟨hc, rfl⟩ := item_bus_eq_some_iff.1 h
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, q | u⟩ := n
    · rcases ho : 𝓛.ψ p.key (g, q) with ⟨g', ⟨d, q'⟩ | r⟩ <;> simp only [home, Sum.elim_inl, ho]
      · obtain rfl : d = c := Option.some.inj ((hψ.cell _ _ _ ho).symm.trans hc)
        exact (item_place_eq_some_iff hψ).2 ⟨_, ho, rfl⟩
      · exact (item_inr_inr_inl_eq_some_iff hψ).2 ⟨_, ho, hc, rfl⟩
    · exact item_bus_eq_some_iff.2 ⟨hc, rfl⟩

lemma item_eq_of_same_role (hp : p.IsBalancedSlotAssignment) (hψ : p.Placed) (i k : Bits 𝓛.T × 𝓛.CellPairCheckItem) (hi : p.item c i.1 i.2 = some n)
    (hk : p.item c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    obtain ⟨g', s' | u⟩ := k
    swap; · simp at e
    obtain ⟨e1, e2⟩ := hp.1 n _ _ _ _ hi hk
    simp only [Prod.mk.injEq, true_and] at e1
    exact Prod.ext e1.1 (congrArg Sum.inl (Prod.ext e1.2 e2))
  · exact ((item_eq_some_iff_home hψ li).1 hi).1.trans ((item_eq_some_iff_home hψ (mt e.2 li)).1 hk).1.symm

lemma exists_item_of_other_role (hp : p.IsBalancedSlotAssignment) (hψ : p.Placed) (i : Bits 𝓛.T × 𝓛.CellPairCheckItem) (hi : p.item c i.1 i.2 = some n) :
    ∃ k : Bits 𝓛.T × 𝓛.CellPairCheckItem, p.item c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    refine ⟨p.home n, (item_eq_some_iff_home hψ not_home_isLeft).2 ⟨rfl, (cellOf_eq_some hp).2 ⟨_, _, _, hi⟩⟩, ?_⟩
    exact iff_of_false not_home_isLeft (not_not.2 li)
  · obtain ⟨g, k, s, h⟩ := (cellOf_eq_some hp).1 ((item_eq_some_iff_home hψ li).1 hi).2
    exact ⟨(g, .inl (k, s)), h, iff_of_true rfl li⟩
end SlotAssignment

end
end AbcFoundations.Diagonal
