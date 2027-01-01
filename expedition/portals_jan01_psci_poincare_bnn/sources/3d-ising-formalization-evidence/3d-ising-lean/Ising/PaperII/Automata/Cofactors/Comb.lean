import Ising.PaperII.Automata.Cofactors.Definitions

/-!
# Stage AI: combinatorics of the crossing-number Pfaffian

Basic facts about `cubAI_pfOn` and `cubAI_Pf` (file `CubAIDefs`), proved directly from the
crossing-number definition of the paper (Definition `mod:def-matchings`, tex l.1933-1957).

* `cubAI_matchingsOn_univ`, `cubAI_Pf_eq_pfOn`: the Pfaffian is the restriction Pfaffian on
  `univ`;
* `cubAI_pfOn_empty`, `cubAI_pfOn_pair`, `cubAI_pfOn_odd`: small and odd sets;
* `cubAI_sum_matchingsOn_edge`: the matchings of `S` containing a prescribed pair `{a < b}`
  correspond to the matchings of `S \ {a, b}`, and the crossing sign changes by
  `(-1)^{#{w ∈ S : a < w < b}}` (the edges crossing `{a, b}` are the edges with exactly one
  endpoint strictly between `a` and `b`; the other points between `a` and `b` come in pairs);
* `cubAI_pfOn_insert`: the expansion of `Pf(A_{S ∪ {a}})` along the row of `a`;
* `cubAI_pfOn_insert_pos`, `cubAI_pfOn_alien`: the same expansion for skew-symmetric `A` written
  with the signs `(-1)^{#{s ∈ S : s < j}}`, and its alien-row companion (expansion of a row
  `a ∈ S` against the complementary Pfaffians of `S` vanishes);
* `cubAI_Pf_succ_succ`: the first-row expansion over `Fin (k + 2)` (the paper's l.1959-1966);
* `cubAI_Pf_submatrix_strictMono`: the Pfaffian of a submatrix along a strictly monotone map is
  the restriction Pfaffian on its image;
* `cubAI_Pf_map`, `cubAI_pfOn_map`: Pfaffians commute with ring homomorphisms.

Proof outline. The helpers `cubAI_cb_*` give a membership API for `cubAI_matchingsOn`, the
crossing number as a double sum of indicators (`cubAI_cb_cr_eq_sum`) and its change under adding
a pair (`cubAI_cb_cr_insert`); a pair `{u < v}` disjoint from `{a < b}` crosses it in an odd
number of orientations iff an odd number of `u, v` lies strictly between `a` and `b`
(`cubAI_cb_cross_parity`), and the points of `S \ {a, b}` between `a` and `b` are counted pair by
pair through a perfect matching (`cubAI_cb_card_filter_eq_sum`). The alien expansion pairs the
terms `(j, k)`, `(k, j)` of a double sum by the involution `(j, k) ↦ (k, j)`, whose terms cancel
(no division by two is used).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]

omit [Fintype V] in
/-- In a linear order, every unordered pair is `s(e.inf, e.sup)`. -/
theorem cubAI_cb_mk_inf_sup (e : Sym2 V) : s(e.inf, e.sup) = e := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases le_total x y with h | h
    · simp [h]
    · simp [h, Sym2.eq_swap]

omit [Fintype V] in
/-- A point lies in a pair iff it is its lower or its upper endpoint. -/
theorem cubAI_cb_mem_iff (e : Sym2 V) (x : V) : x ∈ e ↔ x = e.inf ∨ x = e.sup := by
  conv_lhs => rw [← cubAI_cb_mk_inf_sup e]
  exact Sym2.mem_iff

omit [Fintype V] in
/-- A pair is non-diagonal iff its lower endpoint is strictly below its upper endpoint. -/
theorem cubAI_cb_not_isDiag_iff (e : Sym2 V) : ¬ e.IsDiag ↔ e.inf < e.sup := by
  conv_lhs => rw [← cubAI_cb_mk_inf_sup e]
  rw [Sym2.mk_isDiag_iff, lt_iff_le_and_ne]
  exact ⟨fun h ↦ ⟨Sym2.inf_le_sup e, h⟩, fun h ↦ h.2⟩

omit [Fintype V] in
/-- For `a < b` the pair `s(a, b)` has lower endpoint `a`. -/
theorem cubAI_cb_inf_of_lt {a b : V} (h : a < b) : s(a, b).inf = a := by
  simp [h.le]

omit [Fintype V] in
/-- For `a < b` the pair `s(a, b)` has upper endpoint `b`. -/
theorem cubAI_cb_sup_of_lt {a b : V} (h : a < b) : s(a, b).sup = b := by
  simp [h.le]

/-- Membership in `cubAI_matchingsOn S`: the pairs lie in `S`, none is diagonal, and every
point of `S` lies in exactly one pair. -/
theorem cubAI_cb_mem_matchingsOn {S : Finset V} {M : Finset (Sym2 V)} :
    M ∈ cubAI_matchingsOn S ↔ M ⊆ S.sym2 ∧ (∀ e ∈ M, ¬ e.IsDiag) ∧
      ∀ i ∈ S, (M.filter fun e ↦ i ∈ e).card = 1 := by
  simp only [cubAI_matchingsOn, mem_filter, mem_powerset]

/-- Both endpoints of a pair of a perfect matching of `S` lie in `S`. -/
theorem cubAI_cb_mem_of_mem {S : Finset V} {M : Finset (Sym2 V)}
    (hM : M ∈ cubAI_matchingsOn S) {e : Sym2 V} (he : e ∈ M) {x : V} (hx : x ∈ e) : x ∈ S :=
  mem_sym2_iff.mp ((cubAI_cb_mem_matchingsOn.mp hM).1 he) x hx

/-- Two pairs of a perfect matching sharing a point are equal. -/
theorem cubAI_cb_eq_of_mem {S : Finset V} {M : Finset (Sym2 V)}
    (hM : M ∈ cubAI_matchingsOn S) {e f : Sym2 V} (he : e ∈ M) (hf : f ∈ M) {x : V}
    (hxe : x ∈ e) (hxf : x ∈ f) : e = f := by
  have h1 := (cubAI_cb_mem_matchingsOn.mp hM).2.2 x (cubAI_cb_mem_of_mem hM he hxe)
  exact card_le_one.mp h1.le e (mem_filter.mpr ⟨he, hxe⟩) f (mem_filter.mpr ⟨hf, hxf⟩)

/-- A perfect matching of `(S \ {a}) \ {b}` has no pair through `a` or `b`. -/
theorem cubAI_cb_not_mem_of_erase {S : Finset V} {a b : V} {M : Finset (Sym2 V)}
    (hM : M ∈ cubAI_matchingsOn ((S.erase a).erase b)) {f : Sym2 V} (hf : f ∈ M) :
    a ∉ f ∧ b ∉ f := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := cubAI_cb_mem_of_mem hM hf h
    simp at this
  · have := cubAI_cb_mem_of_mem hM hf h
    simp at this

/-- Removing the pair `s(a, b)` from a perfect matching of `S` containing it gives a perfect
matching of `S \ {a, b}`. -/
theorem cubAI_cb_erase_mem {S : Finset V} {a b : V} {M : Finset (Sym2 V)}
    (hM : M ∈ cubAI_matchingsOn S) (he : s(a, b) ∈ M) :
    M.erase s(a, b) ∈ cubAI_matchingsOn ((S.erase a).erase b) := by
  obtain ⟨hsub, hdiag, hone⟩ := cubAI_cb_mem_matchingsOn.mp hM
  have hab' : ∀ f ∈ M, f ≠ s(a, b) → a ∉ f ∧ b ∉ f := by
    intro f hf hne
    exact ⟨fun h ↦ hne (cubAI_cb_eq_of_mem hM hf he h (Sym2.mem_mk_left a b)),
      fun h ↦ hne (cubAI_cb_eq_of_mem hM hf he h (Sym2.mem_mk_right a b))⟩
  refine cubAI_cb_mem_matchingsOn.mpr ⟨?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨hne, hfM⟩ := mem_erase.mp hf
    rw [mem_sym2_iff]
    intro x hx
    have hxS := mem_sym2_iff.mp (hsub hfM) x hx
    obtain ⟨h1, h2⟩ := hab' f hfM hne
    simp only [mem_erase]
    exact ⟨fun h ↦ h2 (h ▸ hx), fun h ↦ h1 (h ▸ hx), hxS⟩
  · intro f hf
    exact hdiag f (mem_of_mem_erase hf)
  · intro i hi
    simp only [mem_erase] at hi
    obtain ⟨hib, hia, hiS⟩ := hi
    rw [filter_erase, erase_eq_of_notMem]
    · exact hone i hiS
    · simp only [mem_filter, not_and, Sym2.mem_iff]
      intro _ h
      rcases h with h | h
      exacts [hia h, hib h]

/-- Adding the pair `s(a, b)` (`a ≠ b`, both in `S`) to a perfect matching of `S \ {a, b}` gives
a perfect matching of `S`. -/
theorem cubAI_cb_insert_mem {S : Finset V} {a b : V} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    {M : Finset (Sym2 V)} (hM : M ∈ cubAI_matchingsOn ((S.erase a).erase b)) :
    insert s(a, b) M ∈ cubAI_matchingsOn S := by
  obtain ⟨hsub, hdiag, hone⟩ := cubAI_cb_mem_matchingsOn.mp hM
  refine cubAI_cb_mem_matchingsOn.mpr ⟨?_, ?_, ?_⟩
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · rw [mem_sym2_iff]
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · have h1 := hsub hf
      rw [mem_sym2_iff] at h1 ⊢
      intro x hx
      exact mem_of_mem_erase (mem_of_mem_erase (h1 x hx))
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · rw [Sym2.mk_isDiag_iff]
      exact hab
    · exact hdiag f hf
  · intro i hi
    rw [filter_insert]
    by_cases hi' : i = a ∨ i = b
    · have h1 : i ∈ s(a, b) := Sym2.mem_iff.mpr hi'
      have h2 : M.filter (fun e ↦ i ∈ e) = ∅ := by
        rw [filter_eq_empty_iff]
        intro f hf
        rcases hi' with rfl | rfl
        exacts [(cubAI_cb_not_mem_of_erase hM hf).1, (cubAI_cb_not_mem_of_erase hM hf).2]
      simp [h1, h2]
    · have h1 : i ∉ s(a, b) := fun h ↦ hi' (Sym2.mem_iff.mp h)
      have hi2 : i ∈ (S.erase a).erase b := by
        simp only [mem_erase]
        push Not at hi'
        exact ⟨hi'.2, hi'.1, hi⟩
      simp only [h1, ↓reduceIte]
      exact hone i hi2

omit [Fintype V] in
/-- The crossing number as a double sum of indicators. -/
theorem cubAI_cb_cr_eq_sum (M : Finset (Sym2 V)) : cubAI_cr M = ∑ x ∈ M, ∑ y ∈ M,
    if x.inf < y.inf ∧ y.inf < x.sup ∧ x.sup < y.sup then 1 else 0 := by
  rw [cubAI_cr, card_filter, sum_product]

omit [Fintype V] in
/-- Adding a pair `e ∉ M` adds to the crossing number the number of pairs of `M` crossing `e`. -/
theorem cubAI_cb_cr_insert {e : Sym2 V} {M : Finset (Sym2 V)} (he : e ∉ M) :
    cubAI_cr (insert e M) = cubAI_cr M + ∑ f ∈ M,
      ((if e.inf < f.inf ∧ f.inf < e.sup ∧ e.sup < f.sup then 1 else 0) +
        (if f.inf < e.inf ∧ e.inf < f.sup ∧ f.sup < e.sup then 1 else 0)) := by
  simp only [cubAI_cb_cr_eq_sum, sum_insert he, lt_irrefl, false_and, ↓reduceIte, zero_add,
    sum_add_distrib]
  ring

omit [Fintype V] in
/-- Parity of the crossings of `{a < b}` with a disjoint pair `{u < v}`: the number of
orientations in which they cross has the parity of the number of endpoints `u, v` strictly
between `a` and `b`. -/
theorem cubAI_cb_cross_parity {a b u v : V} (hab : a < b) (huv : u < v) (hua : u ≠ a)
    (hub : u ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    (-1 : R) ^ ((if a < u ∧ u < b ∧ b < v then 1 else 0) +
        (if u < a ∧ a < v ∧ v < b then 1 else 0)) =
      (-1) ^ ((if a < u ∧ u < b then 1 else 0) + (if a < v ∧ v < b then 1 else 0)) := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two
    (n := (if a < u ∧ u < b then 1 else 0) + (if a < v ∧ v < b then 1 else 0))]
  congr 1
  rcases lt_or_gt_of_ne hua with h1 | h1 <;> rcases lt_or_gt_of_ne hub with h2 | h2 <;>
    rcases lt_or_gt_of_ne hva with h3 | h3 <;> rcases lt_or_gt_of_ne hvb with h4 | h4 <;>
    first | (exfalso; order) | simp [h1, h2, h3, h4, h1.not_gt, h2.not_gt, h3.not_gt, h4.not_gt]

/-- Counting the points of `S` with a property `p` through a perfect matching `M` of `S`: each
pair contributes its endpoints having the property. -/
theorem cubAI_cb_card_filter_eq_sum {S : Finset V} {M : Finset (Sym2 V)}
    (hM : M ∈ cubAI_matchingsOn S) (p : V → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ f ∈ M, ((if p f.inf then 1 else 0) + (if p f.sup then 1 else 0)) := by
  obtain ⟨hsub, hdiag, hone⟩ := cubAI_cb_mem_matchingsOn.mp hM
  calc (S.filter p).card = ∑ w ∈ S.filter p, (M.filter fun e ↦ w ∈ e).card := by
        rw [card_eq_sum_ones]
        exact sum_congr rfl fun w hw ↦ (hone w (mem_filter.mp hw).1).symm
    _ = ∑ w ∈ S.filter p, ∑ f ∈ M, if w ∈ f then 1 else 0 := by simp only [card_filter]
    _ = ∑ f ∈ M, ∑ w ∈ S.filter p, if w ∈ f then 1 else 0 := sum_comm
    _ = ∑ f ∈ M, ((if p f.inf then 1 else 0) + (if p f.sup then 1 else 0)) := by
        refine sum_congr rfl fun f hf ↦ ?_
        rw [← card_filter, filter_filter]
        have hlt := (cubAI_cb_not_isDiag_iff f).mp (hdiag f hf)
        have hS := mem_sym2_iff.mp (hsub hf)
        have hset : S.filter (fun w ↦ p w ∧ w ∈ f) = ({f.inf, f.sup} : Finset V).filter p := by
          ext w
          simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨_, hp, hw⟩
            exact ⟨(cubAI_cb_mem_iff f w).mp hw, hp⟩
          · rintro ⟨hw, hp⟩
            have hw' := (cubAI_cb_mem_iff f w).mpr hw
            exact ⟨hS w hw', hp, hw'⟩
        rw [hset, card_filter, sum_pair hlt.ne]

/-- **Sign of an added pair.** For `a < b` and a perfect matching `M` of `S \ {a, b}`,
`(-1)^{cr(M ∪ {a, b})} = (-1)^{#{w ∈ S : a < w < b}} (-1)^{cr M}`. -/
theorem cubAI_cb_sign_insert {S : Finset V} {a b : V} (hab : a < b) {M : Finset (Sym2 V)}
    (hM : M ∈ cubAI_matchingsOn ((S.erase a).erase b)) :
    (-1 : R) ^ cubAI_cr (insert s(a, b) M) =
      (-1) ^ (S.filter fun w ↦ a < w ∧ w < b).card * (-1) ^ cubAI_cr M := by
  have he : s(a, b) ∉ M := fun h ↦ (cubAI_cb_not_mem_of_erase hM h).1 (Sym2.mem_mk_left a b)
  rw [cubAI_cb_cr_insert he, pow_add, mul_comm]
  congr 1
  have hcard : (S.filter fun w ↦ a < w ∧ w < b) =
      ((S.erase a).erase b).filter (fun w ↦ a < w ∧ w < b) := by
    ext w
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hw, h1, h2⟩
      exact ⟨⟨h2.ne, h1.ne', hw⟩, h1, h2⟩
    · rintro ⟨⟨_, _, hw⟩, h⟩
      exact ⟨hw, h⟩
  rw [hcard, cubAI_cb_card_filter_eq_sum hM, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun f hf ↦ ?_
  rw [cubAI_cb_inf_of_lt hab, cubAI_cb_sup_of_lt hab]
  obtain ⟨hfa, hfb⟩ := cubAI_cb_not_mem_of_erase hM hf
  have hlt := (cubAI_cb_not_isDiag_iff f).mp ((cubAI_cb_mem_matchingsOn.mp hM).2.1 f hf)
  rw [cubAI_cb_mem_iff] at hfa hfb
  push Not at hfa hfb
  exact cubAI_cb_cross_parity hab hlt hfa.1.symm hfb.1.symm hfa.2.symm hfb.2.symm

/-- The perfect matchings of the complete graph on `univ` are the library's perfect matchings
`evenDetMatchings V`. -/
theorem cubAI_matchingsOn_univ : cubAI_matchingsOn (univ : Finset V) = evenDetMatchings V := by
  ext M
  rw [cubAI_cb_mem_matchingsOn]
  simp only [evenDetMatchings, mem_filter, mem_univ, true_and, forall_const]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun e _ ↦ mem_sym2_iff.mpr fun _ _ ↦ mem_univ _, h⟩⟩

/-- The Pfaffian is the restriction Pfaffian on `univ`. -/
theorem cubAI_Pf_eq_pfOn (A : Matrix V V R) : cubAI_Pf A = cubAI_pfOn A univ := by
  rw [cubAI_Pf, cubAI_pfOn, cubAI_matchingsOn_univ]

/-- The Pfaffian of the empty restriction is `1`. -/
theorem cubAI_pfOn_empty (A : Matrix V V R) : cubAI_pfOn A ∅ = 1 := by
  simp [cubAI_pfOn, cubAI_matchingsOn, cubAI_cr, filter_singleton]

/-- Matchings through a prescribed pair `{a < b}` of `S`: the signed sum of a weight `g` over the
perfect matchings of `S` containing `{a, b}` is `(-1)^{#{w ∈ S : a < w < b}}` times the signed
sum of `g (insert {a, b} M)` over the perfect matchings `M` of `S \ {a, b}` (the bijection is
`M ↦ M \ {{a, b}}`, the sign change is `cubAI_cb_sign_insert`). -/
theorem cubAI_cb_edge_sum (S : Finset V) {a b : V} (hab : a < b) (ha : a ∈ S)
    (hb : b ∈ S) (g : Finset (Sym2 V) → R) :
    ∑ M ∈ (cubAI_matchingsOn S).filter (fun M ↦ s(a, b) ∈ M), (-1) ^ cubAI_cr M * g M =
      (-1) ^ (S.filter fun w ↦ a < w ∧ w < b).card *
        ∑ M ∈ cubAI_matchingsOn ((S.erase a).erase b),
          (-1) ^ cubAI_cr M * g (insert s(a, b) M) := by
  rw [mul_sum]
  symm
  refine sum_nbij' (insert s(a, b)) (fun M ↦ M.erase s(a, b)) ?_ ?_ ?_ ?_ ?_
  · intro M hM
    exact mem_filter.mpr ⟨cubAI_cb_insert_mem hab.ne ha hb hM, mem_insert_self _ _⟩
  · intro M hM
    obtain ⟨hM1, hM2⟩ := mem_filter.mp hM
    exact cubAI_cb_erase_mem hM1 hM2
  · intro M hM
    exact erase_insert fun h ↦ (cubAI_cb_not_mem_of_erase hM h).1 (Sym2.mem_mk_left a b)
  · intro M hM
    exact insert_erase (mem_filter.mp hM).2
  · intro M hM
    rw [cubAI_cb_sign_insert hab hM, mul_assoc]

/-- Every perfect matching of `insert a W` contains exactly one pair `s(a, j)` with `j ∈ W`. -/
theorem cubAI_cb_card_partner {a : V} {W : Finset V} {M : Finset (Sym2 V)}
    (hM : M ∈ cubAI_matchingsOn (insert a W)) : (W.filter fun j ↦ s(a, j) ∈ M).card = 1 := by
  obtain ⟨hsub, hdiag, hone⟩ := cubAI_cb_mem_matchingsOn.mp hM
  obtain ⟨e, he⟩ := card_eq_one.mp (hone a (mem_insert_self a W))
  have heM : e ∈ M ∧ a ∈ e := mem_filter.mp (he ▸ mem_singleton_self e)
  obtain ⟨j, hej⟩ : ∃ j, s(a, j) = e := ⟨_, Sym2.other_spec heM.2⟩
  have hjW : j ∈ W := by
    have hjS : j ∈ insert a W := mem_sym2_iff.mp (hsub heM.1) j (hej ▸ Sym2.mem_mk_right a j)
    have hja : j ≠ a := by
      intro h
      apply hdiag e heM.1
      rw [← hej, h]
      exact Sym2.mk_isDiag_iff.mpr rfl
    exact (mem_insert.mp hjS).resolve_left hja
  rw [card_eq_one]
  refine ⟨j, ?_⟩
  ext k
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨_, hkM⟩
    have h1 : s(a, k) ∈ M.filter (fun e ↦ a ∈ e) := mem_filter.mpr ⟨hkM, Sym2.mem_mk_left a k⟩
    rw [he, mem_singleton, ← hej] at h1
    exact Sym2.congr_right.mp h1
  · rintro rfl
    exact ⟨hjW, hej ▸ heM.1⟩

/-- **Matchings through a prescribed pair, Pfaffian form.** For `a < b` in `S`, the part of
`Pf(A_S)` coming from the matchings containing `{a, b}` is
`(-1)^{#{w ∈ S : a < w < b}} A a b Pf(A_{S \ {a, b}})`. -/
theorem cubAI_cb_sum_edge_pf (A : Matrix V V R) (S : Finset V) {a b : V} (hab : a < b)
    (ha : a ∈ S) (hb : b ∈ S) :
    ∑ M ∈ (cubAI_matchingsOn S).filter (fun M ↦ s(a, b) ∈ M),
        (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup =
      (-1) ^ (S.filter fun w ↦ a < w ∧ w < b).card * A a b *
        cubAI_pfOn A ((S.erase a).erase b) := by
  rw [cubAI_cb_edge_sum S hab ha hb, cubAI_pfOn, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun M hM ↦ ?_
  have he : s(a, b) ∉ M := fun h ↦ (cubAI_cb_not_mem_of_erase hM h).1 (Sym2.mem_mk_left a b)
  rw [prod_insert he, cubAI_cb_inf_of_lt hab, cubAI_cb_sup_of_lt hab]
  ring

/-- Row expansion of `Pf(A_{W ∪ {a}})`, `a ∉ W`, along the row of `a`: group the matchings by
the partner `j ∈ W` of `a` and apply `cubAI_cb_sum_edge_pf` to the pair `{min a j, max a j}`. -/
theorem cubAI_cb_row_expansion (A : Matrix V V R) {a : V} {W : Finset V} (ha : a ∉ W) :
    cubAI_pfOn A (insert a W) =
      ∑ j ∈ W, (-1) ^ (W.filter fun w ↦ min a j < w ∧ w < max a j).card *
        A (min a j) (max a j) * cubAI_pfOn A (W.erase j) := by
  have key : cubAI_pfOn A (insert a W) = ∑ j ∈ W,
      ∑ M ∈ (cubAI_matchingsOn (insert a W)).filter (fun M ↦ s(a, j) ∈ M),
        (-1) ^ cubAI_cr M * ∏ e ∈ M, A e.inf e.sup := by
    rw [cubAI_pfOn]
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun M hM ↦ ?_
    rw [← sum_filter, sum_const, cubAI_cb_card_partner hM, one_smul]
  rw [key]
  refine sum_congr rfl fun j hj ↦ ?_
  have haj : a ≠ j := fun h ↦ ha (h ▸ hj)
  rcases lt_or_gt_of_ne haj with h | h
  · rw [cubAI_cb_sum_edge_pf A _ h (mem_insert_self a W) (mem_insert_of_mem hj),
      min_eq_left h.le, max_eq_right h.le, erase_insert ha, filter_insert]
    simp
  · rw [Sym2.eq_swap, cubAI_cb_sum_edge_pf A _ h (mem_insert_of_mem hj) (mem_insert_self a W),
      min_eq_right h.le, max_eq_left h.le, erase_right_comm, erase_insert ha, filter_insert]
    simp

/-- The Pfaffian of the restriction to a pair `{a, b}` with `a < b` is `A a b`. -/
theorem cubAI_pfOn_pair (A : Matrix V V R) {a b : V} (hab : a < b) :
    cubAI_pfOn A {a, b} = A a b := by
  rw [cubAI_cb_row_expansion A (by simpa using hab.ne)]
  simp [hab.le, hab.not_gt, cubAI_pfOn_empty, filter_singleton]

/-- A set of odd cardinality has no perfect matching, so its restriction Pfaffian vanishes. -/
theorem cubAI_pfOn_odd (A : Matrix V V R) {S : Finset V} (hS : Odd S.card) :
    cubAI_pfOn A S = 0 := by
  have key : ∀ n, ∀ T : Finset V, T.card = n → Odd n → cubAI_pfOn A T = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hT hn
      rw [Nat.odd_iff] at hn
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < T.card)
      rw [← insert_erase ha, cubAI_cb_row_expansion A (notMem_erase a T)]
      refine sum_eq_zero fun j hj ↦ ?_
      have h1 := card_erase_of_mem hj
      have h2 := card_erase_of_mem ha
      have h3 := card_pos.mpr ⟨j, hj⟩
      rw [ih (n - 2) (by omega) _ (by omega) (Nat.odd_iff.mpr (by omega)), mul_zero]
  exact key _ S rfl hS

/-- **Matchings through a prescribed pair.** For `a < b` in `S` and any weight `g` on sets of
pairs, the signed sum of `g` over the perfect matchings of `S` containing `{a, b}` equals
`(-1)^{#{w ∈ S : a < w < b}}` times the signed sum of `g (insert {a, b} M)` over the perfect
matchings `M` of `S \ {a, b}`. -/
theorem cubAI_sum_matchingsOn_edge (S : Finset V) {a b : V} (hab : a < b) (ha : a ∈ S)
    (hb : b ∈ S) (g : Finset (Sym2 V) → R) :
    ∑ M ∈ (cubAI_matchingsOn S).filter (fun M ↦ s(a, b) ∈ M), (-1) ^ cubAI_cr M * g M =
      (-1) ^ (S.filter fun w ↦ a < w ∧ w < b).card *
        ∑ M ∈ cubAI_matchingsOn ((S.erase a).erase b),
          (-1) ^ cubAI_cr M * g (insert s(a, b) M) := by
  exact cubAI_cb_edge_sum S hab ha hb g

/-- **Row expansion.** For `a ∉ W`,
`Pf(A_{W ∪ {a}}) = ∑_{j ∈ W} (-1)^{#{w ∈ W strictly between a and j}} A_{min, max} Pf(A_{W \ j})`,
where `A_{min, max} = A (min a j) (max a j)` is the entry above the diagonal. -/
theorem cubAI_pfOn_insert (A : Matrix V V R) {a : V} {W : Finset V} (ha : a ∉ W) :
    cubAI_pfOn A (insert a W) =
      ∑ j ∈ W, (-1) ^ (W.filter fun w ↦ min a j < w ∧ w < max a j).card *
        A (min a j) (max a j) * cubAI_pfOn A (W.erase j) := by
  exact cubAI_cb_row_expansion A ha

omit [Fintype V] in
/-- Removing a point `x ∈ S` lowers `#{s ∈ S : s < y}` by one if `x < y`, and keeps it
otherwise. -/
theorem cubAI_cb_pos_erase {S : Finset V} {x : V} (hx : x ∈ S) (y : V) :
    cubAI_pos S y = cubAI_pos (S.erase x) y + if x < y then 1 else 0 := by
  unfold cubAI_pos
  rw [filter_erase]
  by_cases h : x < y
  · have hxf : x ∈ S.filter fun s ↦ s < y := mem_filter.mpr ⟨hx, h⟩
    have h1 := card_erase_of_mem hxf
    have h2 := card_pos.mpr ⟨x, hxf⟩
    simp only [h, ↓reduceIte]
    omega
  · rw [erase_eq_of_notMem (by simp [h])]
    simp [h]

omit [Fintype V] in
/-- For distinct `x, y` exactly one of `x < y`, `y < x` holds. -/
theorem cubAI_cb_ind_lt_add {x y : V} (h : x ≠ y) :
    ((if x < y then 1 else 0) + if y < x then 1 else 0 : ℕ) = 1 := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, h.not_gt]

omit [Fintype V] in
/-- For `a ∉ W` and `a < j`: `pos_W j = pos_W a + #{w ∈ W : a < w < j}`. -/
theorem cubAI_cb_pos_split_lt {a j : V} {W : Finset V} (ha : a ∉ W) (h : a < j) :
    cubAI_pos W j = cubAI_pos W a + (W.filter fun w ↦ a < w ∧ w < j).card := by
  unfold cubAI_pos
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun w hw ↦ ?_
  have hwa : w ≠ a := fun h' ↦ ha (h' ▸ hw)
  rcases lt_or_gt_of_ne hwa with h1 | h1 <;> rcases lt_or_ge w j with h2 | h2 <;>
    first | (exfalso; order) | simp [h1, h2, h1.not_gt, h2.not_gt]

omit [Fintype V] in
/-- For `j ∈ W` and `j < a`: `pos_W a = pos_W j + #{w ∈ W : j < w < a} + 1`. -/
theorem cubAI_cb_pos_split_gt {a j : V} {W : Finset V} (hj : j ∈ W) (h : j < a) :
    cubAI_pos W a = cubAI_pos W j + (W.filter fun w ↦ j < w ∧ w < a).card + 1 := by
  unfold cubAI_pos
  have h1 : ∑ w ∈ W, (if w = j then 1 else 0 : ℕ) = 1 := by
    rw [sum_ite_eq']
    simp [hj]
  rw [card_filter, card_filter, card_filter, ← h1, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun w _ ↦ ?_
  rcases lt_trichotomy w j with h2 | rfl | h2
  · simp [h2, h2.trans h, h2.not_gt, h2.ne]
  · simp [h, hj]
  · rcases lt_or_ge w a with h3 | h3
    · simp [h2, h3, h2.not_gt, h2.ne']
    · simp [h2, h3.not_gt, h2.not_gt, h2.ne']

/-- **Row expansion, sign form.** For skew-symmetric `A` and `a ∉ W`,
`(-1)^{pos_W a} Pf(A_{W ∪ {a}}) = ∑_{j ∈ W} A a j (-1)^{pos_W j} Pf(A_{W \ j})`, where
`pos_W j = #{w ∈ W : w < j}`. -/
theorem cubAI_pfOn_insert_pos (A : Matrix V V R) (hA : cubAI_IsAlt A) {a : V} {W : Finset V}
    (ha : a ∉ W) :
    (-1) ^ cubAI_pos W a * cubAI_pfOn A (insert a W) =
      ∑ j ∈ W, A a j * ((-1) ^ cubAI_pos W j * cubAI_pfOn A (W.erase j)) := by
  rw [cubAI_pfOn_insert A ha, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have haj : a ≠ j := fun h ↦ ha (h ▸ hj)
  rcases lt_or_gt_of_ne haj with h | h
  · rw [min_eq_left h.le, max_eq_right h.le, cubAI_cb_pos_split_lt ha h, pow_add]
    ring
  · rw [min_eq_right h.le, max_eq_left h.le, hA.1 a j, cubAI_cb_pos_split_gt hj h, pow_add,
      pow_add]
    have h2 : (-1 : R) ^ (W.filter fun w ↦ j < w ∧ w < a).card *
        (-1) ^ (W.filter fun w ↦ j < w ∧ w < a).card = 1 := by
      rw [← mul_pow]
      simp
    linear_combination ((-1 : R) ^ cubAI_pos W j * A a j * cubAI_pfOn A (W.erase j)) * h2

/-- Two powers of `-1` with exponents of odd sum add up to zero. -/
theorem cubAI_cb_neg_one_pow_add {m n : ℕ} (h : (m + n) % 2 = 1) :
    (-1 : R) ^ m + (-1) ^ n = 0 := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := n)]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hn : n % 2 = 1 := by omega
    rw [hm, hn]
    ring
  · have hn : n % 2 = 0 := by omega
    rw [hm, hn]
    ring

/-- **Alien row expansion.** For skew-symmetric `A` with zero diagonal and `a ∈ W`,
`∑_{j ∈ W} A a j (-1)^{pos_W j} Pf(A_{W \ j}) = 0`. -/
theorem cubAI_pfOn_alien (A : Matrix V V R) (hA : cubAI_IsAlt A) {a : V} {W : Finset V}
    (ha : a ∈ W) :
    ∑ j ∈ W, A a j * ((-1) ^ cubAI_pos W j * cubAI_pfOn A (W.erase j)) = 0 := by
  rw [← add_sum_erase W _ ha, hA.2 a, zero_mul, zero_add]
  set T := W.erase a with hT
  set F : V → V → R := fun j k ↦ A a j * A a k *
    (-1) ^ (cubAI_pos W j + cubAI_pos (T.erase j) a + cubAI_pos (T.erase j) k) *
      cubAI_pfOn A ((T.erase j).erase k) with hF
  have hexp : ∀ j ∈ T, A a j * ((-1) ^ cubAI_pos W j * cubAI_pfOn A (W.erase j)) =
      ∑ k ∈ T.erase j, F j k := by
    intro j hj
    have haj : j ≠ a := ne_of_mem_erase hj
    have haU : a ∉ T.erase j := fun h ↦ notMem_erase a W (mem_of_mem_erase h)
    have hWj : W.erase j = insert a (T.erase j) := by
      rw [hT, erase_right_comm, insert_erase (mem_erase.mpr ⟨haj.symm, ha⟩)]
    have h1 := cubAI_pfOn_insert_pos A hA haU
    rw [← hWj] at h1
    have hsq : (-1 : R) ^ cubAI_pos (T.erase j) a * (-1) ^ cubAI_pos (T.erase j) a = 1 := by
      rw [← mul_pow]
      simp
    have h2 : cubAI_pfOn A (W.erase j) = (-1) ^ cubAI_pos (T.erase j) a *
        ∑ k ∈ T.erase j, A a k * ((-1) ^ cubAI_pos (T.erase j) k *
          cubAI_pfOn A ((T.erase j).erase k)) := by
      rw [← h1, ← mul_assoc, hsq, one_mul]
    rw [h2, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [hF]
    rw [pow_add, pow_add]
    ring
  have hprod : ∑ p ∈ T.offDiag, F p.1 p.2 = ∑ j ∈ T, ∑ k ∈ T.erase j, F j k :=
    sum_finset_product _ _ _ fun p ↦ by
      simp only [mem_offDiag, mem_erase]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h3.symm, h2⟩
      · rintro ⟨h1, h3, h2⟩
        exact ⟨h1, h2, h3.symm⟩
  rw [sum_congr rfl hexp, ← hprod]
  refine sum_involution (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ hp
    rw [mem_offDiag] at hp
    obtain ⟨hj, hk, hjk⟩ := hp
    dsimp only at hj hk hjk
    simp only [hF]
    rw [erase_right_comm (s := T) (a := k) (b := j)]
    have hja : j ≠ a := ne_of_mem_erase hj
    have hka : k ≠ a := ne_of_mem_erase hk
    have q1 := cubAI_cb_pos_erase ha j
    have q2 := cubAI_cb_pos_erase ha k
    rw [← hT] at q1 q2
    have q3 := cubAI_cb_pos_erase hj a
    have q4 := cubAI_cb_pos_erase hj k
    have q5 := cubAI_cb_pos_erase hk a
    have q6 := cubAI_cb_pos_erase hk j
    have i1 := cubAI_cb_ind_lt_add hja
    have i2 := cubAI_cb_ind_lt_add hka
    have i3 := cubAI_cb_ind_lt_add hjk
    have hodd := cubAI_cb_neg_one_pow_add (R := R)
      (m := cubAI_pos W j + cubAI_pos (T.erase j) a + cubAI_pos (T.erase j) k)
      (n := cubAI_pos W k + cubAI_pos (T.erase k) a + cubAI_pos (T.erase k) j) (by omega)
    linear_combination (A a j * A a k * cubAI_pfOn A ((T.erase j).erase k)) * hodd
  · rintro ⟨j, k⟩ hp _
    obtain ⟨_, _, hjk⟩ := mem_offDiag.mp hp
    simp only [ne_eq, Prod.mk.injEq, not_and]
    exact fun h ↦ absurd h.symm hjk
  · rintro ⟨j, k⟩ hp
    obtain ⟨hj, hk, hjk⟩ := mem_offDiag.mp hp
    exact mem_offDiag.mpr ⟨hk, hj, hjk.symm⟩
  · rintro ⟨j, k⟩ _
    rfl

omit [Fintype V] in
/-- A monotone map commutes with the lower endpoint of a pair. -/
theorem cubAI_cb_map_inf {W : Type*} [LinearOrder W] {f : W → V} (hf : Monotone f)
    (e : Sym2 W) : (Sym2.map f e).inf = f e.inf := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.map_mk, Sym2.inf_mk, Sym2.inf_mk]
    exact (hf.map_min).symm

omit [Fintype V] in
/-- A monotone map commutes with the upper endpoint of a pair. -/
theorem cubAI_cb_map_sup {W : Type*} [LinearOrder W] {f : W → V} (hf : Monotone f)
    (e : Sym2 W) : (Sym2.map f e).sup = f e.sup := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.map_mk, Sym2.sup_mk, Sym2.sup_mk]
    exact (hf.map_max).symm

omit [Fintype V] [LinearOrder V] in
/-- For injective `f`, `f x` lies in the image pair `Sym2.map f e` iff `x ∈ e`. -/
theorem cubAI_cb_mem_map_iff {W : Type*} {f : W → V} (hf : Function.Injective f) (x : W)
    (e : Sym2 W) : f x ∈ Sym2.map f e ↔ x ∈ e := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rwa [← hf hyx]
  · intro h
    exact ⟨x, h, rfl⟩

omit [Fintype V] in
/-- For injective `f`, the image pairs through `f x` are the images of the pairs through `x`. -/
theorem cubAI_cb_filter_image {W : Type*} [DecidableEq W] {f : W → V}
    (hf : Function.Injective f) (M : Finset (Sym2 W)) (x : W) :
    (M.image (Sym2.map f)).filter (fun e ↦ f x ∈ e) =
      (M.filter fun e ↦ x ∈ e).image (Sym2.map f) := by
  rw [filter_image]
  congr 1
  exact filter_congr fun e _ ↦ cubAI_cb_mem_map_iff hf x e

omit [Fintype V] in
/-- A strictly monotone map preserves crossing numbers. -/
theorem cubAI_cb_cr_image {W : Type*} [LinearOrder W] {f : W → V} (hf : StrictMono f)
    (M : Finset (Sym2 W)) : cubAI_cr (M.image (Sym2.map f)) = cubAI_cr M := by
  have hinj := Sym2.map.injective hf.injective
  rw [cubAI_cb_cr_eq_sum, cubAI_cb_cr_eq_sum, sum_image fun x _ y _ h ↦ hinj h]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_image fun x _ y _ h ↦ hinj h]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [cubAI_cb_map_inf hf.monotone, cubAI_cb_map_sup hf.monotone, hf.lt_iff_lt]

/-- The image of a perfect matching of `W` under a strictly monotone `f : W → V` is a perfect
matching of the image of `f`. -/
theorem cubAI_cb_image_mem {W : Type*} [Fintype W] [LinearOrder W] {f : W → V}
    (hf : StrictMono f) {M : Finset (Sym2 W)} (hM : M ∈ evenDetMatchings W) :
    M.image (Sym2.map f) ∈ cubAI_matchingsOn (univ.image f) := by
  have hinj := Sym2.map.injective hf.injective
  simp only [evenDetMatchings, mem_filter, mem_univ, true_and] at hM
  obtain ⟨hdiag, hone⟩ := hM
  refine cubAI_cb_mem_matchingsOn.mpr ⟨?_, ?_, ?_⟩
  · intro e' he'
    obtain ⟨e, -, rfl⟩ := mem_image.mp he'
    rw [mem_sym2_iff]
    intro y hy
    obtain ⟨x, -, rfl⟩ := Sym2.mem_map.mp hy
    exact mem_image_of_mem f (mem_univ x)
  · intro e' he'
    obtain ⟨e, he, rfl⟩ := mem_image.mp he'
    rw [Sym2.isDiag_map hf.injective]
    exact hdiag e he
  · intro i hi
    obtain ⟨x, -, rfl⟩ := mem_image.mp hi
    rw [cubAI_cb_filter_image hf.injective, card_image_of_injective _ hinj]
    exact hone x

/-- Every perfect matching of the image of a strictly monotone `f : W → V` is the image of a
perfect matching of `W`. -/
theorem cubAI_cb_exists_preimage {W : Type*} [Fintype W] [LinearOrder W] {f : W → V}
    (hf : StrictMono f) {M' : Finset (Sym2 V)} (hM' : M' ∈ cubAI_matchingsOn (univ.image f)) :
    ∃ M ∈ evenDetMatchings W, M.image (Sym2.map f) = M' := by
  have hinj := Sym2.map.injective hf.injective
  obtain ⟨hsub, hdiag, hone⟩ := cubAI_cb_mem_matchingsOn.mp hM'
  have himg : (univ.filter fun e ↦ Sym2.map f e ∈ M').image (Sym2.map f) = M' := by
    ext e'
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact he
    · intro he'
      have h1 := mem_sym2_iff.mp (hsub he')
      induction e' using Sym2.ind with
      | _ u v =>
        obtain ⟨x, -, rfl⟩ := mem_image.mp (h1 u (Sym2.mem_mk_left u v))
        obtain ⟨y, -, rfl⟩ := mem_image.mp (h1 v (Sym2.mem_mk_right _ v))
        exact ⟨s(x, y), by rw [Sym2.map_mk]; exact he', Sym2.map_mk f x y⟩
  refine ⟨_, ?_, himg⟩
  simp only [evenDetMatchings, mem_filter, mem_univ, true_and]
  refine ⟨fun e he ↦ ?_, fun x ↦ ?_⟩
  · rw [← Sym2.isDiag_map hf.injective]
    exact hdiag _ he
  · rw [← card_image_of_injective _ hinj, ← cubAI_cb_filter_image hf.injective, himg]
    exact hone (f x) (mem_image_of_mem f (mem_univ x))

/-- The Pfaffian of the submatrix of `A` along a strictly monotone `f : W → V` is the
restriction Pfaffian of `A` on the image of `f`: `M ↦ M.image (Sym2.map f)` is a bijection of
perfect matchings preserving crossing numbers and weights. -/
theorem cubAI_cb_submatrix_pf {W : Type*} [Fintype W] [LinearOrder W]
    (A : Matrix V V R) (f : W → V) (hf : StrictMono f) :
    cubAI_Pf (A.submatrix f f) = cubAI_pfOn A (univ.image f) := by
  have hinj := Sym2.map.injective hf.injective
  rw [cubAI_Pf, cubAI_pfOn]
  refine sum_bij (fun M _ ↦ M.image (Sym2.map f)) (fun M hM ↦ cubAI_cb_image_mem hf hM)
    (fun M₁ _ M₂ _ h ↦ image_injective hinj h) (fun M' hM' ↦ ?_) (fun M _ ↦ ?_)
  · obtain ⟨M, hM, rfl⟩ := cubAI_cb_exists_preimage hf hM'
    exact ⟨M, hM, rfl⟩
  · rw [cubAI_cb_cr_image hf, prod_image fun x _ y _ h ↦ hinj h]
    simp only [Matrix.submatrix_apply, cubAI_cb_map_inf hf.monotone,
      cubAI_cb_map_sup hf.monotone]

/-- **First-row expansion** over `Fin (k + 2)` (paper, l.1959-1966):
`Pf A = ∑_j (-1)^j A_{0, j+1} Pf(A_{\hat 0 \widehat{j+1}})`, the minor being the submatrix on
the remaining indices in increasing order. -/
theorem cubAI_Pf_succ_succ {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) R) :
    cubAI_Pf A = ∑ j : Fin (k + 1), (-1) ^ (j : ℕ) * A 0 j.succ *
      cubAI_Pf (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)) := by
  rw [cubAI_Pf_eq_pfOn, Fin.univ_succ, cons_eq_insert, cubAI_pfOn_insert A (by simp), sum_map]
  refine sum_congr rfl fun j _ ↦ ?_
  have h0 : (0 : Fin (k + 2)) < j.succ := Fin.succ_pos j
  have hsm : StrictMono (Fin.succ ∘ j.succAbove) :=
    Fin.strictMono_succ.comp (Fin.strictMono_succAbove j)
  rw [cubAI_cb_submatrix_pf A _ hsm]
  simp only [Function.Embedding.coeFn_mk]
  rw [min_eq_left h0.le, max_eq_right h0.le]
  have hcard : ((univ.map ⟨Fin.succ, Fin.succ_injective _⟩).filter
      fun w : Fin (k + 2) ↦ 0 < w ∧ w < j.succ).card = j := by
    rw [filter_map, card_map]
    have h1 : (univ.filter ((fun w : Fin (k + 2) ↦ 0 < w ∧ w < j.succ) ∘
        (⟨Fin.succ, Fin.succ_injective _⟩ : Fin (k + 1) ↪ Fin (k + 2)))) = Iio j := by
      ext i
      simp [Fin.succ_lt_succ_iff, Fin.succ_pos]
    rw [h1, Fin.card_Iio]
  have hset : (univ.map ⟨Fin.succ, Fin.succ_injective _⟩).erase j.succ =
      univ.image (Fin.succ ∘ j.succAbove) := by
    ext w
    simp only [mem_erase, mem_map, mem_image, mem_univ, true_and, Function.comp_apply,
      Function.Embedding.coeFn_mk]
    refine Fin.cases ?_ (fun i ↦ ?_) w
    · simp [Fin.succ_ne_zero]
    · simp only [ne_eq, Fin.succ_inj, exists_eq, and_true]
      constructor
      · intro hne
        obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hne
        exact ⟨z, hz⟩
      · rintro ⟨z, rfl⟩
        exact Fin.succAbove_ne j z
  rw [hcard, hset]

/-- The Pfaffian of the submatrix of `A` along a strictly monotone map `f : W → V` is the
restriction Pfaffian of `A` on the image of `f`. -/
theorem cubAI_Pf_submatrix_strictMono {W : Type*} [Fintype W] [LinearOrder W]
    (A : Matrix V V R) (f : W → V) (hf : StrictMono f) :
    cubAI_Pf (A.submatrix f f) = cubAI_pfOn A (univ.image f) := by
  exact cubAI_cb_submatrix_pf A f hf

/-- Pfaffians commute with ring homomorphisms. -/
theorem cubAI_Pf_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix V V R) :
    f (cubAI_Pf A) = cubAI_Pf (A.map f) := by
  simp only [cubAI_Pf, map_sum, map_mul, map_pow, map_neg, map_one, map_prod, Matrix.map_apply]

/-- Restriction Pfaffians commute with ring homomorphisms. -/
theorem cubAI_pfOn_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix V V R)
    (T : Finset V) : f (cubAI_pfOn A T) = cubAI_pfOn (A.map f) T := by
  simp only [cubAI_pfOn, map_sum, map_mul, map_pow, map_neg, map_one, map_prod, Matrix.map_apply]

end Ising3D
