import Conjectures.RandomClusterRegular.SignedGraph

/-!
# Section 6 of `signed.md`: from the pinned limit to the Tutte value

The walking argument is stated for any function of the pinned set satisfying `Pinned`, and is
used both for `c > -1 - w` and, on graphs without bridges, for `c = -1 - w`.
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

variable {n : ℕ} {w c z : ℝ} {E : Finset (Sym2 (Fin n))} {Q S : Finset (Fin n)}

/-- Multiplier zero on `Q`, one elsewhere. -/
def zq (Q : Finset (Fin n)) : Fin n → ℝ := fun x => if x ∈ Q then 0 else 1

noncomputable def Zh (w c : ℝ) (E : Finset (Sym2 (Fin n))) (Q : Finset (Fin n)) : ℝ :=
  Zs w c (zq Q) univ E ∅

lemma unit_zq (Q : Finset (Fin n)) : Unit01 (zq Q) := by
  intro x
  unfold zq
  split_ifs <;> constructor <;> norm_num

lemma zq_pinned (h : pins E ⊆ Q) : ∀ x ∈ (univ : Finset (Fin n)), ∃ u ∈ (univ : Finset (Fin n)),
    (gr (E ∪ ∅)).Reachable x u ∧ zq Q u = 0 := by
  intro x _
  obtain ⟨p, pP, r⟩ := exists_pin (E := E) x
  exact ⟨p, mem_univ _, by rwa [union_empty], ite_eq_left (h pP)⟩

lemma Zh_pos (hp : Prm w c) (lo : 0 < 1 + w + c) (hw : Wf univ E) (h : pins E ⊆ Q) :
    0 < Zh w c E Q :=
  Zs_pos hp (Or.inl lo) (unit_zq Q) univ E ∅ (by rwa [union_empty]) (zq_pinned h)

lemma Zh_mono (hp : Prm w c) (lo : 0 < 1 + w + c) (hw : Wf univ E) {Q' : Finset (Fin n)} (h : pins E ⊆ Q)
    (sub : Q ⊆ Q') : Zh w c E Q ≤ Zh w c E Q' := by
  refine Zs_anti hp (Or.inl lo) (unit_zq Q) (unit_zq Q') (by rwa [union_empty]) (fun x => ?_)
    (Or.inr (zq_pinned h))
  unfold zq
  split_ifs with a b
  · exact le_rfl
  · exact zero_le_one
  · exact absurd (sub ‹x ∈ Q›) a
  · exact le_rfl

/-- Joining two pinned vertices changes no component factor. -/
lemma prod_merge {D : Finset (Sym2 (Fin n))} {u v : Fin n} (hu : u ∈ Q) (hv : v ∈ Q) :
    ∏ X ∈ comps (insert s(u, v) D) univ, phi c (zq Q) X
      = ∏ X ∈ comps D univ, phi c (zq Q) X := by
  have one : ∀ X : Finset (Fin n), ¬ Disjoint X Q → phi c (zq Q) X = 1 := by
    intro X h
    obtain ⟨x, hx, xQ⟩ := not_disjoint_iff.1 h
    have : th (zq Q) X = 0 := prod_eq_zero hx (ite_eq_left xQ)
    rw [phi, this, mul_zero, add_zero]
  have filt : ∀ K : Finset (Finset (Fin n)), ∏ X ∈ K, phi c (zq Q) X
      = ∏ X ∈ K.filter (Disjoint · Q), phi c (zq Q) X := by
    intro K
    refine (prod_filter_of_ne fun X _ h => ?_).symm
    by_contra d
    exact h (one X d)
  have sub : D ⊆ insert s(u, v) D := subset_insert _ _
  have eq : ∀ x, Disjoint (comp D x) Q → comp (insert s(u, v) D) x = comp D x := by
    intro x d
    have nr : ∀ t ∈ Q, ¬ (gr D).Reachable x t := fun t tQ r =>
      Finset.disjoint_left.1 d (mem_comp.2 r) tQ
    ext y
    rw [mem_comp, mem_comp]
    refine ⟨fun h => ?_, reach_mono sub⟩
    rcases reach_insert h with h | ⟨h | h, _⟩
    · exact h
    · exact absurd h (nr u hu)
    · exact absurd h (nr v hv)
  rw [filt, filt (comps D univ)]
  refine prod_congr ?_ fun _ _ => rfl
  ext X
  simp only [mem_filter, comps, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, rfl⟩, d⟩
    have d' : Disjoint (comp D x) Q := d.mono_left fun y hy =>
      mem_comp.2 (reach_mono sub (mem_comp.1 hy))
    exact ⟨⟨x, (eq x d').symm⟩, d⟩
  · rintro ⟨⟨x, rfl⟩, d⟩
    exact ⟨⟨x, eq x d⟩, d⟩

/-- Deletion and contraction of an edge from a pinned vertex to an unpinned one. -/
lemma Zh_dc {u v : Fin n} (hu : u ∈ Q) (he : s(u, v) ∈ E) (vQ : v ∉ Q) :
    Zh w c E (insert v Q)
        = (1 + w) * Zs w c (zq (insert v Q)) univ (E.erase s(u, v)) ∅ ∧
      Zh w c E Q = Zh w c (E.erase s(u, v)) Q
        + w * Zs w c (zq (insert v Q)) univ (E.erase s(u, v)) ∅ := by
  set E' := E.erase s(u, v) with hE'
  set τ := zq Q with hτ
  have upd : zq (insert v Q) = Function.update τ v 0 := by
    funext x
    rw [Function.update_apply]
    unfold zq at hτ ⊢
    by_cases h : x = v
    · simp [h]
    · simp [h, hτ]
  have dc : ∀ σ : Fin n → ℝ, Zs w c σ univ E ∅
      = Zs w c σ univ E' ∅ + w * Zs w c σ univ E' (insert s(u, v) ∅) := fun σ => Zg_dc he
  have merge : Zs w c (zq (insert v Q)) univ E' (insert s(u, v) ∅)
      = Zs w c (zq (insert v Q)) univ E' ∅ := by
    refine sum_congr rfl fun A _ => congrArg _ ?_
    have e : A ∪ insert s(u, v) ∅ = insert s(u, v) (A ∪ ∅) := by rw [union_insert]
    rw [e]
    exact prod_merge (mem_insert_of_mem hu) (mem_insert_self _ _)
  have same : Zs w c τ univ E' (insert s(u, v) ∅)
      = Zs w c (zq (insert v Q)) univ E' (insert s(u, v) ∅) := by
    refine sum_congr rfl fun A _ => congrArg _ (prod_congr rfl fun X hX => ?_)
    rw [upd]
    by_cases vX : v ∈ X
    swap
    · rw [phi, phi, th_update_of_notMem vX]
    have uX : u ∈ X := by
      rw [comp_of_mem_comps hX vX, mem_comp]
      refine Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 (mem_union_right _ ?_), ?_⟩)
      · rw [Sym2.eq_swap]
        exact mem_insert_self _ _
      · exact fun h => vQ (h ▸ hu)
    have a : th τ X = 0 := prod_eq_zero uX (ite_eq_left hu)
    have uv : u ≠ v := fun h => vQ (h ▸ hu)
    have b : th (Function.update τ v 0) X = 0 :=
      prod_eq_zero uX (by rw [Function.update_of_ne uv]; exact ite_eq_left hu)
    rw [phi, phi, a, b]
  set P0 := Zs w c (zq (insert v Q)) univ E' ∅ with hP0
  have big : Zh w c E (insert v Q) = (1 + w) * P0 := by
    unfold Zh
    rw [dc, merge, ← hP0]
    ring
  have small : Zh w c E Q = Zs w c τ univ E' ∅ + w * P0 := by
    unfold Zh
    rw [dc, ← hτ, same, merge]
  refine ⟨big, ?_⟩
  rw [small]
  rfl

/-- Pinning a neighbour of a pinned vertex costs a bounded factor. -/
lemma Zh_step (hp : Prm w c) (lo : 0 < 1 + w + c) (hw : Wf univ E) (hQ : pins E ⊆ Q)
    {u v : Fin n} (hu : u ∈ Q) (he : s(u, v) ∈ E) :
    Zh w c E (insert v Q) ≤ (1 + w) / (1 + w + c) * Zh w c E Q := by
  have w0 := hp.w0
  have c0 : c ≤ 0 := by linarith [hp.hi]
  have C1 : 1 ≤ (1 + w) / (1 + w + c) := (one_le_div lo).2 (by linarith)
  by_cases vQ : v ∈ Q
  · rw [insert_eq_of_mem vQ]
    exact le_mul_of_one_le_left (Zh_pos hp lo hw hQ).le C1
  obtain ⟨big, small⟩ := Zh_dc (w := w) (c := c) hu he vQ
  set E' := E.erase s(u, v) with hE'
  have w' : Wf univ (E' ∪ ∅) := by rw [union_empty]; exact hw.mono (erase_subset _ _)
  set τ := zq Q with hτ
  have upd : zq (insert v Q) = Function.update τ v 0 := by
    funext x
    rw [Function.update_apply]
    unfold zq at hτ ⊢
    by_cases h : x = v
    · simp [h]
    · simp [h, hτ]
  set P0 := Zs w c (zq (insert v Q)) univ E' ∅ with hP0
  have small' : Zh w c E Q = Zs w c τ univ E' ∅ + w * P0 := small
  -- the deleted state at the root `v`
  have eP : P0 = W0 w c τ univ E' ∅ v := by
    rw [hP0, upd, Zs_update (mem_univ v), mul_zero, zero_mul, add_zero]
  set R := comp E' v with hR
  obtain ⟨a, b⟩ := W_comp (E := E') (U := univ) hp τ (mem_univ v)
  rw [← hR] at a b
  have cl : Closed E' R := closed_comp _ _
  have e0 : ∀ X : Finset (Fin n), inR (∅ : Finset (Sym2 (Fin n))) X = ∅ := fun X => filter_empty _
  obtain ⟨w2, c2, _⟩ := comp_state (C := ∅) w' (mem_univ v)
  rw [union_empty, ← hR, e0] at w2 c2
  have rest : 0 ≤ Zs w c τ (univ \ R) (inR E' Rᶜ) ∅ := by
    have w1 : Wf (univ \ R) (inR E' Rᶜ ∪ ∅) := by
      rw [union_empty]; exact (show Wf univ E' from by rwa [union_empty] at w').inRc
    refine (Zs_pos hp (Or.inl lo) (unit_zq Q) _ _ _ w1 fun x hx => ?_).le
    obtain ⟨_, xR⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨p, pP, r⟩ := exists_pin (E := E) x
    -- follow the path to the pin until it meets the deleted edge
    have : ∃ t ∈ Q, (gr E').Reachable x t := by
      have r0 : (gr (insert s(u, v) E')).Reachable x p := by
        rw [hE', insert_erase he]; exact r
      rcases reach_insert r0 with r' | ⟨h | h, _⟩
      · exact ⟨p, hQ pP, r'⟩
      · exact ⟨u, hu, h⟩
      · exact absurd (mem_comp.2 h.symm) xR
    obtain ⟨t, tQ, r'⟩ := this
    have := reach_inR cl.compl (mem_compl.2 xR) r'
    exact ⟨t, Finset.mem_sdiff.2 ⟨mem_univ _, mem_compl.1 this.1⟩, by rw [union_empty]; exact this.2,
      ite_eq_left tQ⟩
  obtain ⟨p0, _, q1⟩ := inv01 (w := w) (c := c) hp (Or.inl lo) (unit_zq Q) w2 c2
  have le1 := q1.trans (mul_le_of_le_one_left p0.le (th_le_one (unit_zq Q) _))
  rw [← hτ] at le1
  have W1le : W1 w c τ univ E' ∅ v ≤ P0 := by
    rw [eP, a, b, univ_inter]
    rw [univ_inter] at le1
    exact mul_le_mul_of_nonneg_right le1 rest
  have lower : (1 + w + c) * P0 ≤ Zh w c E Q := by
    rw [small', Zs_eq_W (mem_univ v), ← eP]
    have := mul_le_mul_of_nonpos_left W1le c0
    linear_combination this
  rw [big, div_mul_eq_mul_div, le_div_iff₀ lo]
  have := mul_le_mul_of_nonneg_left lower (show 0 ≤ 1 + w by linarith)
  linear_combination this

/-- What the walking argument needs from a function of the pinned set. -/
structure Pinned (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n) → ℝ) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  nonneg : ∀ Q, pins E ⊆ Q → 0 ≤ F Q
  mono : ∀ Q Q', pins E ⊆ Q → Q ⊆ Q' → F Q ≤ F Q'
  step : ∀ Q u v, pins E ⊆ Q → u ∈ Q → s(u, v) ∈ E → F (insert v Q) ≤ C * F Q

/-- The pinned sums satisfy this when `c > -1 - w`. -/
lemma pinned_strict (hp : Prm w c) (lo : 0 < 1 + w + c) (hw : Wf univ E) :
    Pinned E (Zh w c E) ((1 + w) / (1 + w + c)) where
  one_le := (one_le_div lo).2 (by linarith [hp.hi])
  nonneg _ h := (Zh_pos hp lo hw h).le
  mono _ _ h sub := Zh_mono hp lo hw h sub
  step _ _ _ h hu he := Zh_step hp lo hw h hu he

lemma Zh_walk {F : Finset (Fin n) → ℝ} {C : ℝ} (h : Pinned E F C) : ∀ {a b : Fin n} (q : (gr E).Walk a b)
    (Q : Finset (Fin n)), pins E ⊆ Q → a ∈ Q →
    F (Q ∪ q.support.toFinset) ≤ C ^ q.length * F Q := by
  have C0 : 0 ≤ C := zero_le_one.trans h.one_le
  intro a b q
  induction q with
  | nil =>
    intro Q _ aQ
    rw [Walk.length_nil, pow_zero, one_mul, Walk.support_nil,
      union_eq_left.2 (show [_].toFinset ⊆ Q by simpa using aQ)]
  | @cons a b d hab q ih =>
    intro Q hQ aQ
    have e : Q ∪ (Walk.cons hab q).support.toFinset = insert b Q ∪ q.support.toFinset := by
      rw [Walk.support_cons, List.toFinset_cons, union_insert, ← insert_union]
      have : b ∈ q.support.toFinset := List.mem_toFinset.2 q.start_mem_support
      ext x
      simp only [mem_union, mem_insert]
      constructor
      · rintro ((rfl | h) | h)
        · exact Or.inl (Or.inr aQ)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr this
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    have s1 := h.step Q a b hQ aQ (mem_coe.1 ((fromEdgeSet_adj _).1 hab).1)
    rw [e, Walk.length_cons, pow_succ, mul_assoc]
    refine (ih _ (hQ.trans (subset_insert _ _)) (mem_insert_self _ _)).trans ?_
    exact mul_le_mul_of_nonneg_left s1 (pow_nonneg C0 _)

/-- Within distance `r` of `Q`. -/
def Near (E : Finset (Sym2 (Fin n))) (Q : Finset (Fin n)) (r : ℕ) (x : Fin n) : Prop :=
  ∃ q ∈ Q, ∃ p : (gr E).Walk q x, p.length ≤ r

lemma Zh_near {F : Finset (Fin n) → ℝ} {C : ℝ} (hF : Pinned E F C) (hQ : pins E ⊆ Q) {r : ℕ}
    (h : ∀ x ∈ S, Near E Q r x) :
    F (Q ∪ S) ≤ C ^ (r * S.card) * F Q := by
  have C1 : 1 ≤ C := hF.one_le
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S sS ih =>
    have ih' := ih fun x hx => h x (mem_insert_of_mem hx)
    obtain ⟨q, qQ, p, pl⟩ := h s (mem_insert_self _ _)
    have h1 := Zh_walk hF p (Q ∪ S) (hQ.trans subset_union_left) (mem_union_left _ qQ)
    have h2 : F (Q ∪ insert s S) ≤ F ((Q ∪ S) ∪ p.support.toFinset) := by
      refine hF.mono _ _ (hQ.trans subset_union_left) fun x hx => ?_
      rw [union_insert, mem_insert] at hx
      rcases hx with rfl | hx
      · exact mem_union_right _ (List.mem_toFinset.2 p.end_mem_support)
      · exact mem_union_left _ hx
    refine h2.trans (h1.trans ?_)
    rw [card_insert_of_notMem sS, mul_add, mul_one, add_comm (r * _), pow_add, mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ C1 pl) ih' (hF.nonneg _ (hQ.trans subset_union_left))
      (pow_nonneg (zero_le_one.trans C1) _)

/-- A set within distance `2 R` of everything, built from the pins along short walks. -/
lemma cover {F : Finset (Fin n) → ℝ} {C : ℝ} (hF : Pinned E F C) (R : ℕ) :
    ∃ Q Y : Finset (Fin n), pins E ⊆ Q ∧ (∀ x, Near E Q (2 * R) x) ∧
      (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ∀ p : (gr E).Walk a b, 2 * R < p.length) ∧
      F Q ≤ C ^ ((2 * R + 1) * Y.card) * F (pins E) := by
  have C1 : 1 ≤ C := hF.one_le
  have main : ∀ k, ∀ Q Y : Finset (Fin n), n - Q.card = k → pins E ⊆ Q → Y ⊆ Q →
      (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ∀ p : (gr E).Walk a b, 2 * R < p.length) →
      F Q ≤ C ^ ((2 * R + 1) * Y.card) * F (pins E) →
      ∃ Q Y : Finset (Fin n), pins E ⊆ Q ∧ (∀ x, Near E Q (2 * R) x) ∧
        (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ∀ p : (gr E).Walk a b, 2 * R < p.length) ∧
        F Q ≤ C ^ ((2 * R + 1) * Y.card) * F (pins E) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro Q Y hk hQ hY sep cost
      by_cases all : ∀ x, Near E Q (2 * R) x
      · exact ⟨Q, Y, hQ, all, sep, cost⟩
      push Not at all
      obtain ⟨x, hx⟩ := all
      have ex : ∃ l, ∃ q ∈ Q, ∃ p : (gr E).Walk q x, p.length = l := by
        obtain ⟨p, pP, r⟩ := exists_pin (E := E) x
        obtain ⟨q⟩ := r.symm
        exact ⟨_, p, hQ pP, q, rfl⟩
      obtain ⟨q, qQ, p, pl⟩ := Nat.find_spec ex
      have long : 2 * R < p.length := by
        by_contra h
        exact hx ⟨q, qQ, p, by omega⟩
      set y := p.getVert (2 * R + 1) with hy
      set p1 := p.take (2 * R + 1) with hp1
      have p1l : p1.length = 2 * R + 1 := by
        rw [hp1, Walk.take_length]
        omega
      have far : ∀ t ∈ Q, ∀ q' : (gr E).Walk t y, 2 * R < q'.length := by
        intro t tQ q'
        by_contra h
        have m := Nat.find_min' ex
          (show ∃ q ∈ Q, ∃ p' : (gr E).Walk q x, p'.length = (q'.append (p.drop (2 * R + 1))).length
            from ⟨t, tQ, _, rfl⟩)
        rw [Walk.length_append, Walk.drop_length] at m
        omega
      have yQ : y ∉ Q := fun h => by
        have := far y h Walk.nil
        rw [Walk.length_nil] at this
        omega
      set Q' := Q ∪ p1.support.toFinset with hQ'
      have yQ' : y ∈ Q' := mem_union_right _ (List.mem_toFinset.2 p1.end_mem_support)
      have lt : Q.card < Q'.card := card_lt_card
        ((ssubset_iff_of_subset subset_union_left).2 ⟨y, yQ', yQ⟩)
      have le : Q'.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
      have yY : y ∉ Y := fun h => yQ (hY h)
      refine ih (n - Q'.card) (by omega) Q' (insert y Y) rfl (hQ.trans subset_union_left)
        (insert_subset yQ' (hY.trans subset_union_left)) ?_ ?_
      · intro a ha b hb ne q'
        rcases mem_insert.1 ha with ea | haY <;> rcases mem_insert.1 hb with eb | hbY
        · exact absurd (ea.trans eb.symm) ne
        · have := far b (hY hbY) (q'.reverse.copy rfl ea)
          rwa [Walk.length_copy, Walk.length_reverse] at this
        · have := far a (hY haY) (q'.copy rfl eb)
          rwa [Walk.length_copy] at this
        · exact sep a haY b hbY ne q'
      · refine (Zh_walk hF p1 Q hQ qQ).trans ?_
        have e : (2 * R + 1) * (insert y Y).card = (2 * R + 1) + (2 * R + 1) * Y.card := by
          rw [card_insert_of_notMem yY]; ring
        rw [p1l, e, pow_add C (2 * R + 1) ((2 * R + 1) * Y.card), mul_assoc]
        exact mul_le_mul_of_nonneg_left cost (pow_nonneg (zero_le_one.trans C1) _)
  exact main _ (pins E) ∅ rfl (Subset.refl _) (empty_subset _) (by simp) (by simp)

/-- Balls around vertices with a tree ball grow exponentially when the degree is at least `3`. -/
lemma ball_growth {G : SimpleGraph (Fin n)} {d : ℕ} (hd : 3 ≤ d) (R : ℕ) :
    ∀ (E : Finset (Sym2 (Fin n))) (U : Finset (Fin n)) (v : Fin n) (k : ℕ), 2 ≤ k →
      Good G d E U v k (2 * R + 1) →
      2 ^ R ≤ (univ.filter fun x => ∃ q : (gr E).Walk v x, q.length ≤ R).card := by
  induction R with
  | zero =>
    intro E U v k _ _
    rw [pow_zero]
    exact card_pos.2 ⟨v, mem_filter.2 ⟨mem_univ _, Walk.nil, le_rfl⟩⟩
  | succ R ih =>
    intro E U v k k2 h
    obtain ⟨u1, h1, u2, h2, ne⟩ := one_lt_card.1 (show 1 < (nbr E v).card by
      rw [h.deg_root]; omega)
    have h' : Good G d E U v k (2 * R + 2 + 1) := h.anti (by omega)
    have far : Far E (∅ : Finset (Fin n)) v (2 * R + 2 + 1) := fun m hm => absurd hm (notMem_empty m)
    have child : ∀ u ∈ nbr E v,
        2 ^ R ≤ (univ.filter fun x => ∃ q : (gr (del E v)).Walk u x, q.length ≤ R).card :=
      fun u hu => ih _ _ u (d - 1) (by omega)
        ((Good.step h' far hu).1.anti (by omega))
    set B := fun u => univ.filter fun x => ∃ q : (gr (del E v)).Walk u x, q.length ≤ R with hB
    have dis : Disjoint (B u1) (B u2) := by
      refine Finset.disjoint_left.2 fun x a b => ?_
      obtain ⟨_, q1, l1⟩ := mem_filter.1 a
      obtain ⟨_, q2, l2⟩ := mem_filter.1 b
      have := sep_nbr h h1 h2 ne (q1.append q2.reverse)
      rw [Walk.length_append, Walk.length_reverse] at this
      omega
    have sub : B u1 ∪ B u2 ⊆ univ.filter fun x => ∃ q : (gr E).Walk v x, q.length ≤ R + 1 := by
      intro x hx
      have key : ∀ u ∈ nbr E v, x ∈ B u →
          x ∈ univ.filter fun x => ∃ q : (gr E).Walk v x, q.length ≤ R + 1 := by
        intro u hu hx
        obtain ⟨_, q, l⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨mem_univ _, Walk.cons (nbr_adj hu) (q.mapLe (del_le E v)), ?_⟩
        rw [Walk.length_cons, Walk.length_map]
        omega
      rcases mem_union.1 hx with hx | hx
      exacts [key u1 h1 hx, key u2 h2 hx]
    have := card_le_card sub
    rw [card_union_of_disjoint dis] at this
    have a := child u1 h1
    have b := child u2 h2
    change 2 ^ R ≤ (B u1).card at a
    change 2 ^ R ≤ (B u2).card at b
    rw [pow_succ]
    omega

/-- There are few far-apart vertices. -/
lemma card_sep {G : SimpleGraph (Fin n)} {d R : ℕ} (hd : 3 ≤ d) (reg : ∀ v, G.degree v = d)
    (Y : Finset (Fin n))
    (sep : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → ∀ p : (gr G.edgeFinset).Walk a b, 2 * R < p.length) :
    (Y.card : ℝ) ≤ n / 2 ^ R + (badSet G (2 * R + 1)).card := by
  set E := G.edgeFinset with hE
  set Y' := Y \ badSet G (2 * R + 1) with hY'
  set B := fun y => univ.filter fun x => ∃ q : (gr E).Walk y x, q.length ≤ R with hB
  have big : ∀ y ∈ Y', 2 ^ R ≤ (B y).card := by
    intro y hy
    have gd := good_of_notMem reg (Finset.mem_sdiff.1 hy).2
    rw [← hE] at gd
    exact ball_growth hd R E univ y d (by omega) gd
  have dis : (Y' : Set (Fin n)).PairwiseDisjoint B := by
    intro a ha b hb ne
    refine Finset.disjoint_left.2 fun x xa xb => ?_
    obtain ⟨_, q1, l1⟩ := mem_filter.1 xa
    obtain ⟨_, q2, l2⟩ := mem_filter.1 xb
    have := sep a (Finset.mem_sdiff.1 ha).1 b (Finset.mem_sdiff.1 hb).1 ne (q1.append q2.reverse)
    rw [Walk.length_append, Walk.length_reverse] at this
    omega
  have count : Y'.card * 2 ^ R ≤ n := by
    have h1 : ∑ y ∈ Y', 2 ^ R ≤ ∑ y ∈ Y', (B y).card := sum_le_sum big
    rw [sum_const, smul_eq_mul, ← card_biUnion dis] at h1
    exact h1.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))
  have split : Y.card ≤ Y'.card + (badSet G (2 * R + 1)).card := card_le_card_sdiff_add_card
  have a : (Y'.card : ℝ) ≤ n / 2 ^ R := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast count
  have b : (Y.card : ℝ) ≤ Y'.card + (badSet G (2 * R + 1)).card := by exact_mod_cast split
  linarith

/-- Releasing the pins one vertex at a time gives an average of pinned sums. -/
lemma mix (w c z : ℝ) (E : Finset (Sym2 (Fin n))) (T : Finset (Fin n)) :
    ∀ σ : Fin n → ℝ, Zs w c (fun x => if x ∈ T then z else σ x) univ E ∅
      = ∑ S ∈ T.powerset, (1 - z) ^ S.card * z ^ (T \ S).card *
          Zs w c (fun x => if x ∈ S then 0 else if x ∈ T then 1 else σ x) univ E ∅ := by
  induction T using Finset.induction_on with
  | empty => intro σ; simp
  | insert a T aT ih =>
    intro σ
    set τ : Fin n → ℝ := fun x => if x ∈ insert a T then z else σ x with hτ
    have upd : ∀ b : ℝ, Function.update τ a b
        = fun x => if x ∈ T then z else Function.update σ a b x := by
      intro b
      funext x
      by_cases h : x = a
      · subst h; simp [aT]
      · simp [hτ, h]
    have e : τ = Function.update τ a z := by
      refine (Function.update_eq_self_iff.2 ?_).symm
      simp [hτ]
    rw [e, Zs_affine (mem_univ a), upd, upd, ih, ih, sum_powerset_insert aT, mul_sum, mul_sum,
      add_comm]
    congr 1
    · refine sum_congr rfl fun S hS => ?_
      have aS : a ∉ S := fun h => aT (mem_powerset.1 hS h)
      have c1 : (insert a T \ S).card = (T \ S).card + 1 := by
        rw [insert_sdiff_of_notMem _ aS, card_insert_of_notMem fun h => aT (mem_sdiff.1 h).1]
      have f : (fun x => if x ∈ S then (0 : ℝ) else if x ∈ T then 1 else Function.update σ a 1 x)
          = fun x => if x ∈ S then 0 else if x ∈ insert a T then 1 else σ x := by
        funext x
        by_cases h : x = a
        · subst h; simp [aS, aT]
        · simp [h]
      rw [c1, pow_succ, f]
      ring
    · refine sum_congr rfl fun S hS => ?_
      have aS : a ∉ S := fun h => aT (mem_powerset.1 hS h)
      have c1 : insert a T \ insert a S = T \ S := by
        rw [insert_sdiff_of_mem _ (mem_insert_self _ _), sdiff_insert,
          erase_eq_of_notMem fun h => aT (mem_sdiff.1 h).1]
      have f : (fun x => if x ∈ S then (0 : ℝ) else if x ∈ T then 1 else Function.update σ a 0 x)
          = fun x => if x ∈ insert a S then 0 else if x ∈ insert a T then 1 else σ x := by
        funext x
        by_cases h : x = a
        · subst h; simp [aS, aT]
        · simp [h]
      rw [c1, card_insert_of_notMem aS, pow_succ, f]
      ring

/-! ## The endpoint `c = -1 - w`, for graphs without bridges -/

lemma Zh_continuous (w : ℝ) (E : Finset (Sym2 (Fin n))) (Q : Finset (Fin n)) :
    Continuous fun c => Zh w c E Q := by
  unfold Zh Zs Zg phi
  fun_prop

/-- At `c = -1 - w`, that is at `x = 0`, the pinned sums still satisfy the conditions of the
walking argument when no edge is a bridge. -/
lemma pinned_axis (w0 : 0 < w) (hw : Wf univ E)
    (bl : ∀ u v, s(u, v) ∈ E → (gr (E.erase s(u, v))).Reachable u v) :
    Pinned E (Zh w (-1 - w) E) ((1 + w) / w) := by
  set c0 := -1 - w with hc0
  have c01 : c0 < -1 := by linarith
  have prm : ∀ c ∈ Set.Ioo c0 (-1 : ℝ), Prm w c ∧ 0 < 1 + w + c := by
    intro c hc
    have : 0 < 1 + w + c := by have := hc.1; rw [hc0] at this; linarith
    exact ⟨⟨w0, this.le, hc.2.le⟩, this⟩
  have lim : ∀ (E : Finset (Sym2 (Fin n))) (Q : Finset (Fin n)),
      Tendsto (fun c => Zh w c E Q) (𝓝[>] c0) (𝓝 (Zh w c0 E Q)) := fun E Q =>
    ((Zh_continuous w E Q).tendsto c0).mono_left nhdsWithin_le_nhds
  have near : ∀ᶠ c in 𝓝[>] c0, c ∈ Set.Ioo c0 (-1 : ℝ) := Ioo_mem_nhdsGT c01
  have nonneg : ∀ (E : Finset (Sym2 (Fin n))), Wf univ E → ∀ Q, pins E ⊆ Q →
      0 ≤ Zh w c0 E Q := by
    intro E hw Q h
    refine ge_of_tendsto (lim E Q) ?_
    filter_upwards [near] with c hc
    exact (Zh_pos (prm c hc).1 (prm c hc).2 hw h).le
  refine ⟨(one_le_div w0).2 (by linarith), nonneg E hw, fun Q Q' h sub => ?_,
    fun Q u v hQ hu he => ?_⟩
  · refine le_of_tendsto_of_tendsto (lim E Q) (lim E Q') ?_
    filter_upwards [near] with c hc
    exact Zh_mono (prm c hc).1 (prm c hc).2 hw h sub
  have C1 : 1 ≤ (1 + w) / w := (one_le_div w0).2 (by linarith)
  by_cases vQ : v ∈ Q
  · rw [insert_eq_of_mem vQ]
    exact le_mul_of_one_le_left (nonneg E hw Q hQ) C1
  obtain ⟨big, small⟩ := Zh_dc (w := w) (c := c0) hu he vQ
  have same : pins (E.erase s(u, v)) ⊆ Q := by
    refine Subset.trans (fun p hp => ?_) hQ
    unfold pins at hp ⊢
    rw [mem_filter] at hp ⊢
    refine ⟨mem_univ _, fun t r => hp.2 t ?_⟩
    have e : E = insert s(u, v) (E.erase s(u, v)) := (insert_erase he).symm
    rw [e] at r
    have uv := bl u v he
    rcases reach_insert r with r | ⟨h1 | h1, h2 | h2⟩
    · exact r
    · exact h1.trans h2.symm
    · exact h1.trans (uv.trans h2.symm)
    · exact h1.trans (uv.symm.trans h2.symm)
    · exact h1.trans h2.symm
  have rest := nonneg _ (hw.mono (erase_subset _ _)) Q same
  set P0 := Zs w c0 (zq (insert v Q)) univ (E.erase s(u, v)) ∅
  rw [big, div_mul_eq_mul_div, le_div_iff₀ w0]
  have : w * P0 ≤ Zh w c0 E Q := by rw [small]; linarith
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 + w by linarith)
  linear_combination this

end RandomClusterRegular
