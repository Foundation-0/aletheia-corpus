import Conjectures.LocalTransversalAsymptotics.Core
import Mathlib.Data.Nat.BitIndices

/-!
# Groups and prerequisites

This is Section 3 of the written proof.  A node is a natural number which codes its set of
prerequisites together with an index.
-/

set_option linter.unusedSectionVars false

namespace LocalTransversalAsymptotics

open Finset

/-- The prerequisite set of a node. -/
def pred (v : ℕ) : Finset ℕ := v.unpair.1.bitIndices.toFinset

/-- The `i`-th node with prerequisite set `P`. -/
def node (P : Finset ℕ) (i : ℕ) : ℕ := Nat.pair (∑ a ∈ P, 2 ^ a) i

theorem pred_node (P : Finset ℕ) (i : ℕ) : pred (node P i) = P := by
  have h : (∑ a ∈ P, 2 ^ a) = ((P.sort (· ≤ ·)).map fun a => 2 ^ a).sum := by
    rw [← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset]
  rw [pred, node, Nat.unpair_pair]
  dsimp only
  rw [h, Nat.bitIndices_sum_map_two_pow (sortedLT_sort P), sort_toFinset]

theorem lt_of_mem_pred {a v : ℕ} (h : a ∈ pred v) : a < v := by
  rw [pred, List.mem_toFinset] at h
  calc a < 2 ^ a := Nat.lt_two_pow_self
    _ ≤ v.unpair.1 := Nat.two_pow_le_of_mem_bitIndices h
    _ ≤ v := Nat.unpair_left_le v

/-- A set containing all prerequisites of its members. -/
def Closed (P : Finset ℕ) : Prop := ∀ v ∈ P, pred v ⊆ P

instance : DecidablePred Closed := fun P =>
  inferInstanceAs (Decidable (∀ v ∈ P, pred v ⊆ P))

/-- The ideals of size `j` inside `N`. -/
def ideals (N : Finset ℕ) (j : ℕ) : Finset (Finset ℕ) :=
  N.powerset.filter fun P => Closed P ∧ P.card = j

theorem mem_ideals {N P : Finset ℕ} {j : ℕ} :
    P ∈ ideals N j ↔ P ⊆ N ∧ Closed P ∧ P.card = j := by
  simp [ideals]

theorem closed_empty : Closed ∅ := fun v hv => absurd hv (notMem_empty v)

theorem card_pred_lt {P : Finset ℕ} (hP : Closed P) {v : ℕ} (hv : v ∈ P) :
    (pred v).card < P.card :=
  card_lt_card ⟨hP v hv, fun h => lt_irrefl v (lt_of_mem_pred (h hv))⟩

variable {V : Type} [DecidableEq V]

section Defs

variable (W : ℕ → Finset V → Finset V) (b : ℕ) (δ q : ℝ)

/-- The union of the groups of `Q`. -/
def Y (G : ℕ → Finset V) (Q : Finset ℕ) : Finset V := Q.biUnion G

/-- The core belonging to `Q`. -/
def Wc (G : ℕ → Finset V) (Q : Finset ℕ) : Finset V := W Q.card (Y G Q)

/-- The strict subideals. -/
def below (P : Finset ℕ) : Finset (Finset ℕ) := P.powerset.filter fun Q => Closed Q ∧ Q ≠ P

/-- The points of the core not in an earlier core. -/
def Uc (G : ℕ → Finset V) (P : Finset ℕ) : Finset V := Wc W G P \ (below P).biUnion (Wc W G)

/-- Points repeated too often above `Q` at level `j`. -/
noncomputable def Zs (N : Finset ℕ) (G : ℕ → Finset V) (Q : Finset ℕ) (j : ℕ) : Finset V :=
  (((ideals N j).filter fun P => Q ⊆ P).biUnion (Uc W G)).filter fun y =>
    y ∉ Wc W G Q ∧
      δ * q ^ (j - Q.card) ≤ (((ideals N j).filter fun P => Q ⊆ P ∧ y ∈ Uc W G P).card : ℝ)

/-- The thinned pool. -/
noncomputable def Ut (N : Finset ℕ) (G : ℕ → Finset V) (P : Finset ℕ) : Finset V :=
  Uc W G P \ (below P).biUnion fun Q => Zs W δ q N G Q P.card

/-- Add the nodes of level `j`. -/
noncomputable def step (j : ℕ) (s : Finset ℕ × (ℕ → Finset V)) : Finset ℕ × (ℕ → Finset V) :=
  (s.1 ∪ (ideals s.1 j).biUnion fun P =>
      (range (cnt b (Ut W δ q s.1 s.2 P))).image (node P),
    fun v => if v ∈ s.1 then s.2 v else chunk b (Ut W δ q s.1 s.2 (pred v)) v.unpair.2)

/-- The structure after `j` levels. -/
noncomputable def state : ℕ → Finset ℕ × (ℕ → Finset V)
  | 0 => (∅, fun _ => ∅)
  | j + 1 => step W b δ q j (state j)

theorem state_succ (j : ℕ) : state W b δ q (j + 1) = step W b δ q j (state W b δ q j) := rfl

end Defs

variable {W : ℕ → Finset V → Finset V} {b : ℕ} {δ q : ℝ}

theorem mem_below {P Q : Finset ℕ} : Q ∈ below P ↔ Q ⊆ P ∧ Closed Q ∧ Q ≠ P := by
  simp [below]

theorem Y_congr {G G' : ℕ → Finset V} {Q : Finset ℕ} (h : ∀ v ∈ Q, G v = G' v) :
    Y G Q = Y G' Q :=
  biUnion_congr rfl h

theorem Wc_congr {G G' : ℕ → Finset V} {Q : Finset ℕ} (h : ∀ v ∈ Q, G v = G' v) :
    Wc W G Q = Wc W G' Q := by
  rw [Wc, Wc, Y_congr h]

theorem Uc_congr {G G' : ℕ → Finset V} {P : Finset ℕ} (h : ∀ v ∈ P, G v = G' v) :
    Uc W G P = Uc W G' P := by
  have h2 : (below P).biUnion (Wc W G) = (below P).biUnion (Wc W G') :=
    biUnion_congr rfl fun Q hQ => Wc_congr fun v hv => h v ((mem_below.1 hQ).1 hv)
  rw [Uc, Uc, Wc_congr h, h2]

theorem Zs_congr {N N' Q : Finset ℕ} {G G' : ℕ → Finset V} {j : ℕ}
    (hN : ideals N j = ideals N' j) (hG : ∀ v ∈ N, G v = G' v) (hQ : ∀ v ∈ Q, G v = G' v) :
    Zs W δ q N G Q j = Zs W δ q N' G' Q j := by
  have hU : ∀ P ∈ ideals N' j, Uc W G P = Uc W G' P := by
    intro P hP
    rw [← hN, mem_ideals] at hP
    exact Uc_congr fun v hv => hG v (hP.1 hv)
  unfold Zs
  rw [hN, Wc_congr hQ]
  have h1 : ((ideals N' j).filter fun P => Q ⊆ P).biUnion (Uc W G)
      = ((ideals N' j).filter fun P => Q ⊆ P).biUnion (Uc W G') :=
    biUnion_congr rfl fun P hP => hU P (mem_of_mem_filter P hP)
  have h2 : ∀ y, ((ideals N' j).filter fun P => Q ⊆ P ∧ y ∈ Uc W G P)
      = (ideals N' j).filter fun P => Q ⊆ P ∧ y ∈ Uc W G' P := fun y =>
    filter_congr fun P hP => by rw [hU P hP]
  rw [h1]
  exact filter_congr fun y _ => by rw [h2 y]

theorem state_mono {i j : ℕ} (h : i ≤ j) :
    (state W b δ q i).1 ⊆ (state W b δ q j).1 ∧
      ∀ v ∈ (state W b δ q i).1, (state W b δ q j).2 v = (state W b δ q i).2 v := by
  induction h with
  | refl => exact ⟨Subset.rfl, fun _ _ => rfl⟩
  | step _ ih =>
    refine ⟨ih.1.trans subset_union_left, fun v hv => ?_⟩
    have : v ∈ (state W b δ q _).1 := ih.1 hv
    rw [state_succ]
    exact (ite_eq_left this).trans (ih.2 v hv)

theorem state_nodes (j : ℕ) : ∀ v ∈ (state W b δ q j).1,
    pred v ⊆ (state W b δ q j).1 ∧ Closed (pred v) ∧ (pred v).card < j ∧
      ∃ i, v = node (pred v) i := by
  induction j with
  | zero => intro v hv; exact absurd hv (notMem_empty v)
  | succ j ih =>
    intro v hv
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨h1, h2, h3, h4⟩ := ih v hv
      exact ⟨h1.trans subset_union_left, h2, by omega, h4⟩
    · obtain ⟨P, hP, hv⟩ := mem_biUnion.1 hv
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      rw [mem_ideals] at hP
      rw [pred_node]
      exact ⟨hP.1.trans subset_union_left, hP.2.1, by omega, i, rfl⟩

theorem ideals_state {i j : ℕ} (hij : i ≤ j) :
    ∀ k, j ≤ k → ideals (state W b δ q k).1 i = ideals (state W b δ q j).1 i := by
  intro k hk
  induction hk with
  | refl => rfl
  | @step k hk ih =>
    rw [← ih]
    ext P
    rw [mem_ideals, mem_ideals]
    constructor
    · rintro ⟨hsub, hcl, hcard⟩
      refine ⟨fun v hv => ?_, hcl, hcard⟩
      rcases mem_union.1 (hsub hv) with h | h
      · exact h
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.1 h
      obtain ⟨n, -, rfl⟩ := mem_image.1 hvA
      have h1 := card_pred_lt hcl hv
      rw [pred_node] at h1
      have h2 : A.card = k := (mem_ideals.1 hA).2.2
      have h3 : j ≤ k := hk
      omega
    · rintro ⟨hsub, hcl, hcard⟩
      exact ⟨hsub.trans subset_union_left, hcl, hcard⟩

/-- The properties of the finished structure. -/
structure Tree (W : ℕ → Finset V → Finset V) (b r : ℕ) (δ q : ℝ) (N : Finset ℕ)
    (G : ℕ → Finset V) : Prop where
  pred_sub : ∀ v ∈ N, pred v ⊆ N
  pred_closed : ∀ v ∈ N, Closed (pred v)
  pred_card : ∀ v ∈ N, (pred v).card < r
  sub_pool : ∀ v ∈ N, G v ⊆ Ut W δ q N G (pred v)
  card_le : ∀ v ∈ N, (G v).card ≤ b
  disj : ∀ v ∈ N, ∀ w ∈ N, pred v = pred w → v ≠ w → Disjoint (G v) (G w)
  cover : 0 < b → ∀ j < r, ∀ P ∈ ideals N j, ∀ y ∈ Ut W δ q N G P,
    ∃ v ∈ N, pred v = P ∧ y ∈ G v
  children : ∀ j < r, ∀ P ∈ ideals N j,
    (N.filter fun v => pred v = P).card ≤ cnt b (Ut W δ q N G P)

theorem exists_tree (W : ℕ → Finset V → Finset V) (b r : ℕ) (δ q : ℝ) :
    ∃ (N : Finset ℕ) (G : ℕ → Finset V), Tree W b r δ q N G := by
  set N := (state W b δ q r).1 with hN
  set G := (state W b δ q r).2 with hG
  -- the pools computed at level `j` are the final ones
  have hpool : ∀ j < r, ∀ P ∈ ideals N j,
      P ∈ ideals (state W b δ q j).1 j ∧
      Ut W δ q (state W b δ q j).1 (state W b δ q j).2 P = Ut W δ q N G P := by
    intro j hj P hP
    have hid : ideals N j = ideals (state W b δ q j).1 j := ideals_state le_rfl r hj.le
    have hP' : P ∈ ideals (state W b δ q j).1 j := hid ▸ hP
    refine ⟨hP', ?_⟩
    have hmono := state_mono (W := W) (b := b) (δ := δ) (q := q) hj.le
    have hPsub := (mem_ideals.1 hP').1
    have hcard := (mem_ideals.1 hP').2.2
    have hGP : ∀ v ∈ P, (state W b δ q j).2 v = G v := fun v hv =>
      (hmono.2 v (hPsub hv)).symm
    unfold Ut
    rw [Uc_congr hGP]
    have h2 : ((below P).biUnion fun Q => Zs W δ q (state W b δ q j).1 (state W b δ q j).2 Q P.card)
        = (below P).biUnion fun Q => Zs W δ q N G Q P.card :=
      biUnion_congr rfl fun Q hQ => Zs_congr (by rw [hcard]; exact hid.symm)
        (fun v hv => (hmono.2 v hv).symm) fun v hv => hGP v ((mem_below.1 hQ).1 hv)
    rw [h2]
  have hnode : ∀ j < r, ∀ P ∈ ideals N j, ∀ i < cnt b (Ut W δ q N G P),
      node P i ∈ N ∧ G (node P i) = chunk b (Ut W δ q N G P) i := by
    intro j hj P hP i hi
    obtain ⟨hPj, hU⟩ := hpool j hj P hP
    have hmono := state_mono (W := W) (b := b) (δ := δ) (q := q) (i := j + 1) (j := r) hj
    have hmem : node P i ∈ (state W b δ q (j + 1)).1 := by
      refine mem_union_right _ (mem_biUnion.2 ⟨P, hPj, mem_image.2 ⟨i, ?_, rfl⟩⟩)
      rw [hU]; exact mem_range.2 hi
    have hnot : node P i ∉ (state W b δ q j).1 := by
      intro h
      have h1 := (state_nodes j _ h).2.2.1
      rw [pred_node, (mem_ideals.1 hPj).2.2] at h1
      omega
    refine ⟨hmono.1 hmem, ?_⟩
    have e : G (node P i) = (state W b δ q (j + 1)).2 (node P i) := hmono.2 _ hmem
    rw [e, state_succ]
    refine (ite_eq_right hnot).trans ?_
    rw [pred_node, hU]
    simp [node]
  have hform : ∀ v ∈ N, ∃ i < cnt b (Ut W δ q N G (pred v)), v = node (pred v) i := by
    have key : ∀ j ≤ r, ∀ v ∈ (state W b δ q j).1,
        ∃ i < cnt b (Ut W δ q N G (pred v)), v = node (pred v) i := by
      intro j
      induction j with
      | zero => intro _ v hv; exact absurd hv (notMem_empty v)
      | succ j ih =>
        intro hj v hv
        rcases mem_union.1 hv with hv | hv
        · exact ih (by omega) v hv
        obtain ⟨P, hP, hv⟩ := mem_biUnion.1 hv
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
        have hP' : P ∈ ideals N j := by
          rw [hN, ideals_state le_rfl r (by omega : j ≤ r)]; exact hP
        rw [(hpool j (by omega) P hP').2, mem_range] at hi
        rw [pred_node]
        exact ⟨i, hi, rfl⟩
    exact key r le_rfl
  have hpred : ∀ v ∈ N, pred v ∈ ideals N (pred v).card := by
    intro v hv
    have h := state_nodes r v hv
    exact mem_ideals.2 ⟨h.1, h.2.1, rfl⟩
  have hchunk : ∀ v ∈ N, ∃ i, v = node (pred v) i ∧
      G v = chunk b (Ut W δ q N G (pred v)) i := by
    intro v hv
    obtain ⟨i, hi, e⟩ := hform v hv
    have h := (hnode _ (state_nodes r v hv).2.2.1 _ (hpred v hv) i hi).2
    rw [← e] at h
    exact ⟨i, e, h⟩
  refine ⟨N, G, ⟨fun v hv => (state_nodes r v hv).1, fun v hv => (state_nodes r v hv).2.1,
    fun v hv => (state_nodes r v hv).2.2.1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨i, -, h⟩ := hchunk v hv
    rw [h]; exact chunk_subset _ _ _
  · intro v hv
    obtain ⟨i, -, h⟩ := hchunk v hv
    rw [h]; exact card_chunk_le _ _ _
  · intro v hv w hw hvw hne
    obtain ⟨i, e1, h1⟩ := hchunk v hv
    obtain ⟨i', e2, h2⟩ := hchunk w hw
    rw [h1, h2, ← hvw]
    refine chunk_disjoint fun h => hne ?_
    rw [e1, e2, h, hvw]
  · intro hb j hj P hP y hy
    obtain ⟨i, hi, hyc⟩ := exists_mem_chunk hb hy
    rw [mem_range] at hi
    obtain ⟨h1, h2⟩ := hnode j hj P hP i hi
    exact ⟨_, h1, pred_node P i, h2 ▸ hyc⟩
  · intro j hj P hP
    have h1 : (N.filter fun v => pred v = P)
        ⊆ (range (cnt b (Ut W δ q N G P))).image (node P) := by
      intro v hv
      rw [mem_filter] at hv
      obtain ⟨i, hi, e⟩ := hform v hv.1
      rw [hv.2] at hi e
      exact mem_image.2 ⟨i, mem_range.2 hi, e.symm⟩
    exact (card_le_card h1).trans (card_image_le.trans (card_range _).le)

/-! ## Counting ideals -/

/-- Each ideal has at most `c` children, and prerequisite sets have size below `r`. -/
structure Bounded (N : Finset ℕ) (r : ℕ) (c : ℝ) : Prop where
  pred_sub : ∀ v ∈ N, pred v ⊆ N
  pred_closed : ∀ v ∈ N, Closed (pred v)
  pred_card : ∀ v ∈ N, (pred v).card < r
  children : ∀ j < r, ∀ P ∈ ideals N j, ((N.filter fun v => pred v = P).card : ℝ) ≤ c

theorem card_attach_le {N I : Finset ℕ} {r : ℕ} {c : ℝ} (h : Bounded N r c) (hc : 0 ≤ c) :
    ((N.filter fun v => pred v ⊆ I).card : ℝ) ≤ 2 ^ I.card * c := by
  obtain ⟨J, hJ⟩ : ∃ J, J = I.powerset.filter fun P => Closed P ∧ P ⊆ N ∧ P.card < r := ⟨_, rfl⟩
  have h1 : (N.filter fun v => pred v ⊆ I) ⊆ J.biUnion fun P => N.filter fun v => pred v = P := by
    intro v hv
    rw [mem_filter] at hv
    refine mem_biUnion.2 ⟨pred v, ?_, mem_filter.2 ⟨hv.1, rfl⟩⟩
    rw [hJ, mem_filter, mem_powerset]
    exact ⟨hv.2, h.pred_closed v hv.1, h.pred_sub v hv.1, h.pred_card v hv.1⟩
  have h2 : ∀ P ∈ J, ((N.filter fun v => pred v = P).card : ℝ) ≤ c := by
    intro P hP
    rw [hJ, mem_filter] at hP
    exact h.children _ hP.2.2.2 P (mem_ideals.2 ⟨hP.2.2.1, hP.2.1, rfl⟩)
  have h3 : ((N.filter fun v => pred v ⊆ I).card : ℝ)
      ≤ ∑ P ∈ J, ((N.filter fun v => pred v = P).card : ℝ) := by
    exact_mod_cast (card_le_card h1).trans card_biUnion_le
  have h4 := h3.trans (sum_le_sum h2)
  rw [sum_const, nsmul_eq_mul] at h4
  have h5 : J.card ≤ 2 ^ I.card := by
    rw [hJ, ← card_powerset]; exact card_filter_le _ _
  exact h4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h5) hc)

/-- The ideals containing `Q` with `d` further nodes. -/
def exts (N Q : Finset ℕ) (d : ℕ) : Finset (Finset ℕ) :=
  (ideals N (Q.card + d)).filter fun P => Q ⊆ P

theorem mem_exts {N Q P : Finset ℕ} {d : ℕ} :
    P ∈ exts N Q d ↔ (P ⊆ N ∧ Closed P ∧ P.card = Q.card + d) ∧ Q ⊆ P := by
  rw [exts, mem_filter, mem_ideals]

theorem exts_empty (N : Finset ℕ) (d : ℕ) : exts N ∅ d = ideals N d := by
  simp [exts]

theorem card_exts_le {N Q : Finset ℕ} {r s : ℕ} {c : ℝ} (h : Bounded N r c) (hc : 0 ≤ c)
    (hQ : Closed Q) :
    ∀ d, Q.card + d ≤ s → ((exts N Q d).card : ℝ) ≤ (2 ^ s * c) ^ d := by
  intro d
  induction d with
  | zero =>
    intro _
    have : exts N Q 0 ⊆ {Q} := by
      intro P hP
      rw [mem_exts] at hP
      rw [mem_singleton]
      exact (eq_of_subset_of_card_le hP.2 (by rw [hP.1.2.2, Nat.add_zero])).symm
    rw [pow_zero]
    exact_mod_cast card_le_card this
  | succ d ih =>
    intro hs
    have h1 : exts N Q (d + 1) ⊆ (exts N Q d).biUnion fun I =>
        (N.filter fun v => pred v ⊆ I).image fun v => insert v I := by
      intro P hP
      rw [mem_exts] at hP
      obtain ⟨⟨hPN, hPc, hPcard⟩, hQP⟩ := hP
      have hne : (P \ Q).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hQP]; omega
      set v := (P \ Q).max' hne with hv
      have hvm : v ∈ P \ Q := max'_mem _ _
      rw [mem_sdiff] at hvm
      have hQe : Q ⊆ P.erase v := fun a ha =>
        mem_erase.2 ⟨fun h => hvm.2 (h ▸ ha), hQP ha⟩
      have hclosed : Closed (P.erase v) := by
        intro w hw a ha
        rw [mem_erase] at hw
        refine mem_erase.2 ⟨?_, hPc w hw.2 ha⟩
        intro hav
        rw [hav] at ha
        have h1 := lt_of_mem_pred ha
        by_cases hwQ : w ∈ Q
        · exact hvm.2 (hQ w hwQ ha)
        · have h2 : w ≤ v := le_max' _ _ (mem_sdiff.2 ⟨hw.2, hwQ⟩)
          omega
      refine mem_biUnion.2 ⟨P.erase v, mem_exts.2 ⟨⟨(erase_subset _ _).trans hPN, hclosed, ?_⟩,
        hQe⟩, mem_image.2 ⟨v, mem_filter.2 ⟨hPN hvm.1, fun a ha => ?_⟩, insert_erase hvm.1⟩⟩
      · rw [card_erase_of_mem hvm.1]; omega
      · exact mem_erase.2 ⟨fun h => lt_irrefl v (lt_of_mem_pred (h ▸ ha)), hPc v hvm.1 ha⟩
    have h2 : ∀ I ∈ exts N Q d,
        (((N.filter fun v => pred v ⊆ I).image fun v => insert v I).card : ℝ) ≤ 2 ^ s * c := by
      intro I hI
      have hIc := (mem_exts.1 hI).1.2.2
      refine le_trans (by exact_mod_cast card_image_le) ((card_attach_le h hc).trans ?_)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hc
    have h3 : ((exts N Q (d + 1)).card : ℝ) ≤ ∑ I ∈ exts N Q d,
        (((N.filter fun v => pred v ⊆ I).image fun v => insert v I).card : ℝ) := by
      exact_mod_cast (card_le_card h1).trans card_biUnion_le
    have h4 := h3.trans (sum_le_sum h2)
    rw [sum_const, nsmul_eq_mul] at h4
    refine h4.trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (mul_nonneg (by positivity) hc)

theorem card_ideals_le {N : Finset ℕ} {r s a : ℕ} {c : ℝ} (h : Bounded N r c) (hc : 0 ≤ c)
    (ha : a ≤ s) : ((ideals N a).card : ℝ) ≤ (2 ^ s * c) ^ a := by
  rw [← exts_empty]
  exact card_exts_le h hc closed_empty a (by simpa using ha)

/-! ## Covering and thinning -/

section Cover

variable {W : ℕ → Finset V → Finset V} {b r : ℕ} {δ q : ℝ} {N : Finset ℕ} {G : ℕ → Finset V}

/-- The repeated points which the ideal `P` has to avoid. -/
noncomputable def Zall (W : ℕ → Finset V → Finset V) (r : ℕ) (δ q : ℝ) (N : Finset ℕ)
    (G : ℕ → Finset V) (P : Finset ℕ) : Finset V :=
  ((range r).filter fun j => P.card < j).biUnion (Zs W δ q N G P)

theorem Zs_disjoint (P : Finset ℕ) (j : ℕ) : Disjoint (Zs W δ q N G P j) (Wc W G P) :=
  disjoint_left.2 fun _ h => (mem_filter.1 h).2.1

theorem Zall_disjoint (P : Finset ℕ) : Disjoint (Zall W r δ q N G P) (Wc W G P) := by
  rw [Zall, disjoint_biUnion_left]
  exact fun j _ => Zs_disjoint P j

/-- A surviving `r`-set lies in the groups of an ideal of size `r`. -/
theorem covering (hb : 0 < b) (hT : Tree W b r δ q N G) (e : Finset V) (he : e.card = r)
    (hsurv : ∀ j < r, ∀ P ∈ ideals N j, r - j ≤ (e \ Y G P).card ∧
      ((e \ Y G P).card ≤ r - j →
        ¬ Disjoint (e \ Y G P) (Wc W G P) ∧ Disjoint (e \ Y G P) (Zall W r δ q N G P))) :
    ∃ P ∈ ideals N r, e ⊆ Y G P := by
  rcases e.eq_empty_or_nonempty with he0 | ⟨x, -⟩
  · have hr0 : r = 0 := by rw [← he, he0, card_empty]
    refine ⟨∅, mem_ideals.2 ⟨empty_subset _, closed_empty, by rw [hr0, card_empty]⟩, ?_⟩
    rw [he0]; exact empty_subset _
  have key : ∀ j ≤ r, ∃ P ∈ ideals N j, ∃ f : ℕ → V, Set.InjOn f P ∧
      ∀ v ∈ P, f v ∈ G v ∧ f v ∈ e := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨∅, mem_ideals.2 ⟨empty_subset _, closed_empty, card_empty⟩, ?_⟩
      exact ⟨fun _ => x, by simp, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨P, hP, f, hf, hfm⟩ := ih (by omega)
      have hPm := mem_ideals.1 hP
      have hcount : ∀ Q ⊆ P, Q.card ≤ (e ∩ Y G Q).card := by
        intro Q hQ
        refine card_le_card_of_injOn f (fun v hv => ?_) (hf.mono (coe_subset.2 hQ))
        have h := hfm v (hQ hv)
        exact mem_inter.2 ⟨h.2, mem_biUnion.2 ⟨v, hv, h.1⟩⟩
      have hres : ∀ Q ⊆ P, (e \ Y G Q).card ≤ r - Q.card := by
        intro Q hQ
        have h1 := card_inter_add_card_sdiff e (Y G Q)
        have h2 := hcount Q hQ
        omega
      obtain ⟨h1, h2⟩ := hsurv j (by omega) P hP
      have h3 := hres P Subset.rfl
      rw [hPm.2.2] at h3
      obtain ⟨h4, -⟩ := h2 h3
      obtain ⟨y, hye, hyW⟩ := not_disjoint_iff.1 h4
      set C := P.powerset.filter fun A => Closed A ∧ y ∈ Wc W G A with hC
      have hCne : C.Nonempty :=
        ⟨P, mem_filter.2 ⟨mem_powerset_self P, hPm.2.1, hyW⟩⟩
      obtain ⟨A, hA, hmin⟩ := exists_min_image C card hCne
      rw [hC, mem_filter, mem_powerset] at hA
      obtain ⟨hAP, hAc, hyA⟩ := hA
      have hAcard : A.card ≤ j := hPm.2.2 ▸ card_le_card hAP
      have hAr : A.card < r := by omega
      have hAid : A ∈ ideals N A.card := mem_ideals.2 ⟨hAP.trans hPm.1, hAc, rfl⟩
      have hyU : y ∈ Uc W G A := by
        refine mem_sdiff.2 ⟨hyA, fun h => ?_⟩
        obtain ⟨Q, hQ, hyQ⟩ := mem_biUnion.1 h
        rw [mem_below] at hQ
        have h5 := hmin Q (mem_filter.2 ⟨mem_powerset.2 (hQ.1.trans hAP), hQ.2.1, hyQ⟩)
        exact hQ.2.2 (eq_of_subset_of_card_le hQ.1 h5)
      have hyUt : y ∈ Ut W δ q N G A := by
        refine mem_sdiff.2 ⟨hyU, fun h => ?_⟩
        obtain ⟨Q, hQ, hyZ⟩ := mem_biUnion.1 h
        rw [mem_below] at hQ
        have hQP : Q ⊆ P := hQ.1.trans hAP
        have hQA : Q.card < A.card := card_lt_card (hQ.1.ssubset_of_ne hQ.2.2)
        have hQid : Q ∈ ideals N Q.card := mem_ideals.2 ⟨hQP.trans hPm.1, hQ.2.1, rfl⟩
        obtain ⟨-, h6⟩ := hsurv Q.card (by omega) Q hQid
        obtain ⟨-, h7⟩ := h6 (hres Q hQP)
        have hyres : y ∈ e \ Y G Q := by
          rw [mem_sdiff] at hye ⊢
          exact ⟨hye.1, fun h => hye.2 (biUnion_subset_biUnion_of_subset_left G hQP h)⟩
        refine disjoint_left.1 h7 hyres (mem_biUnion.2 ⟨A.card, ?_, hyZ⟩)
        exact mem_filter.2 ⟨mem_range.2 hAr, hQA⟩
      obtain ⟨v, hvN, hvA, hyv⟩ := hT.cover hb _ hAr A hAid y hyUt
      have hye' := (mem_sdiff.1 hye)
      have hvP : v ∉ P := fun h => hye'.2 (mem_biUnion.2 ⟨v, h, hyv⟩)
      refine ⟨insert v P, mem_ideals.2 ⟨insert_subset hvN hPm.1, ?_, ?_⟩,
        Function.update f v y, ?_, ?_⟩
      · intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · rw [hvA]; exact hAP.trans (subset_insert _ _)
        · exact (hPm.2.1 w hw).trans (subset_insert _ _)
      · rw [card_insert_of_notMem hvP, hPm.2.2]
      · have heq : ∀ w ∈ P, Function.update f v y w = f w := fun w hw =>
          Function.update_of_ne (fun h => hvP (by rwa [h] at hw)) _ _
        have hne : ∀ w ∈ P, f w ≠ y := fun w hw h =>
          hye'.2 (mem_biUnion.2 ⟨w, hw, h ▸ (hfm w hw).1⟩)
        intro a ha c hc hac
        rw [mem_coe, mem_insert] at ha hc
        rcases ha with ha | ha <;> rcases hc with hc | hc
        · rw [ha, hc]
        · rw [ha, Function.update_self, heq c hc] at hac
          exact absurd hac.symm (hne c hc)
        · rw [hc, Function.update_self, heq a ha] at hac
          exact absurd hac (hne a ha)
        · rw [heq a ha, heq c hc] at hac
          exact hf ha hc hac
      · intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · rw [Function.update_self]; exact ⟨hyv, hye'.1⟩
        · rw [Function.update_of_ne (fun h => hvP (by rwa [h] at hw))]
          exact hfm w hw
  obtain ⟨P, hP, f, hf, hfm⟩ := key r le_rfl
  refine ⟨P, hP, ?_⟩
  have h1 : P.image f = e := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      exact (hfm v hv).2
    · rw [card_image_of_injOn hf, (mem_ideals.1 hP).2.2, he]
  intro x hx
  rw [← h1, mem_image] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  exact mem_biUnion.2 ⟨v, hv, (hfm v hv).1⟩

/-- After thinning, a point has few extensions of an ideal at each level. -/
theorem thinned {Q : Finset ℕ} (hQ : Closed Q) (d : ℕ) (hd : 1 ≤ d)
    (y : V) (h : ((exts N Q d).filter fun P => y ∈ Ut W δ q N G P).Nonempty)
    :
    (((exts N Q d).filter fun P => y ∈ Ut W δ q N G P).card : ℝ) < δ * q ^ d := by
  obtain ⟨P, hP⟩ := h
  rw [mem_filter] at hP
  obtain ⟨hPe, hyP⟩ := hP
  have hPm := mem_exts.1 hPe
  have hQP : Q ⊆ P := hPm.2
  have hne : Q ≠ P := by
    intro h
    have := hPm.1.2.2
    rw [← h] at this
    omega
  have hbelow : Q ∈ below P := mem_below.2 ⟨hQP, hQ, hne⟩
  rw [Ut, mem_sdiff] at hyP
  obtain ⟨hyU, hyZ⟩ := hyP
  have hyZQ : y ∉ Zs W δ q N G Q (Q.card + d) := fun h =>
    hyZ (mem_biUnion.2 ⟨Q, hbelow, by rwa [hPm.1.2.2]⟩)
  by_contra hcon
  rw [not_lt] at hcon
  apply hyZQ
  rw [Zs, mem_filter]
  refine ⟨mem_biUnion.2 ⟨P, mem_filter.2 ⟨mem_ideals.2 hPm.1, hQP⟩, hyU⟩, ?_, ?_⟩
  · intro h
    rw [Uc, mem_sdiff] at hyU
    exact hyU.2 (mem_biUnion.2 ⟨Q, hbelow, h⟩)
  rw [Nat.add_sub_cancel_left]
  refine hcon.trans (Nat.cast_le.2 (card_le_card fun A hA => ?_))
  rw [mem_filter] at hA
  have hAm := mem_exts.1 hA.1
  exact mem_filter.2 ⟨mem_ideals.2 hAm.1, hAm.2, (mem_sdiff.1 hA.2).1⟩

/-- The repeated points are few. -/
theorem card_Zs_le {c w : ℝ} (h : Bounded N r c) (hc : 0 ≤ c) (hδ : 0 < δ) (hq : 0 < q)
    (hw : 0 ≤ w) (hU : ∀ j < r, ∀ P ∈ ideals N j, ((Uc W G P).card : ℝ) ≤ w)
    {Q : Finset ℕ} (hQ : Closed Q) {j : ℕ} (hQj : Q.card < j) (hj : j < r) :
    ((Zs W δ q N G Q j).card : ℝ) ≤ (2 ^ r * c) ^ (j - Q.card) * w / (δ * q ^ (j - Q.card)) := by
  set d := j - Q.card with hd
  set E := (ideals N j).filter fun P => Q ⊆ P with hE
  have hEexts : E = exts N Q d := by
    rw [hE, exts, show Q.card + d = j by omega]
  have hpos : 0 < δ * q ^ d := mul_pos hδ (pow_pos hq d)
  rw [le_div_iff₀ hpos]
  have h1 : ∀ y ∈ Zs W δ q N G Q j,
      δ * q ^ d ≤ ((E.filter fun P => y ∈ Uc W G P).card : ℝ) := by
    intro y hy
    have := (mem_filter.1 hy).2.2
    rwa [hE, filter_filter]
  have h2 := sum_le_sum h1
  rw [sum_const, nsmul_eq_mul] at h2
  refine h2.trans ?_
  have h3 : ∑ y ∈ Zs W δ q N G Q j, (E.filter fun P => y ∈ Uc W G P).card
      = ∑ P ∈ E, ((Zs W δ q N G Q j).filter fun y => y ∈ Uc W G P).card := by
    simp only [card_filter]
    exact sum_comm
  have h4 : ∀ P ∈ E, (((Zs W δ q N G Q j).filter fun y => y ∈ Uc W G P).card : ℝ) ≤ w := by
    intro P hP
    refine le_trans (Nat.cast_le.2 (card_le_card fun y hy => (mem_filter.1 hy).2)) ?_
    exact hU j hj P (mem_of_mem_filter P hP)
  rw [← Nat.cast_sum, h3, Nat.cast_sum]
  refine (sum_le_sum h4).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hw
  rw [hEexts]
  exact card_exts_le h hc hQ d (by omega)

end Cover

end LocalTransversalAsymptotics
