import Conjectures.RandomClusterRegular.FreeEnergy

/-!
# The random-cluster sum for `q ≥ 2` against the two-spin model

Each spin configuration gets the weight `(q - 1)` per up spin, `1 + w` per edge with both ends
down and `1 + w / (q - 1)` per edge with both ends up. Expanding the product gives a sum over edge
sets in which every component `C` contributes `1 + (q - 1) ^ (|C| - |A_C|)`. A tree component
contributes exactly `q`, and every other component contributes a number in `[1, q]`. The number of
components that are not trees is `o(|V|)` on graphs with few short cycles.
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

variable {n : ℕ}

/-- The edges of `A` inside `C`. -/
noncomputable def inside (A : Finset (Sym2 (Fin n))) (C : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  A.filter fun e => e.toFinset ⊆ C

/-- The two-spin sum. -/
noncomputable def Ztwo (q w : ℝ) (E : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ S : Finset (Fin n), (q - 1) ^ S.card * ∏ e ∈ E,
    (if e.toFinset ⊆ S then 1 + w / (q - 1) else if Disjoint e.toFinset S then 1 + w else 1)

/-- The random-cluster sum. -/
noncomputable def Zrc (q w : ℝ) (E : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ A ∈ E.powerset, w ^ A.card * q ^ kc A

/-- A set of vertices that no edge of `A` leaves. -/
def Closed (A : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ A, e.toFinset ⊆ S ∨ Disjoint e.toFinset S

lemma ends_comp {A : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} (he : e ∈ A) {a x : Fin n}
    (ha : a ∈ e) (hx : x ∈ e) : (gr A).Reachable a x := by
  by_cases h : a = x
  · exact h ▸ Reachable.refl _
  have : e = s(a, x) := (Sym2.mem_and_mem_iff h).1 ⟨ha, hx⟩
  exact Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 (this ▸ he), h⟩)

lemma Closed.reach {A : Finset (Sym2 (Fin n))} {S : Finset (Fin n)} (h : Closed A S) {a b : Fin n}
    (ha : a ∈ S) (hr : (gr A).Reachable a b) : b ∈ S := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact ha
  | @tail b c _ hadj ih =>
    obtain ⟨hmem, _⟩ := (fromEdgeSet_adj _).1 hadj
    rcases h _ (mem_coe.1 hmem) with h' | h'
    · exact h' (Sym2.mem_toFinset.2 (Sym2.mem_mk_right _ _))
    · exact absurd ih (Finset.disjoint_left.1 h' (Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)))

lemma comp_subset_or_disjoint {A : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} (he : e ∈ A)
    {C : Finset (Fin n)} (hC : C ∈ comps A univ) :
    e.toFinset ⊆ C ∨ Disjoint e.toFinset C := by
  by_cases h : Disjoint e.toFinset C
  · exact Or.inr h
  obtain ⟨a, ha, haC⟩ := not_disjoint_iff.1 h
  refine Or.inl fun x hx => ?_
  have := comp_of_mem_comps hC haC
  rw [this, mem_comp]
  exact ends_comp he (Sym2.mem_toFinset.1 ha) (Sym2.mem_toFinset.1 hx)

lemma sum_closed (A : Finset (Sym2 (Fin n))) (F : Finset (Fin n) → ℝ) :
    ∑ S ∈ univ.filter (Closed A), F S
      = ∑ T ∈ (comps A univ).powerset, F (T.biUnion id) := by
  have key : ∀ T ⊆ comps A univ, ∀ C ∈ comps A univ, (C ⊆ T.biUnion id ↔ C ∈ T) := by
    intro T hT C hC
    refine ⟨fun h => ?_, fun h x hx => mem_biUnion.2 ⟨C, h, hx⟩⟩
    obtain ⟨u, hu⟩ := card_pos.1 (comps_pos hC)
    obtain ⟨D, hD, huD⟩ := mem_biUnion.1 (h hu)
    rw [comp_of_mem_comps hC hu, ← comp_of_mem_comps (hT hD) huD]
    exact hD
  symm
  refine sum_bij (fun T _ => T.biUnion id) (fun T hT => ?_) (fun T1 h1 T2 h2 h => ?_)
    (fun S hS => ?_) (fun _ _ => rfl)
  · rw [mem_powerset] at hT
    refine mem_filter.2 ⟨mem_univ _, fun e he => ?_⟩
    by_cases h : Disjoint e.toFinset (T.biUnion id)
    · exact Or.inr h
    obtain ⟨a, ha, haT⟩ := not_disjoint_iff.1 h
    obtain ⟨C, hC, haC⟩ := mem_biUnion.1 haT
    rcases comp_subset_or_disjoint he (hT hC) with h' | h'
    · exact Or.inl fun x hx => mem_biUnion.2 ⟨C, hC, h' hx⟩
    · exact absurd haC (Finset.disjoint_left.1 h' ha)
  · rw [mem_powerset] at h1 h2
    ext C
    by_cases hC : C ∈ comps A univ
    · rw [← key T1 h1 C hC, ← key T2 h2 C hC]
      simp only [h]
    · exact iff_of_false (fun c => hC (h1 c)) fun c => hC (h2 c)
  · have hS := (mem_filter.1 hS).2
    refine ⟨(comps A univ).filter (· ⊆ S), mem_powerset.2 (filter_subset _ _), ?_⟩
    ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨C, hC, hx⟩
      exact (mem_filter.1 hC).2 hx
    · intro hx
      refine ⟨comp A x, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ x), fun y hy => ?_⟩,
        self_mem_comp _ _⟩
      exact hS.reach hx (mem_comp.1 hy)

lemma Ztwo_eq {q w : ℝ} (hq : 1 < q) (E : Finset (Sym2 (Fin n))) :
    Ztwo q w E = ∑ A ∈ E.powerset, w ^ A.card *
      ∏ C ∈ comps A univ, (1 + (q - 1) ^ C.card / (q - 1) ^ (inside A C).card) := by
  have q1 : q - 1 ≠ 0 := by linarith
  set u : Finset (Fin n) → Sym2 (Fin n) → ℝ := fun S e =>
    if e.toFinset ⊆ S then w / (q - 1) else w with hu
  have expand : ∀ S : Finset (Fin n),
      (∏ e ∈ E, (if e.toFinset ⊆ S then 1 + w / (q - 1)
          else if Disjoint e.toFinset S then 1 + w else 1))
        = ∑ A ∈ E.powerset, if Closed A S then ∏ e ∈ A, u S e else 0 := by
    intro S
    have : ∀ e ∈ E, (if e.toFinset ⊆ S then 1 + w / (q - 1)
          else if Disjoint e.toFinset S then 1 + w else 1)
        = 1 + (if e.toFinset ⊆ S ∨ Disjoint e.toFinset S then u S e else 0) := by
      intro e _
      simp only [hu]
      by_cases h1 : e.toFinset ⊆ S
      · simp [h1]
      by_cases h2 : Disjoint e.toFinset S <;> simp [h1, h2]
    rw [prod_congr rfl this, prod_one_add]
    refine sum_congr rfl fun A _ => ?_
    split_ifs with h
    · exact prod_congr rfl fun e he => ite_eq_left (h e he)
    · simp only [Closed, not_forall] at h
      obtain ⟨e, he, h⟩ := h
      exact prod_eq_zero he (ite_eq_right h)
  unfold Ztwo
  simp only [expand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A hA => ?_
  rw [mem_powerset] at hA
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, sum_closed, prod_one_add, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [mem_powerset] at hT
  have disj : (T : Set (Finset (Fin n))).PairwiseDisjoint id :=
    (comps_pairwiseDisjoint A univ).subset (by exact_mod_cast hT)
  set S := T.biUnion id with hS
  have cS : S.card = ∑ C ∈ T, C.card := card_biUnion disj
  have inS : A.filter (fun e => e.toFinset ⊆ S) = T.biUnion (inside A) := by
    ext e
    simp only [mem_filter, mem_biUnion, inside]
    constructor
    · rintro ⟨he, h⟩
      induction e using Sym2.ind with | _ a b =>
      have haS : a ∈ S := h (Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _))
      obtain ⟨C, hC, haC⟩ := mem_biUnion.1 haS
      rcases comp_subset_or_disjoint he (hT hC) with h' | h'
      · exact ⟨C, hC, he, h'⟩
      · exact absurd haC (Finset.disjoint_left.1 h'
          (Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)))
    · rintro ⟨C, hC, he, h⟩
      exact ⟨he, h.trans (subset_biUnion_of_mem id hC)⟩
  have inD : (T : Set (Finset (Fin n))).PairwiseDisjoint (inside A) := by
    intro C hC D hD hne
    refine Finset.disjoint_left.2 fun e h1 h2 => ?_
    induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ s(a, b).toFinset := Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)
    exact Finset.disjoint_left.1 (disj hC hD hne) ((mem_filter.1 h1).2 ha)
      ((mem_filter.1 h2).2 ha)
  have prodA : ∏ e ∈ A, u S e
      = w ^ A.card / ∏ C ∈ T, (q - 1) ^ (inside A C).card := by
    have : ∀ e ∈ A, u S e = w * (if e.toFinset ⊆ S then (q - 1)⁻¹ else 1) := by
      intro e _
      simp only [hu]
      split <;> simp [div_eq_mul_inv]
    rw [prod_congr rfl this, prod_mul_distrib, prod_const, ← prod_filter, inS, prod_const,
      card_biUnion inD, inv_pow, ← prod_pow_eq_pow_sum, div_eq_mul_inv]
  rw [prodA, cS, ← prod_pow_eq_pow_sum, prod_div_distrib]
  ring

/-! ## The factor of a component -/

lemma Forest.card_add_kc {F : Finset (Sym2 (Fin n))} (hF : Forest F)
    (hloop : ∀ e ∈ F, ¬ e.IsDiag) : F.card + kc F = n := by
  induction F using Finset.induction_on with
  | empty => simp [kc_empty]
  | insert e F heF ih =>
    have h1 := ih (hF.subset (subset_insert _ _)) fun f hf => hloop f (mem_insert_of_mem hf)
    have h2 := hloop e (mem_insert_self _ _)
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := fun c => h2 (Sym2.mk_isDiag_iff.2 c)
    have h3 := hF a b (mem_insert_self _ _) hab
    rw [erase_insert heF] at h3
    have h4 := kc_insert_lt h3
    rw [card_insert_of_notMem heF]
    omega

lemma kc_inside {A : Finset (Sym2 (Fin n))} {C : Finset (Fin n)} (hC : C ∈ comps A univ) :
    kc (inside A C) + C.card = n + 1 := by
  obtain ⟨u, hu⟩ := card_pos.1 (comps_pos hC)
  have hCu := comp_of_mem_comps hC hu
  -- walks starting in `C` stay inside
  have stay : ∀ x, (gr A).Reachable u x → x ∈ C ∧ (gr (inside A C)).Reachable u x := by
    intro x hx
    rw [reachable_iff_reflTransGen] at hx
    induction hx with
    | refl => exact ⟨hu, Reachable.refl _⟩
    | @tail b c _ hadj ih =>
      obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).1 hadj
      have hmem := mem_coe.1 hmem
      have sub : s(b, c).toFinset ⊆ C := by
        rcases comp_subset_or_disjoint hmem hC with h | h
        · exact h
        · exact absurd ih.1 (Finset.disjoint_left.1 h (Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)))
      refine ⟨sub (Sym2.mem_toFinset.2 (Sym2.mem_mk_right _ _)), ih.2.trans ?_⟩
      exact Adj.reachable ((fromEdgeSet_adj _).2
        ⟨mem_coe.2 (mem_filter.2 ⟨hmem, sub⟩), hne⟩)
  have inC : ∀ x ∈ C, comp (inside A C) x = C := by
    intro x hx
    have hx' : (gr (inside A C)).Reachable u x := (stay x (by
      rw [hCu] at hx
      exact mem_comp.1 hx)).2
    ext y
    rw [mem_comp]
    constructor
    · intro h
      have : (gr A).Reachable u y :=
        reach_mono (filter_subset _ _) (hx'.trans h)
      exact (stay y this).1
    · intro h
      refine hx'.symm.trans (stay y ?_).2
      rw [hCu] at h
      exact mem_comp.1 h
  have outC : ∀ x ∉ C, comp (inside A C) x = {x} := by
    intro x hx
    ext y
    rw [mem_comp, mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ Reachable.refl _⟩
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | @tail b c _ hadj ih =>
      obtain ⟨hmem, _⟩ := (fromEdgeSet_adj _).1 hadj
      subst ih
      exact absurd ((mem_filter.1 (mem_coe.1 hmem)).2
        (Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _))) hx
  have e : comps (inside A C) univ = insert C ((univ \ C).image fun x => ({x} : Finset (Fin n))) := by
    ext X
    rw [mem_insert, mem_image]
    constructor
    · intro hX
      obtain ⟨x, _, rfl⟩ := mem_image.1 hX
      by_cases hx : x ∈ C
      · exact Or.inl (inC x hx)
      · exact Or.inr ⟨x, Finset.mem_sdiff.2 ⟨mem_univ _, hx⟩, (outC x hx).symm⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact mem_image.2 ⟨u, mem_univ _, inC u hu⟩
      · exact mem_image.2 ⟨x, mem_univ _, outC x (Finset.mem_sdiff.1 hx).2⟩
  have notin : C ∉ (univ \ C).image fun x => ({x} : Finset (Fin n)) := by
    intro h
    obtain ⟨x, hx, h⟩ := mem_image.1 h
    exact (Finset.mem_sdiff.1 hx).2 (h ▸ mem_singleton_self x)
  unfold kc
  rw [e, card_insert_of_notMem notin, card_image_of_injective _ singleton_injective,
    card_univ_sdiff, Fintype.card_fin]
  have := card_le_univ C
  rw [Fintype.card_fin] at this
  omega

lemma card_le_inside {A : Finset (Sym2 (Fin n))} {C : Finset (Fin n)} (hC : C ∈ comps A univ) :
    C.card ≤ (inside A C).card + 1 := by
  have h1 := kc_inside hC
  have h2 := (graphic n).r_le_card (inside A C)
  change n - kc (inside A C) ≤ (inside A C).card at h2
  omega

/-- A component with at least as many edges as vertices contains a cycle. -/
lemma cycle_of_inside {A : Finset (Sym2 (Fin n))} (G : SimpleGraph (Fin n))
    (hA : A ⊆ G.edgeFinset) {C : Finset (Fin n)} (hC : C ∈ comps A univ)
    (h : C.card ≤ (inside A C).card) :
    ∃ x ∈ C, ∃ c : G.Walk x x, c.IsCycle ∧ c.length ≤ C.card := by
  have hloop : ∀ e ∈ inside A C, ¬ e.IsDiag := fun e he =>
    G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 (hA (mem_filter.1 he).1))
  have nf : ¬ Forest (inside A C) := by
    intro hF
    have h1 := hF.card_add_kc hloop
    have h2 := kc_inside hC
    omega
  simp only [Forest, not_forall, not_not] at nf
  obtain ⟨a, b, hab, hne, hr⟩ := nf
  obtain ⟨p, hp⟩ := hr.exists_isPath
  obtain ⟨habA, habC⟩ := mem_filter.1 hab
  have hGab : G.Adj a b := mem_edgeFinset.1 (hA habA)
  have le : gr ((inside A C).erase s(a, b)) ≤ G := by
    intro x y h'
    obtain ⟨hm, _⟩ := (fromEdgeSet_adj _).1 h'
    exact mem_edgeFinset.1 (hA (mem_filter.1 (mem_erase.1 (mem_coe.1 hm)).2).1)
  have hp' : (p.mapLe le).IsPath := (Walk.isPath_mapLe le).2 hp
  have haC : a ∈ C := habC (Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _))
  have supp : (p.mapLe le).support.toFinset ⊆ C := by
    intro x hx
    rw [List.mem_toFinset, Walk.support_mapLe_eq_support] at hx
    rw [comp_of_mem_comps hC haC, mem_comp]
    refine reach_mono ?_ (p.takeUntil x hx).reachable
    exact (erase_subset _ _).trans (filter_subset _ _)
  have len := card_le_card supp
  rw [List.toFinset_card_of_nodup hp'.support_nodup, Walk.length_support] at len
  refine ⟨b, habC (Sym2.mem_toFinset.2 (Sym2.mem_mk_right _ _)),
    Walk.cons hGab.symm (p.mapLe le), ?_, by rw [Walk.length_cons]; exact len⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp', fun h' => ?_⟩
  rw [Walk.edges_mapLe_eq_edges] at h'
  have := p.edges_subset_edgeSet h'
  rw [edgeSet_fromEdgeSet] at this
  have := (mem_erase.1 (mem_coe.1 this.1)).1
  exact this Sym2.eq_swap

lemma card_nontree (G : SimpleGraph (Fin n)) {A : Finset (Sym2 (Fin n))} (hA : A ⊆ G.edgeFinset)
    (L : ℕ) : (((comps A univ).filter fun C => C.card ≤ (inside A C).card).card : ℝ)
      ≤ (shortSet G L).card + n / (L + 1) := by
  set K := (comps A univ).filter fun C => C.card ≤ (inside A C).card with hK
  set K1 := K.filter fun X => ¬ Disjoint X (shortSet G L) with hK1
  set K2 := K.filter fun X => Disjoint X (shortSet G L) with hK2
  have inK : ∀ X ∈ K, X ∈ comps A univ := fun X hX => (mem_filter.1 hX).1
  have h1 : K1.card ≤ (shortSet G L).card := by
    refine card_le_card_of_forall_subsingleton (fun X u => u ∈ X) (fun X hX => ?_) fun u _ => ?_
    · obtain ⟨u, hu1, hu2⟩ := not_disjoint_iff.1 (mem_filter.1 hX).2
      exact ⟨u, hu2, hu1⟩
    · intro X hX Y hY
      rw [comp_of_mem_comps (inK X (mem_filter.1 hX.1).1) hX.2,
        comp_of_mem_comps (inK Y (mem_filter.1 hY.1).1) hY.2]
  have big : ∀ X ∈ K2, L + 1 ≤ X.card := by
    intro X hX
    obtain ⟨hX, hd⟩ := mem_filter.1 hX
    obtain ⟨x, hx, c, hc, hl⟩ := cycle_of_inside G hA (inK X hX) (mem_filter.1 hX).2
    by_contra h
    exact Finset.disjoint_left.1 hd hx (mem_filter.2 ⟨mem_univ _, c, hc, by omega⟩)
  have h2 : K2.card * (L + 1) ≤ n := by
    have h := sum_comps_card A (fun _ => (1 : ℝ))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have h' : ∑ X ∈ comps A univ, X.card = n := by exact_mod_cast h.symm
    have s1 : ∑ X ∈ K2, X.card ≤ ∑ X ∈ comps A univ, X.card :=
      sum_le_sum_of_subset fun X hX => inK X (mem_filter.1 hX).1
    have s2 := card_nsmul_le_sum K2 (fun X => X.card) (L + 1) big
    rw [smul_eq_mul] at s2
    omega
  have h3 : (K2.card : ℝ) ≤ n / (L + 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h2
  have h4 : K1.card + K2.card = K.card := by
    rw [add_comm]; exact card_filter_add_card_filter_not _
  have h5 : (K1.card : ℝ) ≤ (shortSet G L).card := by exact_mod_cast h1
  have h6 : (K.card : ℝ) = K1.card + K2.card := by exact_mod_cast h4.symm
  linarith

/-- The two sums differ by at most `q` to the number of components that are not trees. -/
lemma Zrc_compare {q w : ℝ} (hq : 2 ≤ q) (hw : 0 ≤ w) (G : SimpleGraph (Fin n)) (L : ℕ) (N : ℕ)
    (hN : (shortSet G L).card + (n : ℝ) / (L + 1) ≤ N) :
    Ztwo q w G.edgeFinset ≤ Zrc q w G.edgeFinset ∧
      Zrc q w G.edgeFinset ≤ q ^ N * Ztwo q w G.edgeFinset := by
  have q1 : 1 ≤ q - 1 := by linarith
  have q0 : (0 : ℝ) < q - 1 := by linarith
  rw [Ztwo_eq (by linarith), Zrc, mul_sum]
  set f := fun (A : Finset (Sym2 (Fin n))) (C : Finset (Fin n)) =>
    1 + (q - 1) ^ C.card / (q - 1) ^ (inside A C).card with hf
  have tree : ∀ A, ∀ C ∈ comps A univ, ¬ C.card ≤ (inside A C).card → f A C = q := by
    intro A C hC h
    have := card_le_inside hC
    have e : C.card = (inside A C).card + 1 := by omega
    simp only [hf]
    rw [e, pow_succ, mul_div_cancel_left₀ _ (pow_pos q0 _).ne']
    ring
  have other : ∀ A, ∀ C : Finset (Fin n), C.card ≤ (inside A C).card → 1 ≤ f A C ∧ f A C ≤ q := by
    intro A C h
    have a : (q - 1) ^ C.card / (q - 1) ^ (inside A C).card ≤ 1 :=
      (div_le_one (pow_pos q0 _)).2 (pow_le_pow_right₀ q1 h)
    have b : 0 ≤ (q - 1) ^ C.card / (q - 1) ^ (inside A C).card := by positivity
    exact ⟨by simp only [hf]; linarith, by simp only [hf]; linarith⟩
  have f0 : ∀ A C, 0 ≤ f A C := fun A C => by
    have : 0 ≤ (q - 1) ^ C.card / (q - 1) ^ (inside A C).card := by positivity
    simp only [hf]; linarith
  have qk : ∀ A : Finset (Sym2 (Fin n)), q ^ kc A = ∏ _C ∈ comps A univ, q := by
    intro A
    rw [prod_const, kc]
  constructor
  · refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw _)
    change ∏ C ∈ comps A univ, f A C ≤ _
    rw [qk]
    refine prod_le_prod₀ (fun C _ => f0 A C) fun C hC => ?_
    by_cases h : C.card ≤ (inside A C).card
    · exact (other A C h).2
    · exact (tree A C hC h).le
  · refine sum_le_sum fun A hA => ?_
    rw [mem_powerset] at hA
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw _)
    change _ ≤ q ^ N * ∏ C ∈ comps A univ, f A C
    set K := (comps A univ).filter fun C => C.card ≤ (inside A C).card with hK
    have hKN : K.card ≤ N := by
      exact_mod_cast (card_nontree G hA L).trans hN
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ q) hKN)
      (prod_nonneg fun C _ => f0 A C))
    have : q ^ K.card = ∏ C ∈ comps A univ, (if C.card ≤ (inside A C).card then q else 1) := by
      rw [hK, ← prod_filter, prod_const]
    rw [qk, this, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => by linarith) fun C hC => ?_
    by_cases h : C.card ≤ (inside A C).card
    · rw [ite_eq_left h]
      exact le_mul_of_one_le_right (by linarith) (other A C h).1
    · rw [ite_eq_right h, one_mul, tree A C hC h]

/-! ## The two-spin sum as an Ising partition function -/

lemma Ztwo_ising {q w : ℝ} (hq : 2 ≤ q) (hw : 0 ≤ w) {d : ℕ} (G : SimpleGraph (Fin n))
    (hreg : ∀ v, G.degree v = d) :
    Ztwo q w G.edgeFinset
      = Real.sqrt ((1 + w) / (1 + w / (q - 1))) ^ G.edgeFinset.card
        * Ising (Real.sqrt ((1 + w) * (1 + w / (q - 1)))) G.edgeFinset
          (fun _ => (q - 1) * Real.sqrt ((1 + w / (q - 1)) / (1 + w)) ^ d) := by
  set a := 1 + w with ha
  set b := 1 + w / (q - 1) with hb
  have a0 : 0 < a := by positivity
  have b0 : 0 < b := by
    have : 0 ≤ w / (q - 1) := div_nonneg hw (by linarith)
    linarith
  set c := Real.sqrt (a / b) with hc
  set K := Real.sqrt (a * b) with hK
  set h := Real.sqrt (b / a) with hh
  have cK : c * K = a := by
    rw [hc, hK, ← Real.sqrt_mul (by positivity)]
    have : a / b * (a * b) = a ^ 2 := by field_simp
    rw [this, Real.sqrt_sq a0.le]
  have ch : c * h = 1 := by
    rw [hc, hh, ← Real.sqrt_mul (by positivity)]
    have : a / b * (b / a) = 1 := by field_simp
    rw [this, Real.sqrt_one]
  have cKh : c * K * h ^ 2 = b := by
    rw [cK, hh, Real.sq_sqrt (by positivity)]
    field_simp
  have c0 : c = h⁻¹ := eq_inv_of_mul_eq_one_left ch
  have h0 : 0 < h := Real.sqrt_pos.2 (by positivity)
  unfold Ztwo Ising W
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  have edge : ∀ e ∈ G.edgeFinset,
      (if e.toFinset ⊆ S then b else if Disjoint e.toFinset S then a else 1)
        = c * Jf K S e * h ^ (e.toFinset ∩ S).card := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    have hxy : x ≠ y := (mem_edgeFinset.1 he : G.Adj x y).ne
    rw [Jf_edge K S hxy, Sym2.toFinset_mk_eq]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · have e1 : ({x, y} : Finset (Fin n)) ⊆ S := by
        simp [insert_subset_iff, hx, hy]
      rw [ite_eq_left e1, ite_eq_left (iff_of_true hx hy), inter_eq_left.2 e1, card_pair hxy, cKh]
    · have e1 : ¬ ({x, y} : Finset (Fin n)) ⊆ S := by
        simp [insert_subset_iff, hy]
      have e2 : ¬ Disjoint ({x, y} : Finset (Fin n)) S := by
        simp [hx]
      have e3 : ({x, y} : Finset (Fin n)) ∩ S = {x} := by
        rw [insert_inter_of_mem hx, singleton_inter_of_notMem hy]
        rfl
      rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right (fun h => hy (h.1 hx)), e3,
        card_singleton, pow_one, mul_one, ch]
    · have e1 : ¬ ({x, y} : Finset (Fin n)) ⊆ S := by
        simp [insert_subset_iff, hx]
      have e2 : ¬ Disjoint ({x, y} : Finset (Fin n)) S := by
        simp [hy]
      have e3 : ({x, y} : Finset (Fin n)) ∩ S = {y} := by
        rw [insert_inter_of_notMem hx, singleton_inter_of_mem hy]
      rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right (fun h => hx (h.2 hy)), e3,
        card_singleton, pow_one, mul_one, ch]
    · have e1 : ¬ ({x, y} : Finset (Fin n)) ⊆ S := by
        simp [insert_subset_iff, hx]
      have e2 : Disjoint ({x, y} : Finset (Fin n)) S := by
        simp [hx, hy]
      rw [ite_eq_right e1, ite_eq_left e2, ite_eq_left (iff_of_false hx hy),
        disjoint_iff_inter_eq_empty.1 e2, card_empty, pow_zero, mul_one, cK]
  have degsum : ∑ e ∈ G.edgeFinset, (e.toFinset ∩ S).card = d * S.card := by
    have h1 : ∀ e : Sym2 (Fin n), (e.toFinset ∩ S).card = ∑ x ∈ S, if x ∈ e then 1 else 0 := by
      intro e
      rw [← card_filter]
      congr 1
      ext x
      simp [and_comm]
    simp only [h1]
    rw [sum_comm, mul_comm d, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter, ← hreg x, ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
  rw [prod_congr rfl edge, prod_mul_distrib, prod_mul_distrib, prod_const,
    prod_pow_eq_pow_sum, degsum, prod_const, mul_pow, ← pow_mul]
  ring

/-- The limit of the normalised logarithm for `y > 1` and `(x - 1) (y - 1) ≥ 2`. -/
lemma log_limit_large_q {d : ℕ} (hd : 2 ≤ d) {x y : ℝ} (hy : 1 < y)
    (hq : 2 ≤ (x - 1) * (y - 1)) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      (∀ i, 0 < T (G i).edgeFinset x y) ∧
      Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i) atTop (𝓝 t) := by
  set q := (x - 1) * (y - 1) with hqd
  set w := y - 1 with hwd
  have w0 : 0 < w := by linarith
  have q0 : (0 : ℝ) < q := by linarith
  have x1 : 0 < x - 1 := pos_of_mul_pos_left q0 w0.le
  set a := 1 + w with ha
  set b := 1 + w / (q - 1) with hb
  have a1 : 1 ≤ a := by linarith
  have b1 : 1 ≤ b := by
    have : 0 ≤ w / (q - 1) := div_nonneg w0.le (by linarith)
    linarith
  set c := Real.sqrt (a / b) with hc
  set K := Real.sqrt (a * b) with hK
  set lam := (q - 1) * Real.sqrt (b / a) ^ d with hlam
  have K1 : 1 ≤ K := Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le a1 b1)
  have K0 : 0 < K := by linarith
  have c0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have lam0 : 0 < lam :=
    mul_pos (by linarith) (pow_pos (Real.sqrt_pos.2 (by positivity)) _)
  obtain ⟨L, hL⟩ := ising_limit (d := d) K1 lam0
  refine ⟨d / 2 * Real.log c + L - Real.log w, fun n G hG => ?_⟩
  have rel : ∀ i, T (G i).edgeFinset x y * ((x - 1) ^ kc (G i).edgeFinset * w ^ n i)
      = Zrc q w (G i).edgeFinset := by
    intro i
    rw [T, Zrc, sum_mul]
    refine sum_congr rfl fun A hA => ?_
    rw [mem_powerset] at hA
    have h1 := kc_anti hA
    have h2 : n i ≤ A.card + kc A := by
      have := (graphic (n i)).r_le_card A
      change n i - kc A ≤ A.card at this
      omega
    rw [term, ← hwd]
    have e1 : (x - 1) ^ (kc A - kc (G i).edgeFinset) * (x - 1) ^ kc (G i).edgeFinset
        = (x - 1) ^ kc A := by
      rw [← pow_add, Nat.sub_add_cancel h1]
    have e2 : w ^ (A.card + kc A - n i) * w ^ n i = w ^ A.card * w ^ kc A := by
      rw [← pow_add, Nat.sub_add_cancel h2, pow_add]
    rw [hqd, mul_pow]
    linear_combination (w ^ (A.card + kc A - n i) * w ^ n i) * e1 + (x - 1) ^ kc A * e2
  have Z2 : ∀ i, Ztwo q w (G i).edgeFinset
      = c ^ (G i).edgeFinset.card * Ising K (G i).edgeFinset (fun _ => lam) := fun i =>
    Ztwo_ising hq w0.le (G i) (fun v => hG.reg i v)
  have Z2pos : ∀ i, 0 < Ztwo q w (G i).edgeFinset := fun i => by
    rw [Z2]
    exact mul_pos (pow_pos c0 _) (Ising_pos K0 _ fun _ => lam0.le)
  have bound : ∀ (i L : ℕ), Ztwo q w (G i).edgeFinset ≤ Zrc q w (G i).edgeFinset ∧
      Zrc q w (G i).edgeFinset ≤ q ^ ((shortSet (G i) L).card + (n i / (L + 1) + 1))
        * Ztwo q w (G i).edgeFinset := by
    intro i M
    refine Zrc_compare hq w0.le (G i) M _ ?_
    push_cast
    refine add_le_add le_rfl ?_
    have h := Nat.lt_div_mul_add (a := n i) (b := M + 1) (Nat.succ_pos _)
    have h' : (n i : ℝ) < (n i / (M + 1) : ℕ) * (M + 1) + (M + 1) := by exact_mod_cast h
    rw [div_le_iff₀ (by positivity)]
    linarith
  have Zpos : ∀ i, 0 < Zrc q w (G i).edgeFinset := fun i =>
    (Z2pos i).trans_le (bound i 0).1
  have Tpos : ∀ i, 0 < T (G i).edgeFinset x y := by
    intro i
    refine pos_of_mul_pos_left (b := (x - 1) ^ kc (G i).edgeFinset * w ^ n i) ?_
      (mul_pos (pow_pos x1 _) (pow_pos w0 _)).le
    rw [rel]
    exact Zpos i
  refine ⟨Tpos, ?_⟩
  have diff : Tendsto (fun i => Real.log (Zrc q w (G i).edgeFinset) / n i
      - Real.log (Ztwo q w (G i).edgeFinset) / n i) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set l := Real.log q with hl
    have l0 : 0 < l := Real.log_pos (by linarith)
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / (3 * l) by positivity)
    have hsf := (hG.short M).eventually
      (gt_mem_nhds (show (0 : ℝ) < ε / (3 * l) by positivity))
    have big : ∀ᶠ i in atTop, 3 * l / ε < (n i : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hG.top).eventually_gt_atTop _
    filter_upwards [hsf, big, hG.top.eventually_ge_atTop 1] with i hi hbig hn
    have hn' : (0 : ℝ) < n i := by exact_mod_cast hn
    set S := (shortSet (G i) M).card with hS
    obtain ⟨lo, up⟩ := bound i M
    rw [← hS] at up
    have l1 := Real.log_le_log (Z2pos i) lo
    have l2 := Real.log_le_log (Zpos i) up
    rw [Real.log_mul (pow_pos q0 _).ne' (Z2pos i).ne', Real.log_pow, ← hl] at l2
    have sf : shortFraction (G i) M = S / (n i : ℝ) := rfl
    rw [sf, div_lt_iff₀ hn'] at hi
    have t1 : (S : ℝ) * l < n i * (ε / 3) := by
      have := mul_lt_mul_of_pos_right hi l0
      have e : ε / (3 * l) * (n i : ℝ) * l = n i * (ε / 3) := by field_simp
      rwa [e] at this
    have t2 : ((n i / (M + 1) : ℕ) : ℝ) * l ≤ n i * (ε / 3) := by
      have h1 : ((n i / (M + 1) : ℕ) : ℝ) ≤ n i * (1 / (M + 1)) := by
        rw [mul_one_div]
        exact_mod_cast Nat.cast_div_le (α := ℝ) (m := n i) (n := M + 1)
      have h2 := mul_le_mul_of_nonneg_left hM.le hn'.le
      refine (mul_le_mul_of_nonneg_right (h1.trans h2) l0.le).trans_eq ?_
      field_simp
    have t3 : l < n i * (ε / 3) := by
      rw [div_lt_iff₀ hε] at hbig
      linarith
    push_cast at l2
    have tot : Real.log (Zrc q w (G i).edgeFinset) - Real.log (Ztwo q w (G i).edgeFinset)
        < n i * ε := by
      linear_combination l2 + t1 + t2 + t3
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos hn', div_lt_iff₀ hn',
      abs_of_nonneg (by linarith), mul_comm ε]
    exact tot
  have main := ((diff.add (((hL n G hG).const_add (d / 2 * Real.log c)))).sub_const
    (Real.log w)).sub ((kc_div_tendsto hd hG).mul_const (Real.log (x - 1)))
  rw [zero_add, zero_mul, sub_zero] at main
  refine main.congr' ?_
  filter_upwards [hG.top.eventually_ge_atTop 1] with i hn
  have hn' : (0 : ℝ) < n i := by exact_mod_cast hn
  have e1 := congrArg Real.log (rel i)
  rw [Real.log_mul (Tpos i).ne' (mul_pos (pow_pos x1 _) (pow_pos w0 _)).ne',
    Real.log_mul (pow_pos x1 _).ne' (pow_pos w0 _).ne', Real.log_pow, Real.log_pow] at e1
  have e2 : Real.log (Ztwo q w (G i).edgeFinset) = n i * (d / 2 * Real.log c)
      + Real.log (Ising K (G i).edgeFinset (fun _ => lam)) := by
    have hm : ((G i).edgeFinset.card : ℝ) = n i * d / 2 := by
      have : (2 : ℝ) * (G i).edgeFinset.card = n i * d := by exact_mod_cast card_edges hG i
      linarith
    rw [Z2, Real.log_mul (pow_pos c0 _).ne' (Ising_pos K0 _ fun _ => lam0.le).ne',
      Real.log_pow, hm]
    ring
  have e3 : Real.log (T (G i).edgeFinset x y) = Real.log (Zrc q w (G i).edgeFinset)
      - (kc (G i).edgeFinset * Real.log (x - 1) + n i * Real.log w) := by linarith
  rw [e3, e2]
  field_simp
  ring

end RandomClusterRegular
