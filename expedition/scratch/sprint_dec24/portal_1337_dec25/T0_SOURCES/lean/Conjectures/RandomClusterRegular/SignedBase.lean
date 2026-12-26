import Conjectures.RandomClusterRegular.Comparison

/-!
# Signed cluster sums: states, splitting and the basic bounds

This is the start of the formalization of `signed.md`. A state is a vertex set `U`, a set `E` of
edges that are free to be chosen and a set `C` of edges that are always present (contracted
edges). The deletion-contraction identity moves an edge from `E` to `C`, so no multigraphs are
needed.
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

variable {n : ℕ} {w c : ℝ}

/-- The product of the multipliers over a vertex set. -/
def th (τ : Fin n → ℝ) (X : Finset (Fin n)) : ℝ := ∏ x ∈ X, τ x

/-- The cluster sum with component factor `F`. -/
noncomputable def Zg (w : ℝ) (F : Finset (Fin n) → ℝ) (U : Finset (Fin n))
    (E C : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ A ∈ E.powerset, w ^ A.card * ∏ X ∈ comps (A ∪ C) U, F X

/-- The component factor `1 + c θ`. -/
def phi (c : ℝ) (τ : Fin n → ℝ) (X : Finset (Fin n)) : ℝ := 1 + c * th τ X

noncomputable def Zs (w c : ℝ) (τ : Fin n → ℝ) (U : Finset (Fin n))
    (E C : Finset (Sym2 (Fin n))) : ℝ := Zg w (phi c τ) U E C

/-- The sum with the factor of the component of `v` removed. -/
noncomputable def W0 (w c : ℝ) (τ : Fin n → ℝ) (U : Finset (Fin n))
    (E C : Finset (Sym2 (Fin n))) (v : Fin n) : ℝ :=
  ∑ A ∈ E.powerset, w ^ A.card * ∏ X ∈ (comps (A ∪ C) U).erase (comp (A ∪ C) v), phi c τ X

/-- The sum with the factor of the component of `v` replaced by its multiplier. -/
noncomputable def W1 (w c : ℝ) (τ : Fin n → ℝ) (U : Finset (Fin n))
    (E C : Finset (Sym2 (Fin n))) (v : Fin n) : ℝ :=
  ∑ A ∈ E.powerset, w ^ A.card *
    ((∏ X ∈ (comps (A ∪ C) U).erase (comp (A ∪ C) v), phi c τ X) * th τ (comp (A ∪ C) v))

lemma Zs_eq_W {τ : Fin n → ℝ} {U : Finset (Fin n)} {E C : Finset (Sym2 (Fin n))} {v : Fin n}
    (hv : v ∈ U) : Zs w c τ U E C = W0 w c τ U E C v + c * W1 w c τ U E C v := by
  unfold Zs Zg W0 W1
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  have h : comp (A ∪ C) v ∈ comps (A ∪ C) U := mem_image_of_mem _ hv
  rw [← prod_erase_mul _ _ h, phi]
  ring

/-- Deletion and contraction. -/
lemma sum_dc {E : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} (he : e ∈ E) (C : Finset (Sym2 (Fin n)))
    (w : ℝ) (f : Finset (Sym2 (Fin n)) → ℝ) :
    ∑ A ∈ E.powerset, w ^ A.card * f (A ∪ C)
      = ∑ A ∈ (E.erase e).powerset, w ^ A.card * f (A ∪ C)
        + w * ∑ A ∈ (E.erase e).powerset, w ^ A.card * f (A ∪ insert e C) := by
  conv_lhs => rw [← insert_erase he]
  rw [sum_powerset_insert (notMem_erase e E), mul_sum]
  congr 1
  refine sum_congr rfl fun A hA => ?_
  have : e ∉ A := fun h => notMem_erase e E (mem_powerset.1 hA h)
  rw [card_insert_of_notMem this, insert_union, union_insert]
  ring

lemma Zg_dc {F : Finset (Fin n) → ℝ} {U : Finset (Fin n)} {E C : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ E) :
    Zg w F U E C = Zg w F U (E.erase e) C + w * Zg w F U (E.erase e) (insert e C) :=
  sum_dc he C w fun D => ∏ X ∈ comps D U, F X

/-! ## Splitting along a set that no edge leaves -/

def inR (D : Finset (Sym2 (Fin n))) (R : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  D.filter fun e => e.toFinset ⊆ R

lemma closed_comp (D : Finset (Sym2 (Fin n))) (x : Fin n) : Closed D (comp D x) :=
  fun _ he => comp_subset_or_disjoint he (mem_image_of_mem _ (mem_univ x))

lemma Closed.compl {D : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} (h : Closed D R) :
    Closed D Rᶜ := by
  intro e he
  rcases h e he with h | h
  · exact Or.inr (disjoint_compl_right.mono_left h)
  · exact Or.inl (subset_compl_iff_disjoint_right.2 h)

lemma Closed.mono {D D' : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} (h : Closed D R)
    (hD : D' ⊆ D) : Closed D' R := fun e he => h e (hD he)

lemma reach_inR {D : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} (h : Closed D R) {x y : Fin n}
    (hx : x ∈ R) (hr : (gr D).Reachable x y) : y ∈ R ∧ (gr (inR D R)).Reachable x y := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact ⟨hx, Reachable.refl _⟩
  | @tail b d _ hadj ih =>
    obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).1 hadj
    have hmem := mem_coe.1 hmem
    have sub : s(b, d).toFinset ⊆ R := by
      rcases h _ hmem with h | h
      · exact h
      · exact absurd ih.1 (Finset.disjoint_left.1 h (Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)))
    refine ⟨sub (Sym2.mem_toFinset.2 (Sym2.mem_mk_right _ _)), ih.2.trans ?_⟩
    exact Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 (mem_filter.2 ⟨hmem, sub⟩), hne⟩)

lemma comp_inR {D : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} (h : Closed D R) {x : Fin n}
    (hx : x ∈ R) : comp D x = comp (inR D R) x := by
  ext y
  rw [mem_comp, mem_comp]
  exact ⟨fun hr => (reach_inR h hx hr).2, reach_mono (filter_subset _ _)⟩

lemma comp_sub {D : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} (h : Closed D R) {x : Fin n}
    (hx : x ∈ R) : comp D x ⊆ R := fun _ hy => (reach_inR h hx (mem_comp.1 hy)).1

lemma inR_union (A B : Finset (Sym2 (Fin n))) (R : Finset (Fin n)) :
    inR (A ∪ B) R = inR A R ∪ inR B R := filter_union _ _ _

lemma inR_disj (D D' : Finset (Sym2 (Fin n))) (R : Finset (Fin n)) :
    Disjoint (inR D Rᶜ) (inR D' R) := by
  refine Finset.disjoint_left.2 fun e h1 h2 => ?_
  induction e using Sym2.ind with | _ a b =>
  have ha : a ∈ s(a, b).toFinset := Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)
  exact mem_compl.1 ((mem_filter.1 h1).2 ha) ((mem_filter.1 h2).2 ha)

lemma inR_cover {D : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} (h : Closed D R) :
    inR D Rᶜ ∪ inR D R = D := by
  ext e
  simp only [inR, mem_union, mem_filter]
  refine ⟨fun h' => h'.elim And.left And.left, fun he => ?_⟩
  rcases h e he with h' | h'
  · exact Or.inr ⟨he, h'⟩
  · exact Or.inl ⟨he, subset_compl_iff_disjoint_right.2 h'⟩

/-- The components split between the two sides. -/
lemma comps_split {E C : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} (h : Closed (E ∪ C) R)
    {A1 A2 : Finset (Sym2 (Fin n))} (h1 : A1 ⊆ inR E Rᶜ) (h2 : A2 ⊆ inR E R) :
    (∀ x ∉ R, comp ((A1 ∪ A2) ∪ C) x = comp (A1 ∪ inR C Rᶜ) x) ∧
      (∀ x ∈ R, comp ((A1 ∪ A2) ∪ C) x = comp (A2 ∪ inR C R) x) := by
  have sub : (A1 ∪ A2) ∪ C ⊆ E ∪ C :=
    union_subset_union (union_subset (h1.trans (filter_subset _ _)) (h2.trans (filter_subset _ _)))
      (Subset.refl _)
  have cl := h.mono sub
  have a1 : ∀ R', R' = Rᶜ → inR A1 R' = A1 := fun R' e =>
    e ▸ filter_true_of_mem fun f hf => (mem_filter.1 (h1 hf)).2
  have a2 : inR A2 R = A2 := filter_true_of_mem fun f hf => (mem_filter.1 (h2 hf)).2
  have not_both : ∀ f : Sym2 (Fin n), f.toFinset ⊆ R → ¬ f.toFinset ⊆ Rᶜ := by
    intro f
    induction f using Sym2.ind with | _ a b =>
    intro h h'
    have ha : a ∈ s(a, b).toFinset := Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)
    exact mem_compl.1 (h' ha) (h ha)
  have b1 : inR A2 Rᶜ = ∅ :=
    filter_false_of_mem fun f hf => not_both f (mem_filter.1 (h2 hf)).2
  have b2 : inR A1 R = ∅ :=
    filter_false_of_mem fun f hf h => not_both f h (mem_filter.1 (h1 hf)).2
  constructor
  · intro x hx
    rw [comp_inR cl.compl (mem_compl.2 hx), inR_union, inR_union, a1 _ rfl, b1, union_empty]
  · intro x hx
    rw [comp_inR cl hx, inR_union, inR_union, a2, b2, empty_union]

lemma sum_split_edges {E C : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} (h : Closed (E ∪ C) R)
    (f : Finset (Sym2 (Fin n)) → ℝ) :
    ∑ A ∈ E.powerset, f A
      = ∑ A1 ∈ (inR E Rᶜ).powerset, ∑ A2 ∈ (inR E R).powerset, f (A1 ∪ A2) := by
  conv_lhs => rw [← inR_cover (h.mono (subset_union_left (s₂ := C)))]
  exact sum_powerset_union' (inR_disj E E R) f

lemma comps_union_split {E C : Finset (Sym2 (Fin n))} {R U : Finset (Fin n)}
    (h : Closed (E ∪ C) R) {A1 A2 : Finset (Sym2 (Fin n))} (h1 : A1 ⊆ inR E Rᶜ)
    (h2 : A2 ⊆ inR E R) :
    comps ((A1 ∪ A2) ∪ C) U
        = comps (A1 ∪ inR C Rᶜ) (U \ R) ∪ comps (A2 ∪ inR C R) (U ∩ R) ∧
      Disjoint (comps (A1 ∪ inR C Rᶜ) (U \ R)) (comps (A2 ∪ inR C R) (U ∩ R)) := by
  obtain ⟨c1, c2⟩ := comps_split h h1 h2
  constructor
  · unfold comps
    conv_lhs => rw [← sdiff_union_inter U R, image_union]
    congr 1
    · exact image_congr fun x hx => c1 x (Finset.mem_sdiff.1 hx).2
    · exact image_congr fun x hx => c2 x (mem_inter.1 hx).2
  · refine Finset.disjoint_left.2 fun X hX hY => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
    obtain ⟨y, hy, e⟩ := mem_image.1 hY
    have hxR := (Finset.mem_sdiff.1 hx).2
    have hyR := (mem_inter.1 hy).2
    have m : x ∈ comp (A2 ∪ inR C R) y := e ▸ self_mem_comp _ _
    rw [← c2 y hyR] at m
    have sub : (A1 ∪ A2) ∪ C ⊆ E ∪ C :=
      union_subset_union (union_subset (h1.trans (filter_subset _ _))
        (h2.trans (filter_subset _ _))) (Subset.refl _)
    exact hxR (comp_sub (h.mono sub) hyR m)

lemma Zg_split {F : Finset (Fin n) → ℝ} {U R : Finset (Fin n)} {E C : Finset (Sym2 (Fin n))}
    (h : Closed (E ∪ C) R) :
    Zg w F U E C = Zg w F (U \ R) (inR E Rᶜ) (inR C Rᶜ) * Zg w F (U ∩ R) (inR E R) (inR C R) := by
  unfold Zg
  rw [sum_split_edges h, sum_mul_sum]
  refine sum_congr rfl fun A1 h1 => sum_congr rfl fun A2 h2 => ?_
  rw [mem_powerset] at h1 h2
  obtain ⟨e, d⟩ := comps_union_split (U := U) h h1 h2
  rw [e, prod_union d, card_union_of_disjoint
    ((inR_disj E E R).mono h1 h2), pow_add]
  ring

/-! ## States -/

/-- Edges lie inside `U` and are not loops. -/
def Wf (U : Finset (Fin n)) (D : Finset (Sym2 (Fin n))) : Prop :=
  ∀ e ∈ D, e.toFinset ⊆ U ∧ ¬ e.IsDiag

/-- Every vertex of `U` is reachable from `v`. -/
def Cnn (U : Finset (Fin n)) (D : Finset (Sym2 (Fin n))) (v : Fin n) : Prop :=
  v ∈ U ∧ ∀ x ∈ U, (gr D).Reachable v x

/-- `S` is connected by the edges of `D` inside `S`. -/
def Con (D : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (gr (inR D S)).Reachable x y

lemma Con.mono {D D' : Finset (Sym2 (Fin n))} {S : Finset (Fin n)} (h : Con D S) (hD : D ⊆ D') :
    Con D' S := fun x hx y hy => reach_mono (filter_subset_filter _ hD) (h x hx y hy)

lemma Wf.mono {U : Finset (Fin n)} {D D' : Finset (Sym2 (Fin n))} (h : Wf U D) (hD : D' ⊆ D) :
    Wf U D' := fun e he => h e (hD he)

lemma Wf.closed {U : Finset (Fin n)} {D : Finset (Sym2 (Fin n))} (h : Wf U D) : Closed D U :=
  fun e he => Or.inl (h e he).1

lemma Wf.inR {U R : Finset (Fin n)} {D : Finset (Sym2 (Fin n))} (h : Wf U D) :
    Wf (U ∩ R) (inR D R) := fun e he => by
  obtain ⟨he, hR⟩ := mem_filter.1 he
  exact ⟨subset_inter (h e he).1 hR, (h e he).2⟩

lemma Wf.inRc {U R : Finset (Fin n)} {D : Finset (Sym2 (Fin n))} (h : Wf U D) :
    Wf (U \ R) (RandomClusterRegular.inR D Rᶜ) := fun e he => by
  obtain ⟨he, hR⟩ := mem_filter.1 he
  refine ⟨fun x hx => Finset.mem_sdiff.2 ⟨(h e he).1 hx, mem_compl.1 (hR hx)⟩, (h e he).2⟩

lemma con_comp (D : Finset (Sym2 (Fin n))) (v : Fin n) : Con D (comp D v) := by
  intro x hx y hy
  have cl := closed_comp D v
  have a := (reach_inR cl (self_mem_comp D v) (mem_comp.1 hx)).2
  have b := (reach_inR cl (self_mem_comp D v) (mem_comp.1 hy)).2
  exact a.symm.trans b

lemma con_of_cnn {U : Finset (Fin n)} {D : Finset (Sym2 (Fin n))} {v : Fin n} (h : Wf U D)
    (hc : Cnn U D v) : Con D U := by
  intro x hx y hy
  have e : inR D U = D := filter_true_of_mem fun f hf => (h f hf).1
  rw [e]
  exact (hc.2 x hx).symm.trans (hc.2 y hy)

/-! ## Connected sets around the root -/

/-- Connected subsets of `U` containing the root cluster. -/
noncomputable def Cn (U : Finset (Fin n)) (E C : Finset (Sym2 (Fin n))) (v : Fin n) :
    Finset (Finset (Fin n)) :=
  U.powerset.filter fun S => v ∈ S ∧ comp C v ⊆ S ∧ Con (E ∪ C) S

lemma mem_Cn {U S : Finset (Fin n)} {E C : Finset (Sym2 (Fin n))} {v : Fin n} :
    S ∈ Cn U E C v ↔ S ⊆ U ∧ v ∈ S ∧ comp C v ⊆ S ∧ Con (E ∪ C) S := by
  rw [Cn, mem_filter, mem_powerset]

lemma univ_mem_Cn {U : Finset (Fin n)} {E C : Finset (Sym2 (Fin n))} {v : Fin n}
    (hw : Wf U (E ∪ C)) (hc : Cnn U (E ∪ C) v) : U ∈ Cn U E C v :=
  mem_Cn.2 ⟨Subset.refl _, hc.1, comp_sub ((hw.mono subset_union_right).closed) hc.1,
    con_of_cnn hw hc⟩

/-- A common bound for the positive and the negative part of the connected products. -/
def Bnd (τ : Fin n → ℝ) (U : Finset (Fin n)) (E C : Finset (Sym2 (Fin n))) (v : Fin n)
    (al be : ℝ) : Prop :=
  0 ≤ al ∧ 0 ≤ be ∧ ∀ S ∈ Cn U E C v, -be ≤ th τ S ∧ th τ S ≤ al

/-- The parameter range `0 ≤ x ≤ 1`, `y > 1`, with `w = y - 1` and `c = (x - 1) w - 1`. -/
structure Prm (w c : ℝ) : Prop where
  w0 : 0 < w
  lo : 0 ≤ 1 + w + c
  hi : c ≤ -1

/-- The splitting of the two rooted sums along a bridge. -/
lemma W_bridge {τ : Fin n → ℝ} {U : Finset (Fin n)} {E C : Finset (Sym2 (Fin n))}
    {v a b : Fin n} {R : Finset (Fin n)} (he : s(a, b) ∈ E) (cl : Closed (E.erase s(a, b) ∪ C) R)
    (ha : a ∉ R) (hb : b ∈ R) (hv : v ∉ R) (hbU : b ∈ U) (hva : (gr C).Reachable v a) :
    let E' := E.erase s(a, b)
    W0 w c τ U E C v
        = W0 w c τ (U \ R) (inR E' Rᶜ) (inR C Rᶜ) v *
          ((1 + w) * W0 w c τ (U ∩ R) (inR E' R) (inR C R) b
            + c * W1 w c τ (U ∩ R) (inR E' R) (inR C R) b) ∧
      W1 w c τ U E C v
        = W1 w c τ (U \ R) (inR E' Rᶜ) (inR C Rᶜ) v *
          (W0 w c τ (U ∩ R) (inR E' R) (inR C R) b
            + (w + c) * W1 w c τ (U ∩ R) (inR E' R) (inR C R) b) := by
  intro E'
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  set U1 := U \ R with hU1
  set U2 := U ∩ R with hU2
  set C1 := inR C Rᶜ with hC1
  set C2 := inR C R with hC2
  have vC1 : (gr C1).Reachable v a := by
    have clC : Closed C Rᶜ := (cl.mono subset_union_right).compl
    exact (reach_inR clC (mem_compl.2 hv) hva).2
  -- the four kinds of term
  have key : ∀ A1 ∈ (inR E' Rᶜ).powerset, ∀ A2 ∈ (inR E' R).powerset,
      let P1 := ∏ X ∈ (comps (A1 ∪ C1) U1).erase (comp (A1 ∪ C1) v), phi c τ X
      let P2 := ∏ X ∈ (comps (A2 ∪ C2) U2).erase (comp (A2 ∪ C2) b), phi c τ X
      let t1 := th τ (comp (A1 ∪ C1) v)
      let t2 := th τ (comp (A2 ∪ C2) b)
      ((∏ X ∈ (comps ((A1 ∪ A2) ∪ C) U).erase (comp ((A1 ∪ A2) ∪ C) v), phi c τ X)
          = P1 * (P2 * (1 + c * t2))) ∧
        th τ (comp ((A1 ∪ A2) ∪ C) v) = t1 ∧
        ((∏ X ∈ (comps ((A1 ∪ A2) ∪ insert s(a, b) C) U).erase
              (comp ((A1 ∪ A2) ∪ insert s(a, b) C) v), phi c τ X) = P1 * P2) ∧
        th τ (comp ((A1 ∪ A2) ∪ insert s(a, b) C) v) = t1 * t2 := by
    intro A1 h1 A2 h2 P1 P2 t1 t2
    rw [mem_powerset] at h1 h2
    obtain ⟨c1, c2⟩ := comps_split cl h1 h2
    obtain ⟨es, dj⟩ := comps_union_split (U := U) cl h1 h2
    set D := (A1 ∪ A2) ∪ C with hD
    set K1 := comps (A1 ∪ C1) U1 with hK1
    set K2 := comps (A2 ∪ C2) U2 with hK2
    have hcv : comp D v = comp (A1 ∪ C1) v := c1 v hv
    have hcb : comp D b = comp (A2 ∪ C2) b := c2 b hb
    have hca : comp D a = comp (A1 ∪ C1) v := by
      rw [c1 a ha]
      exact comp_eq_iff.2 (reach_mono subset_union_right vC1).symm
    have m2 : comp (A2 ∪ C2) b ∈ K2 := mem_image_of_mem _ (mem_inter.2 ⟨hbU, hb⟩)
    have n1 : comp (A1 ∪ C1) v ∉ K2 := by
      intro h
      obtain ⟨y, hy, e⟩ := mem_image.1 h
      have hyR := (mem_inter.1 hy).2
      have : v ∈ comp D y := by
        rw [c2 y hyR, e]
        exact self_mem_comp _ _
      have sub : D ⊆ E' ∪ C := union_subset_union
        (union_subset (h1.trans (filter_subset _ _)) (h2.trans (filter_subset _ _)))
        (Subset.refl _)
      exact hv (comp_sub (cl.mono sub) hyR this)
    have er : (K1 ∪ K2).erase (comp (A1 ∪ C1) v) = K1.erase (comp (A1 ∪ C1) v) ∪ K2 := by
      rw [erase_union_distrib, erase_eq_of_notMem n1]
    have d' : Disjoint (K1.erase (comp (A1 ∪ C1) v)) K2 := dj.mono_left (erase_subset _ _)
    refine ⟨?_, by rw [hcv], ?_⟩
    · rw [es, hcv, er, prod_union d', ← prod_erase_mul K2 _ m2]
      rfl
    -- with the bridge present the two root clusters merge
    have e' : (A1 ∪ A2) ∪ insert s(a, b) C = insert s(a, b) D := union_insert _ _ _
    rw [e']
    have sub : D ⊆ insert s(a, b) D := subset_insert _ _
    have adj : (gr (insert s(a, b) D)).Reachable a b :=
      Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 (mem_insert_self _ _), hab⟩)
    have va : (gr D).Reachable v a := comp_eq_iff.1 (hcv.trans hca.symm)
    have merged : comp (insert s(a, b) D) v = comp (A1 ∪ C1) v ∪ comp (A2 ∪ C2) b := by
      rw [← hcv, ← hcb]
      ext y
      rw [mem_union, mem_comp, mem_comp, mem_comp]
      constructor
      · intro h
        rcases reach_insert h with h | ⟨_, h | h⟩
        · exact Or.inl h
        · exact Or.inl (va.trans h.symm)
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact reach_mono sub h
        · exact (reach_mono sub va).trans (adj.trans (reach_mono sub h))
    have other : ∀ x ∈ U, x ∉ comp (A1 ∪ C1) v ∪ comp (A2 ∪ C2) b →
        comp (insert s(a, b) D) x = comp D x := by
      intro x _ hx
      rw [mem_union, ← hcv, ← hcb, mem_comp, mem_comp] at hx
      ext y
      rw [mem_comp, mem_comp]
      refine ⟨fun h => ?_, reach_mono sub⟩
      rcases reach_insert h with h | ⟨h | h, _⟩
      · exact h
      · exact absurd (va.trans h.symm) fun c => hx (Or.inl c)
      · exact absurd h.symm fun c => hx (Or.inr c)
    have rest : (comps (insert s(a, b) D) U).erase (comp (insert s(a, b) D) v)
        = K1.erase (comp (A1 ∪ C1) v) ∪ K2.erase (comp (A2 ∪ C2) b) := by
      have r0 : K1.erase (comp (A1 ∪ C1) v) ∪ K2.erase (comp (A2 ∪ C2) b)
          = ((comps D U).erase (comp D v)).erase (comp D b) := by
        rw [es, hcv, hcb, er]
        have : comp (A2 ∪ C2) b ∉ K1.erase (comp (A1 ∪ C1) v) := fun h =>
          Finset.disjoint_left.1 dj (mem_of_mem_erase h) m2
        rw [erase_union_distrib, erase_eq_of_notMem this]
      rw [r0, merged]
      ext X
      rw [mem_erase, mem_erase, mem_erase]
      constructor
      · rintro ⟨hne, hX⟩
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
        by_cases hm : x ∈ comp (A1 ∪ C1) v ∪ comp (A2 ∪ C2) b
        · rw [← merged] at hm hne
          exact absurd (comp_eq_iff.2 (mem_comp.1 hm)).symm hne
        rw [other x hx hm]
        rw [mem_union, ← hcv, ← hcb] at hm
        push Not at hm
        exact ⟨fun h => hm.2 (h ▸ self_mem_comp _ _), fun h => hm.1 (h ▸ self_mem_comp _ _),
          mem_image_of_mem _ hx⟩
      · rintro ⟨hb', hv', hX⟩
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
        have hm : x ∉ comp (A1 ∪ C1) v ∪ comp (A2 ∪ C2) b := by
          rw [mem_union, ← hcv, ← hcb, mem_comp, mem_comp, not_or]
          exact ⟨fun h => hv' (comp_eq_iff.2 h.symm), fun h => hb' (comp_eq_iff.2 h.symm)⟩
        refine ⟨fun h => hm (h ▸ self_mem_comp _ _), mem_image.2 ⟨x, hx, other x hx hm⟩⟩
    refine ⟨?_, ?_⟩
    · rw [rest, prod_union (d'.mono_right (erase_subset _ _))]
    · have dd : Disjoint (comp (A1 ∪ C1) v) (comp (A2 ∪ C2) b) := by
        refine Finset.disjoint_left.2 fun y hy1 hy2 => ?_
        rw [← hcv, mem_comp] at hy1
        rw [← hcb, mem_comp] at hy2
        have : comp D v = comp D b := comp_eq_iff.2 (hy1.trans hy2.symm)
        rw [hcv, hcb] at this
        exact n1 (this ▸ m2)
      rw [merged]
      exact prod_union dd
  have dE : ∀ A1 ∈ (inR E' Rᶜ).powerset, ∀ A2 ∈ (inR E' R).powerset,
      w ^ (A1 ∪ A2).card = w ^ A1.card * w ^ A2.card := by
    intro A1 h1 A2 h2
    rw [mem_powerset] at h1 h2
    rw [card_union_of_disjoint ((inR_disj E' E' R).mono h1 h2), pow_add]
  constructor
  · unfold W0 W1
    rw [sum_dc he C w (fun D => ∏ X ∈ (comps D U).erase (comp D v), phi c τ X)]
    change (∑ A ∈ E'.powerset, _) + w * (∑ A ∈ E'.powerset, _) = _
    rw [sum_split_edges cl, sum_split_edges cl, mul_sum, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun A1 h1 => ?_
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun A2 h2 => ?_
    obtain ⟨k1, _, k3, _⟩ := key A1 h1 A2 h2
    rw [dE A1 h1 A2 h2, k1, k3]
    ring
  · unfold W0 W1
    rw [sum_dc he C w (fun D => (∏ X ∈ (comps D U).erase (comp D v), phi c τ X)
      * th τ (comp D v))]
    change (∑ A ∈ E'.powerset, _) + w * (∑ A ∈ E'.powerset, _) = _
    rw [sum_split_edges cl, sum_split_edges cl, mul_sum, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun A1 h1 => ?_
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun A2 h2 => ?_
    obtain ⟨k1, k2, k3, k4⟩ := key A1 h1 A2 h2
    rw [dE A1 h1 A2 h2, k1, k2, k3, k4]
    ring

end RandomClusterRegular
