import Conjectures.RandomClusterRegular.SignedBound

/-!
# Section 4 of `signed.md`: deleting the root and the finite-depth recursion
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

variable {n : ℕ} {w c z : ℝ} {U I : Finset (Fin n)} {E : Finset (Sym2 (Fin n))} {v : Fin n}
  {τ s : Fin n → ℝ}

/-! ## The vertex-deletion identity -/

lemma del_within (hw : Wf U E) : Wf (U.erase v) (del E v) := by
  intro e he
  obtain ⟨he, hv⟩ := mem_filter.1 he
  refine ⟨fun x hx => mem_erase.2 ⟨fun c => hv (c ▸ Sym2.mem_toFinset.1 hx), (hw e he).1 hx⟩,
    (hw e he).2⟩

lemma star_split (hw : Wf U E) (f : Finset (Sym2 (Fin n)) → ℝ) :
    ∑ A ∈ E.powerset, w ^ A.card * f A
      = ∑ A' ∈ (del E v).powerset, ∑ S ∈ (nbr E v).powerset,
          w ^ A'.card * w ^ S.card * f (joinv A' v S) := by
  set N := nbr E v with hN
  have hinj : Set.InjOn (fun u => s(v, u)) (N : Set (Fin n)) := fun x _ y _ h =>
    Sym2.congr_right.1 h
  have hdis : Disjoint (del E v) (N.image fun u => s(v, u)) := by
    refine Finset.disjoint_left.2 fun e he h => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.1 h
    exact (mem_filter.1 he).2 (Sym2.mem_mk_left _ _)
  have hEq : E = del E v ∪ N.image (fun u => s(v, u)) := by
    ext e
    simp only [del, mem_union, mem_filter, mem_image]
    constructor
    · intro he
      by_cases h : v ∈ e
      · obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 h
        refine Or.inr ⟨u, mem_nbr.2 ⟨he, ?_⟩, rfl⟩
        exact fun h => (hw _ he).2 (Sym2.mk_isDiag_iff.2 h)
      · exact Or.inl ⟨he, h⟩
    · rintro (⟨he, _⟩ | ⟨u, hu, rfl⟩)
      · exact he
      · exact (mem_nbr.1 hu).1
  conv_lhs => rw [show E.powerset = (del E v ∪ N.image fun u => s(v, u)).powerset by rw [← hEq]]
  rw [sum_powerset_union' hdis]
  refine sum_congr rfl fun A' hA' => ?_
  rw [powerset_image, sum_image]
  · refine sum_congr rfl fun S hS => ?_
    rw [mem_powerset] at hA' hS
    have d : Disjoint A' (S.image fun u => s(v, u)) :=
      (hdis.mono_left hA').mono_right (image_subset_image hS)
    rw [card_union_of_disjoint d, card_image_of_injOn (hinj.mono (by exact_mod_cast hS)),
      pow_add]
    unfold joinv
    rfl
  · intro x hx y hy h
    rw [mem_coe, mem_powerset] at hx hy
    have := congrArg (fun t : Finset (Sym2 (Fin n)) => (t : Set (Sym2 (Fin n)))) h
    simp only [coe_image] at this
    exact_mod_cast (Set.InjOn.image_eq_image_iff hinj (by exact_mod_cast hx)
      (by exact_mod_cast hy)).1 this

/-- Summing over the edges at a vertex factorizes over the components. -/
lemma sum_star_w (hw0 : 0 ≤ w) (C : Finset (Finset (Fin n)))
    (hC : (C : Set (Finset (Fin n))).PairwiseDisjoint id) (α β : Finset (Fin n) → ℝ)
    (N : Finset (Fin n)) (hN : N ⊆ C.biUnion id) :
    ∑ S ∈ N.powerset, w ^ S.card * ∏ X ∈ C, (if Disjoint X S then α X else β X)
      = ∏ X ∈ C, (α X + ((1 + w) ^ (N ∩ X).card - 1) * β X) := by
  have w1 : (1 + w : ℝ) ≠ 0 := by positivity
  have hp : (1 : ℝ) - w / (1 + w) = (1 + w)⁻¹ := by field_simp; ring
  have total : ∑ X ∈ C, (N ∩ X).card = N.card := by
    rw [← card_biUnion]
    · congr 1
      ext u
      simp only [mem_biUnion, mem_inter]
      constructor
      · rintro ⟨_, _, hu, _⟩
        exact hu
      · intro hu
        obtain ⟨X, hX, huX⟩ := mem_biUnion.1 (hN hu)
        exact ⟨X, hX, hu, huX⟩
    · exact fun X hX Y hY ne => (hC hX hY ne).mono inter_subset_right inter_subset_right
  have key := sum_star (p := w / (1 + w)) C hC α β N hN
  have lhs : ∑ S ∈ N.powerset, wt (w / (1 + w)) N S *
        ∏ X ∈ C, (if Disjoint X S then α X else β X)
      = (1 + w)⁻¹ ^ N.card * ∑ S ∈ N.powerset,
          w ^ S.card * ∏ X ∈ C, (if Disjoint X S then α X else β X) := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [mem_powerset] at hS
    have e : N.card = S.card + (N \ S).card := by
      rw [add_comm, card_sdiff_add_card_eq_card hS]
    rw [wt, hp, div_pow, e, pow_add, inv_pow, inv_pow]
    ring
  have rhs : ∏ X ∈ C, ((1 - w / (1 + w)) ^ (N ∩ X).card * α X
        + (1 - (1 - w / (1 + w)) ^ (N ∩ X).card) * β X)
      = (1 + w)⁻¹ ^ N.card * ∏ X ∈ C, (α X + ((1 + w) ^ (N ∩ X).card - 1) * β X) := by
    rw [← total, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun X _ => ?_
    have : (1 + w : ℝ) ^ (N ∩ X).card ≠ 0 := pow_ne_zero _ w1
    rw [hp, inv_pow]
    field_simp
  rw [lhs, rhs] at key
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero w1)) key

lemma th_Cv {A : Finset (Sym2 (Fin n))} {S : Finset (Fin n)} (hA : ∀ e ∈ A, v ∉ e)
    (hSU : S ⊆ U.erase v) (hS : v ∉ S) (τ : Fin n → ℝ) :
    th τ (comp (joinv A v S) v)
      = τ v * ∏ X ∈ comps A (U.erase v), (if Disjoint X S then 1 else th τ X) := by
  have hcv : comp (joinv A v S) v = Cv A v S :=
    comp_joinv_of_mem hA hS (mem_insert_self _ _)
  have hCv : Cv A v S
      = insert v (((comps A (U.erase v)).filter (fun X => ¬ Disjoint X S)).biUnion id) := by
    rw [Cv]
    refine congrArg (insert v) ?_
    ext y
    simp only [mem_biUnion, mem_filter, comps, mem_image, id]
    constructor
    · rintro ⟨u, hu, huy⟩
      exact ⟨comp A u, ⟨⟨u, hSU hu, rfl⟩,
        not_disjoint_iff.2 ⟨u, self_mem_comp A u, hu⟩⟩, huy⟩
    · rintro ⟨X, ⟨⟨x, _, rfl⟩, hd⟩, hy⟩
      obtain ⟨u, hu1, hu2⟩ := not_disjoint_iff.1 hd
      exact ⟨u, hu2, mem_comp.2 ((mem_comp.1 hu1).symm.trans (mem_comp.1 hy))⟩
  have hnot : v ∉ ((comps A (U.erase v)).filter (fun X => ¬ Disjoint X S)).biUnion id := by
    rw [mem_biUnion]
    rintro ⟨X, hX, hvX⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_filter.1 hX).1
    exact (mem_erase.1 hu).1 (not_reach_iso hA (mem_comp.1 hvX).symm)
  have pd : ((comps A (U.erase v)).filter (fun X => ¬ Disjoint X S) : Set (Finset (Fin n))).PairwiseDisjoint
      id := (comps_pairwiseDisjoint A (U.erase v)).subset (by
    rw [coe_filter]; exact fun X hX => hX.1)
  rw [hcv, hCv, th, prod_insert hnot, prod_biUnion pd, prod_filter]
  congr 1
  refine prod_congr rfl fun X _ => ?_
  split_ifs <;> simp_all [th]

/-- The two rooted sums after deleting the root. -/
lemma W_del (hw0 : 0 ≤ w) (hw : Wf U E) (τ : Fin n → ℝ) :
    W0 w c τ U E ∅ v
        = Zg w (fun X => phi c τ X + ((1 + w) ^ (nbr E v ∩ X).card - 1) * 1) (U.erase v)
            (del E v) ∅ ∧
      W1 w c τ U E ∅ v
        = τ v * Zg w (fun X => phi c τ X + ((1 + w) ^ (nbr E v ∩ X).card - 1) * th τ X)
            (U.erase v) (del E v) ∅ := by
  have hvN : v ∉ nbr E v := fun h => (mem_nbr.1 h).2 rfl
  have NU : nbr E v ⊆ U.erase v := fun u hu => by
    refine mem_erase.2 ⟨fun c => hvN (c ▸ hu), (hw _ (mem_nbr.1 hu).1).1 ?_⟩
    exact Sym2.mem_toFinset.2 (Sym2.mem_mk_right _ _)
  have hA : ∀ A' ∈ (del E v).powerset, ∀ e ∈ A', v ∉ e := fun A' hA' e he =>
    (mem_filter.1 (mem_powerset.1 hA' he)).2
  have cover : ∀ A' : Finset (Sym2 (Fin n)), nbr E v ⊆ (comps A' (U.erase v)).biUnion id := by
    intro A' u hu
    exact mem_biUnion.2 ⟨comp A' u, mem_image_of_mem _ (NU hu), self_mem_comp _ _⟩
  constructor
  · unfold W0 Zg
    simp only [union_empty]
    rw [star_split (v := v) hw]
    refine sum_congr rfl fun A' hA' => ?_
    rw [← sum_star_w hw0 _ (comps_pairwiseDisjoint _ _) (phi c τ) (fun _ => 1) _ (cover A'),
      mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hS' := (mem_powerset.1 hS).trans NU
    have vS : v ∉ S := fun h => hvN (mem_powerset.1 hS h)
    rw [mul_assoc]
    congr 2
    exact (others_joinv (hA A' hA') (hS'.trans (erase_subset _ _)) vS (phi c τ) 1).1
  · unfold W1 Zg
    simp only [union_empty]
    rw [star_split (v := v) hw, mul_sum]
    refine sum_congr rfl fun A' hA' => ?_
    rw [← sum_star_w hw0 _ (comps_pairwiseDisjoint _ _) (phi c τ) (th τ) _ (cover A'),
      mul_left_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hS' := (mem_powerset.1 hS).trans NU
    have vS : v ∉ S := fun h => hvN (mem_powerset.1 hS h)
    have o := (others_joinv (hA A' hA') (hS'.trans (erase_subset _ _)) vS (phi c τ) 1).1
    rw [others] at o
    rw [o, th_Cv (hA A' hA') hS' vS τ]
    have m : (∏ X ∈ comps A' (U.erase v), (if Disjoint X S then phi c τ X else 1)) *
        ∏ X ∈ comps A' (U.erase v), (if Disjoint X S then 1 else th τ X)
        = ∏ X ∈ comps A' (U.erase v), (if Disjoint X S then phi c τ X else th τ X) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun X _ => by split_ifs <;> ring
    rw [← m]
    ring

/-! ## The one-variable map -/

/-- The ratio map `(1 + (w + c) t) / (1 + w + c t)`, written so that at `c = -1 - w`, where it
is the constant `1 / (1 + w)` for `t < 1`, it takes that value at `t = 1` as well. -/
noncomputable def fv (w c t : ℝ) : ℝ := av w c + (-(w * (1 + w + c)) / c) / (1 + w + c * t)

noncomputable def dl (w : ℝ) : ℝ := 1 / (2 * (1 + w))

lemma dl_pos (hw : 0 < w) : 0 < dl w := by unfold dl; positivity

lemma fv_const (e : 1 + w + c = 0) (t : ℝ) : fv w c t = av w c := by
  rw [fv, e, mul_zero, neg_zero, zero_div, zero_div, add_zero]

lemma sden_pos (hp : Prm w c) {t : ℝ} (t1 : t < 1) : 0 < 1 + w + c * t := by
  have : c * 1 < c * t := mul_lt_mul_of_neg_left t1 (by linarith [hp.hi])
  linarith [hp.lo]

lemma sden_pos' (hp : Prm w c) (lo : 0 < 1 + w + c) {t : ℝ} (t1 : t ≤ 1) : 0 < 1 + w + c * t := by
  have : c * 1 ≤ c * t := mul_le_mul_of_nonpos_left t1 (by linarith [hp.hi])
  linarith

lemma fv_quot' (hp : Prm w c) {t : ℝ} (d : 1 + w + c * t ≠ 0) :
    fv w c t = (1 + (w + c) * t) / (1 + w + c * t) := by
  have c0 : c ≠ 0 := by have := hp.hi; intro h; linarith
  unfold fv av
  field_simp
  ring

lemma fv_quot (hp : Prm w c) {t : ℝ} (t1 : t < 1) :
    fv w c t = (1 + (w + c) * t) / (1 + w + c * t) := fv_quot' hp (sden_pos hp t1).ne'

lemma snum_pos (hp : Prm w c) (lo : 0 < 1 + w + c) {t : ℝ} (t0 : -dl w ≤ t) (t1 : t ≤ 1) :
    0 < 1 + (w + c) * t := by
  have w0 := hp.w0
  have hi := hp.hi
  rcases le_or_gt 0 t with h | h
  · rcases t1.lt_or_eq with t1 | t1
    · have : (-1) * t ≤ (w + c) * t := mul_le_mul_of_nonneg_right (by linarith) h
      linarith
    · rw [t1]; linarith
  rcases le_or_gt (w + c) 0 with k | k
  · have := mul_nonneg_of_nonpos_of_nonpos k h.le
    linarith
  have h1 : w * (-dl w) ≤ w * t := mul_le_mul_of_nonneg_left t0 w0.le
  have h2 : w * t ≤ (w + c) * t := mul_le_mul_of_nonpos_right (by linarith) h.le
  have h3 : w * dl w < 1 := by
    rw [dl, mul_one_div, div_lt_one (by positivity)]; linarith
  linarith

lemma av_pos_of (hp : Prm w c) (e : 1 + w + c = 0) : 0 < av w c ∧ av w c ≤ 1 := by
  have w0 := hp.w0
  have c0 : c < 0 := by linarith [hp.hi]
  have n : w + c < 0 := by linarith
  refine ⟨div_pos_of_neg_of_neg n c0, ?_⟩
  rw [av, div_le_one_of_neg c0]
  linarith

lemma fv_pos (hp : Prm w c) {t : ℝ} (t0 : -dl w ≤ t) (t1 : t ≤ 1) : 0 < fv w c t := by
  rcases hp.lo.eq_or_lt with e | lo
  · rw [fv_const e.symm]; exact (av_pos_of hp e.symm).1
  · rw [fv_quot' hp (sden_pos' hp lo t1).ne']
    exact div_pos (snum_pos hp lo t0 t1) (sden_pos' hp lo t1)

lemma K0_pos (hp : Prm w c) : 0 ≤ -(w * (1 + w + c)) / c :=
  div_nonneg_of_nonpos (neg_nonpos.2 (mul_nonneg hp.w0.le hp.lo)) (by linarith [hp.hi])

lemma fv_mono (hp : Prm w c) {t u : ℝ} (tu : t ≤ u) (u1 : u ≤ 1) : fv w c t ≤ fv w c u := by
  rcases hp.lo.eq_or_lt with e | lo
  · rw [fv_const e.symm, fv_const e.symm]
  unfold fv
  have : c * u ≤ c * t := mul_le_mul_of_nonpos_left tu (by linarith [hp.hi])
  have := div_le_div_of_nonneg_left (K0_pos hp) (sden_pos' hp lo u1)
    (show 1 + w + c * u ≤ 1 + w + c * t by linarith)
  linarith

lemma fv_le_one (hp : Prm w c) : fv w c 1 ≤ 1 := by
  rcases hp.lo.eq_or_lt with e | lo
  · rw [fv_const e.symm]; exact (av_pos_of hp e.symm).2
  have d := (sden_pos' hp lo (le_refl (1 : ℝ))).ne'
  rw [fv_quot' hp d, mul_one, mul_one, show 1 + (w + c) = 1 + w + c by ring]
  exact div_self_le_one _

lemma fv_convex (hp : Prm w c) {p q l : ℝ} (p1 : p ≤ 1) (q1 : q ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    fv w c (l * p + (1 - l) * q) ≤ l * fv w c p + (1 - l) * fv w c q := by
  rcases hp.lo.eq_or_lt with e | lo
  · rw [fv_const e.symm, fv_const e.symm, fv_const e.symm]
    exact le_of_eq (by ring)
  have m1 : l * p + (1 - l) * q ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left p1 l0
    have h2 := mul_le_mul_of_nonneg_left q1 (sub_nonneg.2 l1)
    linarith
  unfold fv
  set A := 1 + w + c * p with hA
  set B := 1 + w + c * q with hB
  have A0 : 0 < A := sden_pos' hp lo p1
  have B0 : 0 < B := sden_pos' hp lo q1
  have e : 1 + w + c * (l * p + (1 - l) * q) = l * A + (1 - l) * B := by rw [hA, hB]; ring
  have M0 : 0 < l * A + (1 - l) * B := e ▸ sden_pos' hp lo m1
  have inv : 1 / (l * A + (1 - l) * B) ≤ l / A + (1 - l) / B := by
    rw [div_add_div _ _ A0.ne' B0.ne', div_le_div_iff₀ M0 (mul_pos A0 B0)]
    have : 0 ≤ l * (1 - l) * (A - B) ^ 2 :=
      mul_nonneg (mul_nonneg l0 (sub_nonneg.2 l1)) (sq_nonneg _)
    linear_combination this
  have := mul_le_mul_of_nonneg_left inv (K0_pos hp)
  rw [e]
  linear_combination this

/-- The map of the recursion. -/
noncomputable def hmap (w c z : ℝ) (k : ℕ) (t : ℝ) : ℝ := z * fv w c t ^ k

noncomputable def lov (w c z : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => hmap w c z k (lov w c z k t)

noncomputable def hiv (w c z : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => z
  | t + 1 => hmap w c z k (hiv w c z k t)

lemma hm_range (hp : Prm w c) (z0 : 0 ≤ z) (z1 : z ≤ 1) (k : ℕ) {t : ℝ} (t0 : 0 ≤ t)
    (tz : t ≤ z) : 0 ≤ hmap w c z k t ∧ hmap w c z k t ≤ z := by
  have d := dl_pos hp.w0
  have f0 := (fv_pos hp (by linarith : -dl w ≤ t) (tz.trans z1)).le
  have f1 := (fv_mono hp (tz.trans z1) le_rfl).trans (fv_le_one hp)
  exact ⟨mul_nonneg z0 (pow_nonneg f0 _), mul_le_of_le_one_right z0 (pow_le_one₀ f0 f1)⟩

lemma hmap_mono (hp : Prm w c) (z0 : 0 ≤ z) (k : ℕ) {t u : ℝ} (t0 : 0 ≤ t) (tu : t ≤ u)
    (u1 : u ≤ 1) : hmap w c z k t ≤ hmap w c z k u := by
  have d := dl_pos hp.w0
  have f0 := (fv_pos hp (by linarith : -dl w ≤ t) (tu.trans u1)).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f0 (fv_mono hp tu u1) _) z0

lemma lov_range (hp : Prm w c) (z0 : 0 ≤ z) (z1 : z ≤ 1) (k : ℕ) :
    ∀ t, 0 ≤ lov w c z k t ∧ lov w c z k t ≤ z
  | 0 => ⟨le_rfl, z0⟩
  | t + 1 => hm_range hp z0 z1 k (lov_range hp z0 z1 k t).1 (lov_range hp z0 z1 k t).2

lemma hiv_range (hp : Prm w c) (z0 : 0 ≤ z) (z1 : z ≤ 1) (k : ℕ) :
    ∀ t, 0 ≤ hiv w c z k t ∧ hiv w c z k t ≤ z
  | 0 => ⟨z0, le_rfl⟩
  | t + 1 => hm_range hp z0 z1 k (hiv_range hp z0 z1 k t).1 (hiv_range hp z0 z1 k t).2

lemma hm_cont (hp : Prm w c) (k : ℕ) {t : ℝ} (t1 : t ≤ 1) : ContinuousAt (hmap w c z k) t := by
  unfold hmap
  refine continuousAt_const.mul (ContinuousAt.pow ?_ _)
  rcases hp.lo.eq_or_lt with e | lo
  · rw [show fv w c = fun _ => av w c from funext (fv_const e.symm)]
    exact continuousAt_const
  have d := (sden_pos' hp lo t1).ne'
  unfold fv
  exact continuousAt_const.add (continuousAt_const.div
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) d)

/-- Below the value `1` the recursion has only one fixed point. -/
lemma hm_unique (hp : Prm w c) (z0 : 0 ≤ z) (z1 : z < 1) (k : ℕ) {r1 r2 : ℝ} (a0 : 0 ≤ r1)
    (a : r1 < r2) (b : r2 ≤ z) (e1 : hmap w c z k r1 = r1) (e2 : hmap w c z k r2 = r2) : False := by
  have r11 : r1 < 1 := a.trans_le (b.trans z1.le)
  set l := (1 - r2) / (1 - r1) with hl
  have d0 : 0 < 1 - r1 := by linarith
  have l0 : 0 ≤ l := div_nonneg (by linarith) d0.le
  have l1 : l < 1 := (div_lt_one d0).2 (by linarith)
  have comb : r2 = l * r1 + (1 - l) * 1 := by
    rw [hl]; field_simp; ring
  have dp := dl_pos hp.w0
  have f0 : 0 ≤ fv w c r1 := (fv_pos hp (by linarith) r11.le).le
  have f2 : 0 ≤ fv w c r2 := (fv_pos hp (by linarith) (b.trans z1.le)).le
  have cv := fv_convex hp r11.le (le_refl 1) l0 l1.le
  rw [← comb] at cv
  replace cv := cv.trans (add_le_add_right (mul_le_mul_of_nonneg_left (fv_le_one hp)
    (sub_nonneg.2 l1.le)) _)
  have pw : (l * fv w c r1 + (1 - l) * 1) ^ k ≤ l * fv w c r1 ^ k + (1 - l) * 1 ^ k := by
    have := (convexOn_pow k).2 (Set.mem_Ici.2 f0) (Set.mem_Ici.2 (zero_le_one (α := ℝ))) l0
      (sub_nonneg.2 l1.le) (by ring)
    simpa only [smul_eq_mul] using this
  rw [one_pow] at pw
  have h := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ f2 cv k).trans pw) z0
  unfold hmap at e1 e2
  rw [e2] at h
  have : z * (l * fv w c r1 ^ k + (1 - l) * 1) = l * r1 + (1 - l) * z := by
    linear_combination l * e1
  rw [this] at h
  have := mul_lt_mul_of_pos_left z1 (sub_pos.2 l1)
  linarith

/-- Both bounds of the recursion converge to the same value. -/
lemma rec_limit (hp : Prm w c) (z0 : 0 ≤ z) (z1 : z < 1) (k : ℕ) :
    ∃ r, 0 ≤ r ∧ r ≤ z ∧ Tendsto (lov w c z k) atTop (𝓝 r) ∧
      Tendsto (hiv w c z k) atTop (𝓝 r) := by
  have lr := lov_range hp z0 z1.le k
  have hr := hiv_range hp z0 z1.le k
  have lm : Monotone (lov w c z k) := by
    refine monotone_nat_of_le_succ fun t => ?_
    induction t with
    | zero => exact (lr 1).1
    | succ t ih => exact hmap_mono hp z0 k (lr t).1 ih ((lr _).2.trans z1.le)
  have ha : Antitone (hiv w c z k) := by
    refine antitone_nat_of_succ_le fun t => ?_
    induction t with
    | zero => exact (hr 1).2
    | succ t ih => exact hmap_mono hp z0 k (hr _).1 ih ((hr _).2.trans z1.le)
  have bl : BddAbove (Set.range (lov w c z k)) := ⟨z, by rintro _ ⟨t, rfl⟩; exact (lr t).2⟩
  have bh : BddBelow (Set.range (hiv w c z k)) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hr t).1⟩
  have tl := tendsto_atTop_ciSup lm bl
  have th := tendsto_atTop_ciInf ha bh
  set r1 := ⨆ t, lov w c z k t
  set r2 := ⨅ t, hiv w c z k t
  have r10 : 0 ≤ r1 := ge_of_tendsto' tl fun t => (lr t).1
  have r1z : r1 ≤ z := le_of_tendsto' tl fun t => (lr t).2
  have r20 : 0 ≤ r2 := ge_of_tendsto' th fun t => (hr t).1
  have r2z : r2 ≤ z := le_of_tendsto' th fun t => (hr t).2
  have fix : ∀ (u : ℕ → ℝ) (r : ℝ), (∀ t, u (t + 1) = hmap w c z k (u t)) → r ≤ 1 →
      Tendsto u atTop (𝓝 r) → hmap w c z k r = r := by
    intro u r hu r1' h
    have a := ((hm_cont (z := z) hp k r1').tendsto).comp h
    have b := h.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique a (b.congr fun t => hu t)
  have e1 := fix _ r1 (fun _ => rfl) (r1z.trans z1.le) tl
  have e2 := fix _ r2 (fun _ => rfl) (r2z.trans z1.le) th
  have eq : r1 = r2 := by
    rcases lt_trichotomy r1 r2 with h | h | h
    · exact (hm_unique hp z0 z1 k r10 h r2z e1 e2).elim
    · exact h
    · exact (hm_unique hp z0 z1 k r20 h r1z e2 e1).elim
  exact ⟨r1, r10, r1z, tl, eq ▸ th⟩

end RandomClusterRegular
