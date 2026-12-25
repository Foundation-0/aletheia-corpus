import Conjectures.RandomClusterRegular.SignedNode

/-!
# Section 5 of `signed.md`: one pin per component
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

variable {n : ℕ} {w c z : ℝ} {U : Finset (Fin n)} {E C : Finset (Sym2 (Fin n))} {v : Fin n}

lemma W_congr {τ τ' : Fin n → ℝ} (hw : Wf U (E ∪ C)) (hv : v ∈ U) (h : ∀ x ∈ U, τ x = τ' x) :
    W0 w c τ U E C v = W0 w c τ' U E C v ∧ W1 w c τ U E C v = W1 w c τ' U E C v := by
  have sub : ∀ A ∈ E.powerset, ∀ X ∈ comps (A ∪ C) U, th τ X = th τ' X := by
    intro A hA X hX
    have wA : Wf U (A ∪ C) := hw.mono (union_subset_union (mem_powerset.1 hA) (Subset.refl _))
    exact prod_congr rfl fun x hx => h x (comps_sub wA hX hx)
  have p : ∀ A ∈ E.powerset, ∏ X ∈ (comps (A ∪ C) U).erase (comp (A ∪ C) v), phi c τ X
      = ∏ X ∈ (comps (A ∪ C) U).erase (comp (A ∪ C) v), phi c τ' X := fun A hA =>
    prod_congr rfl fun X hX => by rw [phi, phi, sub A hA X (mem_of_mem_erase hX)]
  constructor
  · exact sum_congr rfl fun A hA => by rw [p A hA]
  · refine sum_congr rfl fun A hA => ?_
    rw [p A hA, sub A hA _ (mem_image_of_mem _ hv)]

/-! ## The pinned graph -/

/-- The least vertex of each component. -/
noncomputable def pins (E : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  univ.filter fun v => ∀ u, (gr E).Reachable v u → v ≤ u

lemma mem_pins {p : Fin n} : p ∈ pins E ↔ ∀ u, (gr E).Reachable p u → p ≤ u := by
  simp [pins]

lemma exists_pin (x : Fin n) : ∃ p ∈ pins E, (gr E).Reachable x p := by
  have ne : (comp E x).Nonempty := ⟨x, self_mem_comp _ _⟩
  have m := mem_comp.1 ((comp E x).min'_mem ne)
  refine ⟨(comp E x).min' ne, mem_pins.2 fun u hu => ?_, m⟩
  exact min'_le _ _ (mem_comp.2 (m.trans hu))

lemma pin_unique {p q : Fin n} (hp : p ∈ pins E) (hq : q ∈ pins E)
    (h : (gr E).Reachable p q) : p = q :=
  le_antisymm (mem_pins.1 hp q h) (mem_pins.1 hq p h.symm)

lemma card_pins_le : (pins E).card ≤ kc E := by
  refine card_le_card_of_injOn (comp E) (fun p _ => mem_image_of_mem _ (mem_univ p)) ?_
  intro p hp q hq h
  exact pin_unique hp hq (comp_eq_iff.1 h)

/-- Multiplier `z` away from the pins. -/
noncomputable def tP (E : Finset (Sym2 (Fin n))) (z : ℝ) : Fin n → ℝ :=
  fun x => if x ∈ pins E then 0 else z

noncomputable def Zp (w c : ℝ) (E : Finset (Sym2 (Fin n))) (z : ℝ) : ℝ :=
  Zs w c (tP E z) univ E ∅

lemma unit_tP (z0 : 0 ≤ z) (z1 : z ≤ 1) : Unit01 (tP E z) := by
  intro x
  unfold tP
  split_ifs <;> constructor <;> linarith

lemma tP_le (z0 : 0 ≤ z) (x : Fin n) : tP E z x ≤ z := by
  unfold tP
  split_ifs
  exacts [z0, le_rfl]

lemma Zp_pos (hp : Prm w c) (hw : Wf univ E) (z0 : 0 ≤ z) (z1 : z < 1) : 0 < Zp w c E z := by
  refine Zs_pos hp (Or.inr ⟨z, z1, tP_le z0⟩) (unit_tP z0 z1.le) univ E ∅ (by rwa [union_empty]) fun x _ => ?_
  obtain ⟨p, pP, r⟩ := exists_pin (E := E) x
  exact ⟨p, mem_univ _, by rwa [union_empty], by rw [tP, ite_eq_left pP]⟩

lemma th_tP (X : Finset (Fin n)) (z : ℝ) :
    th (tP E z) X = if Disjoint X (pins E) then z ^ X.card else 0 := by
  split_ifs with h
  · rw [th, ← prod_const]
    exact prod_congr rfl fun x hx => ite_eq_right (Finset.disjoint_left.1 h hx)
  · obtain ⟨x, hx, xP⟩ := not_disjoint_iff.1 h
    exact prod_eq_zero hx (ite_eq_left xP)

lemma Zp_deriv (w c : ℝ) (E : Finset (Sym2 (Fin n))) {t : ℝ} (t0 : t ≠ 0) :
    HasDerivAt (Zp w c E) ((∑ v, c * W1 w c (tP E t) univ E ∅ v) / t) t := by
  have dth : ∀ X : Finset (Fin n), HasDerivAt (fun z => th (tP E z) X)
      (X.card * th (tP E t) X / t) t := by
    intro X
    simp only [th_tP]
    split_ifs with h
    · refine (hasDerivAt_pow X.card t).congr_deriv ?_
      cases X.card with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel, pow_succ]
        field_simp
    · rw [mul_zero, zero_div]
      exact hasDerivAt_const t (0 : ℝ)
  have one : ∀ A : Finset (Sym2 (Fin n)), HasDerivAt
      (fun z => ∏ X ∈ comps (A ∪ ∅) univ, phi c (tP E z) X)
      ((∑ v, c * ((∏ X ∈ (comps (A ∪ ∅) univ).erase (comp (A ∪ ∅) v), phi c (tP E t) X) *
        th (tP E t) (comp (A ∪ ∅) v))) / t) t := by
    intro A
    have h : ∀ X ∈ comps (A ∪ ∅) univ, HasDerivAt (fun z => phi c (tP E z) X)
        (c * (X.card * th (tP E t) X / t)) t := fun X _ => by
      unfold phi
      exact ((dth X).const_mul c).const_add 1
    refine (HasDerivAt.fun_finsetProd h).congr_deriv ?_
    rw [sum_comps_card (A ∪ ∅) (fun X => c * ((∏ Y ∈ (comps (A ∪ ∅) univ).erase X,
      phi c (tP E t) Y) * th (tP E t) X)), sum_div]
    refine sum_congr rfl fun X _ => ?_
    rw [smul_eq_mul]
    ring
  have all := HasDerivAt.fun_sum (u := E.powerset) fun A _ => (one A).const_mul (w ^ A.card)
  unfold Zp Zs Zg
  refine all.congr_deriv ?_
  unfold W1
  simp only [mul_sum, ← sum_div, mul_div_assoc']
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun A _ => by ring

/-- Each rooted term of the derivative is bounded. -/
lemma pin_term_bound (hp : Prm w c) (hw : Wf univ E) {t : ℝ} (t0 : 0 ≤ t) (t1 : t < 1)
    (v : Fin n) : |c * W1 w c (tP E t) univ E ∅ v| ≤ t / (1 - t) * Zp w c E t := by
  have Z0 := Zp_pos hp hw t0 t1
  have rhs : 0 ≤ t / (1 - t) * Zp w c E t :=
    mul_nonneg (div_nonneg t0 (by linarith)) Z0.le
  by_cases vP : v ∈ pins E
  · have : W1 w c (tP E t) univ E ∅ v = 0 := by
      refine sum_eq_zero fun A _ => ?_
      have : th (tP E t) (comp (A ∪ ∅) v) = 0 :=
        prod_eq_zero (self_mem_comp _ _) (ite_eq_left vP)
      rw [this, mul_zero, mul_zero]
    rwa [this, mul_zero, abs_zero]
  set τ := tP E t with hτ
  have τ01 : Unit01 τ := unit_tP t0 t1.le
  have τv : τ v = t := ite_eq_right vP
  set R := comp E v with hR
  obtain ⟨a, b⟩ := W_comp (E := E) (U := univ) hp τ (mem_univ v)
  rw [← hR] at a b
  have cl : Closed E R := closed_comp _ _
  have e0 : ∀ X : Finset (Fin n), inR (∅ : Finset (Sym2 (Fin n))) X = ∅ := fun X => filter_empty _
  obtain ⟨w2, c2, vR⟩ := comp_state (C := ∅) (by rwa [union_empty] : Wf univ (E ∪ ∅)) (mem_univ v)
  rw [union_empty, ← hR, e0] at w2 c2
  rw [union_empty, ← hR] at vR
  have rest : 0 < Zs w c τ (univ \ R) (inR E Rᶜ) ∅ := by
    refine Zs_pos hp (Or.inr ⟨t, t1, hτ ▸ tP_le t0⟩) τ01 _ _ _ (by rw [union_empty]; exact hw.inRc) fun x hx => ?_
    obtain ⟨_, xR⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨p, pP, r⟩ := exists_pin (E := E) x
    have := reach_inR cl.compl (mem_compl.2 xR) r
    exact ⟨p, Finset.mem_sdiff.2 ⟨mem_univ _, mem_compl.1 this.1⟩,
      by rw [union_empty]; exact this.2, ite_eq_left pP⟩
  set W := W0 w c τ (univ ∩ R) (inR E R) ∅ v with hW
  set B := W1 w c (Function.update τ v 1) (univ ∩ R) (inR E R) ∅ v with hB
  have Bt : W1 w c τ (univ ∩ R) (inR E R) ∅ v = t * B := by
    rw [hB, ← τv, ← W1_update, Function.update_eq_self]
  have u01 : Unit01 (Function.update τ v t) := unit_update τ01 t0 t1.le
  have gu : Gd w c (Function.update τ v t) := Or.inr ⟨t, t1, fun x => by
    rw [Function.update_apply]
    split
    exacts [le_rfl, hτ ▸ tP_le t0 x]⟩
  have u1 : Unit01 (Function.update τ v 1) := unit_update τ01 zero_le_one le_rfl
  have B0 : 0 ≤ B := by
    have h := (inv01 (w := w) (c := c) hp gu u01 w2 c2).2.1
    rcases t0.lt_or_eq with tpos | tz
    · have e : W1 w c (Function.update τ v t) (univ ∩ R) (inR E R) ∅ v = t * B := by
        rw [W1_update]
      rw [e] at h
      exact nonneg_of_mul_nonneg_right h tpos
    have u00 : Unit01 (Function.update τ v (1 / 2)) := unit_update τ01 (by norm_num) (by norm_num)
    have g2 : Gd w c (Function.update τ v (1 / 2)) := Or.inr ⟨1 / 2, by norm_num, fun x => by
      rw [Function.update_apply]
      split
      exacts [le_rfl, (hτ ▸ tP_le t0 x).trans (by rw [← tz]; norm_num)]⟩
    have h := (inv01 (w := w) (c := c) hp g2 u00 w2 c2).2.1
    have e : W1 w c (Function.update τ v (1 / 2)) (univ ∩ R) (inR E R) ∅ v = 1 / 2 * B := by
      rw [W1_update]
    rw [e] at h
    linarith
  have one : 0 ≤ W + c * B := by
    have pos : ∀ s : ℝ, 0 < s → s < 1 → 0 < W + c * (s * B) := by
      intro s s0 s1
      have pos : 0 < Zs w c (Function.update τ v s) (univ ∩ R) (inR E R) ∅ := by
        refine Zs_pos hp (Or.inr ⟨max t s, max_lt t1 s1, fun x => ?_⟩) (unit_update τ01 s0.le s1.le)
          _ _ _ w2 fun x hx => ?_
        · rw [Function.update_apply]
          split
          exacts [le_max_right _ _, (hτ ▸ tP_le t0 x).trans (le_max_left _ _)]
        obtain ⟨p, pP, r⟩ := exists_pin (E := E) v
        have q := reach_inR cl (self_mem_comp _ _) r
        have pv : p ≠ v := fun h => vP (h ▸ pP)
        refine ⟨p, mem_inter.2 ⟨mem_univ _, q.1⟩, ?_, ?_⟩
        · rw [union_empty]
          have xv := (c2.2 x hx)
          rw [union_empty] at xv
          exact xv.symm.trans q.2
        · rw [Function.update_of_ne pv]
          exact ite_eq_left pP
      have e0 : W0 w c (Function.update τ v s) (univ ∩ R) (inR E R) ∅ v = W := W0_update _
      have e1 : W1 w c (Function.update τ v s) (univ ∩ R) (inR E R) ∅ v = s * B := by
        rw [W1_update]
      rwa [Zs_eq_W vR, e0, e1] at pos
    have lim : Filter.Tendsto (fun s : ℝ => W + c * (s * B)) (𝓝[<] 1) (𝓝 (W + c * (1 * B))) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    rw [one_mul] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact (pos s hs.1 hs.2).le
  set Z2 := Zs w c τ (univ \ R) (inR E Rᶜ) ∅ with hZ2
  have Ze : Zp w c E t = (W + c * (t * B)) * Z2 := by
    unfold Zp
    rw [← hτ, Zs_eq_W (mem_univ v), a, b, Bt]
    ring
  rw [b, Bt, Ze]
  have c0 : c ≤ 0 := by linarith [hp.hi]
  have e : |c * (t * B * Z2)| = -c * t * B * Z2 := by
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg c0
      (mul_nonneg (mul_nonneg t0 B0) rest.le))]
    ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left one (mul_nonneg t0 rest.le)
  linear_combination this

lemma Zp_zero (w c : ℝ) (E : Finset (Sym2 (Fin n))) : Zp w c E 0 = (1 + w) ^ E.card := by
  have : ∀ A ∈ E.powerset, w ^ A.card * ∏ X ∈ comps (A ∪ ∅) univ, phi c (tP E 0) X
      = w ^ A.card := by
    intro A _
    rw [prod_eq_one fun X hX => ?_, mul_one]
    have ne : X.Nonempty := card_pos.1 (comps_pos hX)
    have : th (tP E 0) X = 0 := by
      obtain ⟨x, hx⟩ := ne
      exact prod_eq_zero hx (by simp [tP])
    rw [phi, this, mul_zero, add_zero]
  unfold Zp Zs Zg
  rw [sum_congr rfl this, add_comm 1 w, ← sum_pow_mul_eq_add_pow w 1 E]
  simp

/-! ## The limit -/

lemma inR_nbr {R0 : Finset (Fin n)} (h : Closed E R0) {u : Fin n} (hu : u ∈ R0) :
    nbr (inR E R0) u = nbr E u := by
  ext x
  rw [mem_nbr, mem_nbr]
  refine ⟨fun ⟨a, b⟩ => ⟨(mem_filter.1 a).1, b⟩, fun ⟨a, b⟩ => ⟨mem_filter.2 ⟨a, ?_⟩, b⟩⟩
  rcases h _ a with s | s
  · exact s
  · exact absurd hu (Finset.disjoint_left.1 s (Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)))

lemma good_comp {G : SimpleGraph (Fin n)} {d R : ℕ} (h : Good G d E univ v d R) :
    Good G d (inR E (comp E v)) (comp E v) v d R := by
  set R0 := comp E v with hR0
  have cl : Closed E R0 := closed_comp _ _
  have le : gr (inR E R0) ≤ gr E := fromEdgeSet_mono (by exact_mod_cast filter_subset _ _)
  have mem : ∀ w, (gr (inR E R0)).Walk v w → w ∈ R0 := fun w q =>
    walk_inR_support q (self_mem_comp _ _) w q.end_mem_support
  refine ⟨fun e he => h.sub e (mem_filter.1 he).1,
    fun e he y hy => (mem_filter.1 he).2 (Sym2.mem_toFinset.2 hy), self_mem_comp _ _, ?_, ?_, ?_⟩
  · rw [inR_nbr cl (self_mem_comp _ _)]
    exact h.deg_root
  · intro w hw q hq
    rw [inR_nbr cl (mem w q)]
    exact h.deg w hw (q.mapLe le) (by rwa [Walk.length_map])
  · intro w q hq
    exact h.cyc w (q.mapLe le) (by rwa [Walk.length_map])

/-- The ratio at a vertex with a tree ball away from the pins. -/
lemma node_of_good {G : SimpleGraph (Fin n)} {d R : ℕ} (h : Good G d E univ v d R)
    (R1 : 1 ≤ R) (far : ∀ p ∈ pins E, ∀ q : (gr E).Walk v p, R ≤ q.length) :
    ∃ p, Nd w c G d (inR E (comp E v)) (comp E v) v d R {p} (fun x => if x = p then 0 else 1) ∧
      ∀ t : ℝ, ∀ x ∈ comp E v, tP E t x = t * (if x = p then 0 else 1) := by
  obtain ⟨p, pP, r⟩ := exists_pin (E := E) v
  set R0 := comp E v with hR0
  have cl : Closed E R0 := closed_comp _ _
  have q := reach_inR cl (self_mem_comp _ _) r
  have le : gr (inR E R0) ≤ gr E := fromEdgeSet_mono (by exact_mod_cast filter_subset _ _)
  have pv : v ≠ p := by
    intro e
    have := far p pP (Walk.nil.copy rfl e)
    rw [Walk.length_copy, Walk.length_nil] at this
    omega
  refine ⟨p, ⟨good_comp h, singleton_subset_iff.2 q.1, by rwa [mem_singleton], ?_, ?_, ?_, ?_, ?_⟩,
    fun t x hx => ?_⟩
  · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [mem_singleton] at hx
      exact ite_eq_right hx
    · rw [mem_singleton] at hx
      exact Or.inr (Or.inl (ite_eq_left hx))
  · intro x hx
    rw [mem_singleton] at hx
    rw [ite_eq_left hx]
    exact zero_ne_one
  · intro m hm qw
    rw [mem_singleton] at hm
    have := far p pP ((qw.mapLe le).copy rfl hm)
    rwa [Walk.length_copy, Walk.length_map] at this
  · intro a ha b hb ne
    rw [mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) ne
  · intro x hx
    exact Or.inl (reach_inR cl (self_mem_comp _ _) (mem_comp.1 hx)).2
  · have : x ∈ pins E ↔ x = p := by
      refine ⟨fun xP => ?_, fun e => e ▸ pP⟩
      exact pin_unique xP pP ((mem_comp.1 hx).symm.trans r)
    unfold tP
    simp only [this]
    split_ifs <;> ring

/-- The exceptional vertices: no tree ball, or a pin nearby. -/
noncomputable def excl (G : SimpleGraph (Fin n)) (R : ℕ) : Finset (Fin n) :=
  badSet G R ∪ (pins G.edgeFinset).biUnion fun p => ball G p R

lemma gr_edgeFinset (G : SimpleGraph (Fin n)) : gr G.edgeFinset = G := by
  rw [gr, coe_edgeFinset, fromEdgeSet_edgeSet]

lemma wf_graph (G : SimpleGraph (Fin n)) : Wf univ G.edgeFinset := fun _ he =>
  ⟨subset_univ _, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 he)⟩

lemma excl_frac (d : ℕ) (hd : 2 ≤ d) {n : ℕ → ℕ} {G : (i : ℕ) → SimpleGraph (Fin (n i))}
    (hG : LargeGirthSeq d n G) (R : ℕ) :
    Tendsto (fun i => ((excl (G i) R).card : ℝ) / n i) atTop (𝓝 0) := by
  have lim := ((hG.short (2 * R + 2)).mul_const (((d + 1) ^ R : ℕ) : ℝ)).add
    ((kc_div_tendsto hd hG).mul_const (((d + 1) ^ R : ℕ) : ℝ))
  rw [zero_mul, add_zero] at lim
  refine squeeze_zero (fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun i => ?_) lim
  have h : (excl (G i) R).card ≤ (shortSet (G i) (2 * R + 2)).card * (d + 1) ^ R
      + kc (G i).edgeFinset * (d + 1) ^ R := by
    refine (card_union_le _ _).trans (add_le_add (card_badSet (fun u => hG.reg i u) R) ?_)
    refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ _ fun p _ => card_ball (fun u => hG.reg i u) p R).trans ?_
    exact Nat.mul_le_mul_right _ card_pins_le
  have h' : ((excl (G i) R).card : ℝ) ≤ (shortSet (G i) (2 * R + 2)).card
      * (((d + 1) ^ R : ℕ) : ℝ) + kc (G i).edgeFinset * (((d + 1) ^ R : ℕ) : ℝ) := by
    exact_mod_cast h
  refine (div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  change _ = ((shortSet (G i) (2 * R + 2)).card : ℝ) / n i * _ + _
  ring

/-- The fixed point stays below the pole, so `1 + c z f(r)^d` is positive. -/
lemma ratio_below (hp : Prm w c) (hc : c < -1) (z0 : 0 < z) (z1 : z < 1) {d : ℕ} (hd : 2 ≤ d)
    {r : ℝ} (r0 : 0 ≤ r) (rz : r ≤ z) (fix : hmap w c z (d - 1) r = r) :
    0 < 1 + c * (z * fv w c r ^ d) := by
  have w0 := hp.w0
  have c0 : c < 0 := by linarith
  set α := -1 / c with hα
  have α0 : 0 < α := div_pos_of_neg_of_neg (by norm_num) c0
  have α1 : α < 1 := by rw [hα, div_lt_one_of_neg c0]; linarith
  have cα : c * α = -1 := by rw [hα, mul_div_cancel₀ _ c0.ne]
  have fα : fv w c α = α := by
    have c0' := c0.ne
    rcases hp.lo.eq_or_lt with e | lo
    · have ec : c = -(1 + w) := by linarith
      rw [fv_const e.symm, av, hα, show w + c = -1 by linarith]
    rw [fv_quot' hp (by rw [cα]; linarith), cα, show 1 + w + -1 = w by ring, div_eq_iff w0.ne', hα]
    field_simp
    ring
  have dp := dl_pos w0
  have r1 : r ≤ 1 := rz.trans z1.le
  have f0 : 0 < fv w c r := fv_pos hp (by linarith) r1
  have f1 : fv w c r ≤ 1 := (fv_mono hp r1 le_rfl).trans (fv_le_one hp)
  have dk : d - 1 ≠ 0 := by omega
  have rα : r < α := by
    by_contra h
    push Not at h
    have rpos : 0 < r := α0.trans_le h
    have d1 : 0 < 1 - α := by linarith
    set l := (1 - r) / (1 - α) with hl
    have l0 : 0 ≤ l := div_nonneg (by linarith) d1.le
    have l1 : l ≤ 1 := (div_le_one d1).2 (by linarith)
    have comb : r = l * α + (1 - l) * 1 := by rw [hl]; field_simp; ring
    have cv := fv_convex hp α1.le (le_refl 1) l0 l1
    rw [← comb, fα] at cv
    replace cv : fv w c r ≤ r := by
      refine (cv.trans (add_le_add_right (mul_le_mul_of_nonneg_left (fv_le_one hp)
        (sub_nonneg.2 l1)) _)).trans_eq ?_
      exact comb.symm
    have h2 : fv w c r ^ (d - 1) ≤ fv w c r := pow_le_of_le_one f0.le f1 dk
    unfold hmap at fix
    have h3 := mul_le_mul_of_nonneg_left (h2.trans cv) z0.le
    rw [fix] at h3
    have := mul_lt_mul_of_pos_right z1 rpos
    linarith
  have e : z * fv w c r ^ d = r * fv w c r := by
    conv_rhs => lhs; rw [← fix]
    unfold hmap
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have lt : r * fv w c r < α := (mul_le_of_le_one_right r0 f1).trans_lt rα
  have := mul_lt_mul_of_neg_left lt c0
  rw [cα] at this
  rw [e]
  linarith

/-- The limit of the derivative of `log Z / n`. -/
lemma pin_deriv_limit (hp : Prm w c) (hc : c < -1) (d : ℕ) (hd : 2 ≤ d) (z0 : 0 < z) (z1 : z < 1) :
    ∃ D : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      Tendsto (fun i => (∑ v, c * W1 w c (tP (G i).edgeFinset z) univ (G i).edgeFinset ∅ v) / z
        / Zp w c (G i).edgeFinset z / n i) atTop (𝓝 D) := by
  obtain ⟨r, r0, rz, fix, lim⟩ := root_limit hp z0 z1 d
  set ρ := z * fv w c r ^ d with hρ
  have pos := ratio_below hp hc z0 z1 hd r0 rz fix
  rw [← hρ] at pos
  set T := c * ρ / (z * (1 + c * ρ)) with hT
  refine ⟨T, fun n G hG => Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
  set g : ℝ → ℝ := fun q => c * q / (z * (1 + c * q)) with hg
  have gc : ContinuousAt g ρ := (continuousAt_const.mul continuousAt_id).div
    (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
    (mul_pos z0 pos).ne'
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 gc (ε / 2) (half_pos ε0)
  obtain ⟨L, hL⟩ := lim (δ / 2) (half_pos δ0)
  set R := max L 1 with hR
  set B := 1 / (1 - z) + |T| with hB
  have B0 : 0 ≤ B := add_nonneg (div_nonneg zero_le_one (by linarith)) (abs_nonneg _)
  have small : ∀ᶠ i in atTop, B * (((excl (G i) R).card : ℝ) / n i) < ε / 2 := by
    have := (excl_frac d hd hG R).const_mul B
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos ε0))
  filter_upwards [small, hG.top.eventually_ge_atTop 1] with i hs hn
  have nn : (0 : ℝ) < n i := by exact_mod_cast hn
  set E := (G i).edgeFinset with hE
  have hw : Wf univ E := wf_graph (G i)
  have Z0 := Zp_pos hp hw z0.le z1
  set f : Fin (n i) → ℝ := fun v => c * W1 w c (tP E z) univ E ∅ v / z / Zp w c E z with hf
  have bound : ∀ v, |f v| ≤ 1 / (1 - z) := by
    intro v
    have h := pin_term_bound hp hw z0.le z1 v
    rw [hf]
    dsimp only
    rw [abs_div, abs_div, abs_of_pos z0, abs_of_pos Z0, div_le_iff₀ Z0, div_le_iff₀ z0]
    refine h.trans (le_of_eq ?_)
    ring
  have good : ∀ v ∉ excl (G i) R, |f v - T| ≤ ε / 2 := by
    intro v hv
    rw [excl, mem_union, not_or, mem_biUnion] at hv
    have gd := good_of_notMem (fun u => hG.reg i u) hv.1
    rw [← hE] at gd
    have far : ∀ p ∈ pins E, ∀ q : (gr E).Walk v p, R ≤ q.length := by
      intro p hp' q
      by_contra h
      have le : gr E ≤ G i := (gr_edgeFinset (G i)).le
      refine hv.2 ⟨p, hp', mem_ball (G i) (q.mapLe le).reverse R ?_⟩
      rw [Walk.length_reverse, Walk.length_map]
      omega
    obtain ⟨p, node, tau⟩ := node_of_good (w := w) (c := c) gd (le_max_right _ _) far
    obtain ⟨p0, close⟩ := hL (n i) (G i) _ _ v R {p} _ (le_max_left _ _) node (by simp)
    set R0 := comp E v with hR0
    have vR : v ∈ R0 := self_mem_comp _ _
    have e0 : ∀ X : Finset (Fin (n i)), inR (∅ : Finset (Sym2 (Fin (n i)))) X = ∅ :=
      fun X => filter_empty _
    obtain ⟨w2, _, _⟩ := comp_state (C := ∅) (by rwa [union_empty] : Wf univ (E ∪ ∅)) (mem_univ v)
    rw [union_empty, ← hR0, e0, univ_inter] at w2
    obtain ⟨c0', c1'⟩ := W_congr (w := w) (c := c) (τ := tP E z)
      (τ' := fun x => z * (if x = p then 0 else 1)) w2 vR (tau z)
    rw [← c0', ← c1'] at close
    rw [← c0'] at p0
    obtain ⟨a, b⟩ := W_comp (E := E) (U := univ) hp (tP E z) (mem_univ v)
    rw [← hR0, univ_inter] at a b
    set W := W0 w c (tP E z) R0 (inR E R0) ∅ v with hW
    set V := W1 w c (tP E z) R0 (inR E R0) ∅ v with hV
    set Z2 := Zs w c (tP E z) (univ \ R0) (inR E R0ᶜ) ∅ with hZ2
    have Ze : Zp w c E z = (W + c * V) * Z2 := by
      unfold Zp
      rw [Zs_eq_W (mem_univ v), a, b]
      ring
    have Z2ne : Z2 ≠ 0 := fun h => by rw [Ze, h, mul_zero] at Z0; exact lt_irrefl _ Z0
    have ne : W + c * V ≠ 0 := fun h => by rw [Ze, h, zero_mul] at Z0; exact lt_irrefl _ Z0
    have eq : f v = g (V / W) := by
      have d1 : 1 + c * (V / W) = (W + c * V) / W := by
        have := p0.ne'
        field_simp
      rw [hf, hg]
      dsimp only
      rw [d1, b, Ze]
      have := p0.ne'
      have := z0.ne'
      field_simp
    have gT : g ρ = T := rfl
    have := hδ (x := V / W) (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq, gT] at this
    rw [eq]
    exact this.le
  have sumf : (∑ v, c * W1 w c (tP E z) univ E ∅ v) / z / Zp w c E z = ∑ v, f v := by
    rw [sum_div, sum_div]
  rw [sumf, Real.dist_eq]
  have diff : (∑ v, f v) / n i - T = (∑ v, (f v - T)) / n i := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [diff, abs_div, abs_of_pos nn, div_lt_iff₀ nn]
  have total : |∑ v, (f v - T)| ≤ B * (excl (G i) R).card + ε / 2 * n i := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_sdiff (subset_univ (excl (G i) R)), add_comm]
    refine add_le_add ?_ ?_
    · refine (sum_le_card_nsmul _ _ B fun v _ => ?_).trans (le_of_eq (by
        rw [nsmul_eq_mul, mul_comm]))
      refine (abs_sub _ _).trans ?_
      rw [hB]
      linarith [bound v]
    · refine (sum_le_card_nsmul _ _ (ε / 2) fun v hv => good v (Finset.mem_sdiff.1 hv).2).trans ?_
      rw [nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (half_pos ε0).le
      have := card_le_card (sdiff_subset (s := univ) (t := excl (G i) R))
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
  refine total.trans_lt ?_
  have := mul_lt_mul_of_pos_right hs nn
  have e : B * (((excl (G i) R).card : ℝ) / n i) * n i = B * (excl (G i) R).card := by
    field_simp
  rw [e] at this
  linarith

/-- **The pinned limit** (section 5 of `signed.md`). -/
theorem pinned_limit (hp : Prm w c) (hc : c < -1) (d : ℕ) (hd : 2 ≤ d) (z0 : 0 < z)
    (z1 : z < 1) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      Tendsto (fun i => Real.log (Zp w c (G i).edgeFinset z) / n i) atTop (𝓝 t) := by
  have ex : ∀ s : ℝ, ∃ D : ℝ, 0 < s → s < 1 → ∀ (n : ℕ → ℕ)
      (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      Tendsto (fun i => (∑ v, c * W1 w c (tP (G i).edgeFinset s) univ (G i).edgeFinset ∅ v) / s
        / Zp w c (G i).edgeFinset s / n i) atTop (𝓝 D) := by
    intro s
    by_cases h : 0 < s ∧ s < 1
    · obtain ⟨D, hD⟩ := pin_deriv_limit (w := w) (c := c) hp hc d hd h.1 h.2
      exact ⟨D, fun _ _ => hD⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose D hD using ex
  refine ⟨d / 2 * Real.log (1 + w) + ∫ s in (0 : ℝ)..z, D s, fun n G hG => ?_⟩
  set F : ℕ → ℝ → ℝ := fun i s => (∑ v, c * W1 w c (tP (G i).edgeFinset s) univ
    (G i).edgeFinset ∅ v) / s / Zp w c (G i).edgeFinset s / n i with hF
  have thz : ∀ (i : ℕ) (X : Finset (Fin (n i))),
      Continuous fun s => th (tP (G i).edgeFinset s) X := by
    intro i X
    simp only [th_tP]
    split_ifs
    exacts [continuous_pow _, continuous_const]
  have Zc : ∀ i, Continuous (Zp w c (G i).edgeFinset) := by
    intro i
    unfold Zp Zs Zg phi
    exact continuous_finsetSum _ fun A _ => continuous_const.mul
      (continuous_finsetProd _ fun X _ => continuous_const.add (continuous_const.mul (thz i X)))
  have W1c : ∀ (i : ℕ) v, Continuous fun s => W1 w c (tP (G i).edgeFinset s) univ
      (G i).edgeFinset ∅ v := by
    intro i v
    unfold W1 phi
    exact continuous_finsetSum _ fun A _ => continuous_const.mul
      ((continuous_finsetProd _ fun X _ => continuous_const.add
        (continuous_const.mul (thz i X))).mul (thz i _))
  have inI : ∀ s ∈ Set.uIcc 0 z, 0 ≤ s ∧ s < 1 := by
    intro s hs
    rw [Set.uIcc_of_le z0.le] at hs
    exact ⟨hs.1, hs.2.trans_lt z1⟩
  -- a continuous form of the derivative
  set H : ℕ → ℝ → ℝ := fun i s => (∑ A ∈ (G i).edgeFinset.powerset, w ^ A.card *
      deriv (fun u => ∏ X ∈ comps (A ∪ ∅) univ, phi c (tP (G i).edgeFinset u) X) s)
      / Zp w c (G i).edgeFinset s with hH
  have diffA : ∀ (i : ℕ) (A : Finset (Sym2 (Fin (n i)))), ContDiff ℝ 1
      (fun u => ∏ X ∈ comps (A ∪ ∅) univ, phi c (tP (G i).edgeFinset u) X) := by
    intro i A
    refine contDiff_prod fun X _ => ?_
    unfold phi
    refine contDiff_const.add (contDiff_const.mul ?_)
    simp only [th_tP]
    split_ifs
    exacts [contDiff_id.pow _, contDiff_const]
  have Hd : ∀ (i : ℕ) (s : ℝ), HasDerivAt (Zp w c (G i).edgeFinset)
      (∑ A ∈ (G i).edgeFinset.powerset, w ^ A.card *
        deriv (fun u => ∏ X ∈ comps (A ∪ ∅) univ, phi c (tP (G i).edgeFinset u) X) s) s := by
    intro i s
    unfold Zp Zs Zg
    exact HasDerivAt.fun_sum fun A _ =>
      (((diffA i A).differentiable one_ne_zero s).hasDerivAt).const_mul _
  have Hc : ∀ i, ContinuousOn (H i) (Set.uIcc 0 z) := by
    intro i
    refine ContinuousOn.div ?_ (Zc i).continuousOn fun s hs => ?_
    · exact (continuous_finsetSum _ fun A _ => continuous_const.mul
        ((diffA i A).continuous_deriv le_rfl)).continuousOn
    · exact (Zp_pos hp (wf_graph (G i)) (inI s hs).1 (inI s hs).2).ne'
  have ftc : ∀ i, ∫ s in (0 : ℝ)..z, H i s / n i
      = Real.log (Zp w c (G i).edgeFinset z) / n i
        - Real.log (Zp w c (G i).edgeFinset 0) / n i := by
    intro i
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Real.log (Zp w c (G i).edgeFinset s) / n i) (fun s hs => ?_) ?_
    · exact ((Hd i s).log (Zp_pos hp (wf_graph (G i)) (inI s hs).1 (inI s hs).2).ne').div_const _
    · exact ((Hc i).div_const _).intervalIntegrable
  have HF : ∀ (i : ℕ) (s : ℝ), s ≠ 0 → H i s / n i = F i s := by
    intro i s s0
    have e := (Hd i s).unique (Zp_deriv w c (G i).edgeFinset s0)
    rw [hH, hF]
    dsimp only
    rw [e]
  have dom : Tendsto (fun i => ∫ s in (0 : ℝ)..z, H i s / n i) atTop
      (𝓝 (∫ s in (0 : ℝ)..z, D s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 1 / (1 - z)) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun i => ?_
      refine (((Hc i).div_const _).mono Set.uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [hG.top.eventually_ge_atTop 1] with i hn
      refine MeasureTheory.ae_of_all _ fun s hs => ?_
      rw [Set.uIoc_of_le z0.le] at hs
      have s1 : s < 1 := hs.2.trans_lt z1
      have nn : (0 : ℝ) < n i := by exact_mod_cast hn
      have Z0 := Zp_pos hp (wf_graph (G i)) hs.1.le s1
      rw [HF i s hs.1.ne', hF]
      dsimp only
      rw [Real.norm_eq_abs, abs_div, abs_of_pos nn, div_le_iff₀ nn, abs_div, abs_div,
        abs_of_pos hs.1, abs_of_pos Z0, div_le_iff₀ Z0, div_le_iff₀ hs.1]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ =>
        pin_term_bound hp (wf_graph (G i)) hs.1.le s1 v).trans ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have le : s / (1 - s) ≤ 1 / (1 - z) * s := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left hs.1.le (by linarith) (by linarith [hs.2])
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le Z0.le)
        (Nat.cast_nonneg (α := ℝ) (n i))
      linear_combination this
    · refine MeasureTheory.ae_of_all _ fun s hs => ?_
      rw [Set.uIoc_of_le z0.le] at hs
      exact (hD s hs.1 (hs.2.trans_lt z1) n G hG).congr fun i => (HF i s hs.1.ne').symm
  have base : ∀ᶠ i in atTop, Real.log (Zp w c (G i).edgeFinset 0) / n i
      = d / 2 * Real.log (1 + w) := by
    filter_upwards [hG.top.eventually_ge_atTop 1] with i hn
    have nn : (n i : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n i := by exact_mod_cast hn
      exact this.ne'
    have e : (2 : ℝ) * (G i).edgeFinset.card = n i * d := by exact_mod_cast card_edges hG i
    rw [Zp_zero w c, Real.log_pow, show ((G i).edgeFinset.card : ℝ) = n i * d / 2 by
      linarith]
    field_simp
  refine (tendsto_const_nhds.add dom).congr' ?_
  filter_upwards [base] with i hi
  rw [ftc, hi]
  ring

end RandomClusterRegular
