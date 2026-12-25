import Conjectures.RandomClusterRegular.SignedRec

/-!
# Section 4 of `signed.md`: the uniform local limit of the rooted ratio
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

variable {n : ℕ} {w c z : ℝ} {U I : Finset (Fin n)} {E : Finset (Sym2 (Fin n))} {v : Fin n}
  {s : Fin n → ℝ} {G : SimpleGraph (Fin n)} {d k R M : ℕ}

/-- A rooted state on a locally tree-like graph with marks far from the root and from each
other. -/
structure Nd (w c : ℝ) (G : SimpleGraph (Fin n)) (d : ℕ) (E : Finset (Sym2 (Fin n)))
    (U : Finset (Fin n)) (v : Fin n) (k R : ℕ) (I : Finset (Fin n)) (s : Fin n → ℝ) : Prop where
  good : Good G d E U v k R
  iU : I ⊆ U
  vI : v ∉ I
  marks : IsMk w c I s
  ne1 : ∀ x ∈ I, s x ≠ 1
  far : Far E I v R
  dist : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ q : (gr E).Walk a b, R ≤ q.length
  reach : ∀ x ∈ U, (gr E).Reachable v x ∨ ∃ m ∈ I, (gr E).Reachable x m

lemma wf_of_good (h : Good G d E U v k R) : Wf U E := fun e he =>
  ⟨fun x hx => h.within e he x (Sym2.mem_toFinset.1 hx), G.not_isDiag_of_mem_edgeSet (h.sub e he)⟩

lemma walk_inR_support {S : Finset (Fin n)} {a b : Fin n} (q : (gr (inR E S)).Walk a b)
    (ha : a ∈ S) : ∀ x ∈ q.support, x ∈ S := by
  induction q with
  | nil =>
    intro x hx
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ ha
  | @cons a b c h q ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    have hb : b ∈ S := (mem_filter.1 (mem_coe.1 ((fromEdgeSet_adj _).1 h).1)).2
      (Sym2.mem_toFinset.2 (Sym2.mem_mk_right _ _))
    exact ih hb x hx

lemma sep_of_walk {J : Finset (Fin n)} {L : ℕ}
    (h : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → ∀ q : (gr E).Walk a b, L ≤ q.length) : Sep E J L := by
  intro S hS a ha b hb aJ bJ ab
  obtain ⟨q⟩ := hS a ha b hb
  have hp := q.bypass_isPath
  have len := h a aJ b bJ ab (q.bypass.mapLe
    (fromEdgeSet_mono (by exact_mod_cast filter_subset _ _)))
  have : q.bypass.support.toFinset ⊆ S := fun x hx =>
    walk_inR_support q.bypass ha x (List.mem_toFinset.1 hx)
  have c := card_le_card this
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at c
  rw [Walk.length_map] at len
  omega

lemma walk_avoid {a b : Fin n} (q : (gr E).Walk a b) (h : v ∉ q.support) :
    (gr (del E v)).Reachable a b := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons a b c hab q ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at h
    refine (Adj.reachable (del_adj.2 ⟨hab, Ne.symm h.1, ?_⟩)).trans (ih h.2)
    exact fun e => h.2 (e ▸ q.start_mem_support)

lemma reach_del_nbr {x : Fin n} (h : (gr E).Reachable v x) (xv : x ≠ v) :
    ∃ u ∈ nbr E v, (gr (del E v)).Reachable x u := by
  obtain ⟨q⟩ := h
  have hp := q.bypass_isPath
  generalize q.bypass = p at hp
  cases p with
  | nil => exact absurd rfl xv
  | @cons _ u _ hadj p =>
    rw [Walk.cons_isPath_iff] at hp
    exact ⟨u, mem_filter.2 ⟨mem_univ _, hadj⟩, (walk_avoid p hp.2).symm⟩

/-- After deleting the root every vertex still reaches a mark. -/
lemma reach_marks (h : Nd w c G d E U v k R I s) :
    ∀ x ∈ U.erase v, ∃ m ∈ U.erase v, (gr (del E v)).Reachable x m ∧ m ∈ I ∪ nbr E v := by
  intro x hx
  obtain ⟨xv, xU⟩ := mem_erase.1 hx
  have NU : ∀ u ∈ nbr E v, u ∈ U.erase v := fun u hu => by
    refine mem_erase.2 ⟨(nbr_adj hu).ne', h.good.within _ (mem_nbr.1 hu).1 _
      (Sym2.mem_mk_right _ _)⟩
  have viaRoot : (gr E).Reachable v x →
      ∃ m ∈ U.erase v, (gr (del E v)).Reachable x m ∧ m ∈ I ∪ nbr E v := by
    intro r
    obtain ⟨u, hu, ru⟩ := reach_del_nbr r xv
    exact ⟨u, NU u hu, ru, mem_union_right _ hu⟩
  rcases h.reach x xU with r | ⟨m, hm, r⟩
  · exact viaRoot r
  obtain ⟨q⟩ := r
  by_cases hv : v ∈ q.support
  · exact viaRoot (q.takeUntil v hv).reachable.symm
  refine ⟨m, mem_erase.2 ⟨fun e => h.vI (e ▸ hm), h.iU hm⟩, walk_avoid q hv, mem_union_left _ hm⟩

/-! ## Marked sums -/

lemma tJ_full (hs : IsMk w c I s) : tJ z I s I = fun x => z * s x := by
  funext x
  unfold tJ
  split_ifs with h
  · rfl
  · rw [hs.1 x h, mul_one]

lemma marked_pos (hp : Prm w c) {Es : Finset (Sym2 (Fin n))} {L : ℕ} (hs : IsMk w c I s)
    (hI : I.card ≤ M) (hz : Small w c z M L) (hsep : Sep Es I L) (hs1 : ∀ x ∈ I, s x ≠ 1)
    (hw : Wf U E) (hEs : E ⊆ Es) (hm : ∀ x ∈ U, ∃ u ∈ U, (gr E).Reachable x u ∧ u ∈ I) :
    0 < Zs w c (pin z I) U E ∅ ∧
      min (1 - z) (1 / 2) ^ M * Zs w c (pin z I) U E ∅ ≤ Zs w c (fun x => z * s x) U E ∅ := by
  have z0 := hz.z0
  have z1 := hz.z1
  have pos : 0 < Zs w c (pin z I) U E ∅ := by
    refine Zs_pos hp (gd_tJ z0.le z1 w c I _) (unit_tJ z0.le z1.le I ∅) U E ∅ (by rwa [union_empty]) fun x hx => ?_
    obtain ⟨u, hu, r, uI⟩ := hm x hx
    exact ⟨u, hu, by rwa [union_empty], by
      change pin z I u = 0
      rw [pin_apply, ite_eq_left uI]⟩
  refine ⟨pos, ?_⟩
  have h := Zs_marked hp hs hI hz hsep hs1 U E ∅ (by rwa [union_empty]) (by rwa [union_empty])
    (by simpa only [union_empty] using hm)
  have e : tJ z I s ∅ = pin z I := by
    funext x
    simp [pin, tJ]
  rw [e, tJ_full hs] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ pos.le) h
  exact pow_le_pow_of_le_one (le_min (by linarith) (by norm_num))
    ((min_le_right _ _).trans (by norm_num)) ((card_le_card inter_subset_left).trans hI)

/-- The rooted sums factor through the component of the root. -/
lemma W_comp (hp : Prm w c) (τ : Fin n → ℝ) (hv : v ∈ U) :
    let R := comp E v
    W0 w c τ U E ∅ v = W0 w c τ (U ∩ R) (inR E R) ∅ v * Zs w c τ (U \ R) (inR E Rᶜ) ∅ ∧
      W1 w c τ U E ∅ v = W1 w c τ (U ∩ R) (inR E R) ∅ v * Zs w c τ (U \ R) (inR E Rᶜ) ∅ := by
  intro R
  have cl : Closed (E ∪ ∅) R := by rw [union_empty]; exact closed_comp _ _
  have vR : v ∈ U ∩ R := mem_inter.2 ⟨hv, self_mem_comp _ _⟩
  have e0 : ∀ X : Finset (Fin n), inR (∅ : Finset (Sym2 (Fin n))) X = ∅ := fun X => filter_empty _
  have split : ∀ σ : Fin n → ℝ, Zs w c σ U E ∅
      = Zs w c σ (U ∩ R) (inR E R) ∅ * Zs w c σ (U \ R) (inR E Rᶜ) ∅ := by
    intro σ
    rw [Zs_split cl, e0, e0, mul_comm]
  have rest : ∀ t : ℝ, Zs w c (Function.update τ v t) (U \ R) (inR E Rᶜ) ∅
      = Zs w c τ (U \ R) (inR E Rᶜ) ∅ := by
    intro t
    refine sum_congr rfl fun A hA => congrArg _ (prod_congr rfl fun X hX => ?_)
    have : v ∉ X := by
      intro h
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
      obtain ⟨_, hxR⟩ := Finset.mem_sdiff.1 hx
      rw [union_empty, mem_comp] at h
      refine hxR (mem_comp.2 ?_)
      exact (reach_mono ((mem_powerset.1 hA).trans (filter_subset _ _)) h).symm
    rw [phi, phi, th_update_of_notMem this]
  have a : W0 w c τ U E ∅ v
      = W0 w c τ (U ∩ R) (inR E R) ∅ v * Zs w c τ (U \ R) (inR E Rᶜ) ∅ := by
    have h := split (Function.update τ v 0)
    rw [rest, Zs_update hv, Zs_update vR] at h
    simpa using h
  refine ⟨a, ?_⟩
  have h := split τ
  rw [Zs_eq_W hv, Zs_eq_W vR, a] at h
  have c0 : c ≠ 0 := by have := hp.hi; intro h; linarith
  refine mul_left_cancel₀ c0 ?_
  linear_combination h

lemma small_exists (hp : Prm w c) (z0 : 0 < z) (z1 : z < 1) (M : ℕ) (C : ℝ) {ε : ℝ}
    (ε0 : 0 < ε) : ∃ L, ∀ R, L ≤ R → Small w c z M R ∧ C * z ^ R ≤ ε := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one z0.le z1
  have ev : ∀ (C δ : ℝ), 0 < δ → ∀ᶠ R in atTop, C * z ^ R ≤ δ := by
    intro C δ δ0
    have h := t.const_mul C
    rw [mul_zero] at h
    exact h.eventually_le_const δ0
  have w0 := hp.w0
  obtain ⟨L, hL⟩ := eventually_atTop.1 (((ev (Kv w c ^ M) z z0).and
    (ev (w * Kv w c ^ M) (1 / 2) (by norm_num))).and (ev C ε ε0))
  refine ⟨L, fun R hR => ?_⟩
  obtain ⟨⟨a, b⟩, c'⟩ := hL R hR
  exact ⟨⟨z0, z1, a, by rwa [← mul_assoc]⟩, c'⟩

/-! ## Leaves of the recursion -/

lemma node_base (hp : Prm w c) (h : Nd w c G d E U v k R I s) (hI : I.card ≤ M)
    (hz : Small w c z (M + 1) R) :
    0 < W0 w c (fun x => z * s x) U E ∅ v ∧
      -(Kv w c ^ (M + 1) * z ^ R) * W0 w c (fun x => z * s x) U E ∅ v
        ≤ W1 w c (fun x => z * s x) U E ∅ v ∧
      W1 w c (fun x => z * s x) U E ∅ v ≤ z * W0 w c (fun x => z * s x) U E ∅ v := by
  have vU := h.good.mem
  have hw : Wf U E := wf_of_good h.good
  set R0 := comp E v with hR0
  obtain ⟨a, b⟩ := W_comp (E := E) hp (fun x => z * s x) vU
  rw [← hR0] at a b
  have dist : ∀ x ∈ insert v I, ∀ y ∈ insert v I, x ≠ y → ∀ q : (gr E).Walk x y,
      R ≤ q.length := by
    intro x hx y hy ne q
    rcases mem_insert.1 hx with ex | hxI <;> rcases mem_insert.1 hy with ey | hyI
    · exact absurd (ex.trans ey.symm) ne
    · have := h.far y hyI (q.copy ex rfl)
      rwa [Walk.length_copy] at this
    · have := h.far x hxI (q.reverse.copy ey rfl)
      rwa [Walk.length_copy, Walk.length_reverse] at this
    · exact h.dist x hxI y hyI ne q
  have sep : Sep E (insert v I) R := sep_of_walk dist
  have mk : IsMk w c (insert v I) s := by
    refine ⟨fun x hx => h.marks.1 x fun c => hx (mem_insert_of_mem c), fun x hx => ?_⟩
    rcases mem_insert.1 hx with e | hx
    · exact Or.inl (h.marks.1 x (e ▸ h.vI))
    · exact h.marks.2 x hx
  have cl : Closed (E ∪ ∅) R0 := by rw [union_empty]; exact closed_comp _ _
  have e0 : ∀ X : Finset (Fin n), inR (∅ : Finset (Sym2 (Fin n))) X = ∅ := fun X => filter_empty _
  obtain ⟨w2, c2, _⟩ := comp_state (C := ∅) (by rwa [union_empty] : Wf U (E ∪ ∅)) vU
  rw [union_empty, ← hR0, e0] at w2 c2
  have card : (insert v I).card ≤ M + 1 := (card_insert_le _ _).trans (by omega)
  have E2 : inR E R0 ∪ ∅ ⊆ E := by rw [union_empty]; exact filter_subset _ _
  obtain ⟨p, lo, hi⟩ := rho_marked hp mk card hz sep w2 c2 E2 (h.marks.1 v h.vI)
    (mem_insert_self _ _)
  -- the other components all carry marks
  have rest : 0 < Zs w c (fun x => z * s x) (U \ R0) (inR E R0ᶜ) ∅ := by
    have w1 : Wf (U \ R0) (inR E R0ᶜ) := hw.inRc
    have hm : ∀ x ∈ U \ R0, ∃ u ∈ U \ R0, (gr (inR E R0ᶜ)).Reachable x u ∧ u ∈ I := by
      intro x hx
      obtain ⟨xU, xR⟩ := Finset.mem_sdiff.1 hx
      rcases h.reach x xU with r | ⟨m, hm, r⟩
      · exact absurd (mem_comp.2 r) xR
      have cl' : Closed E R0ᶜ := (closed_comp E v).compl
      have := reach_inR cl' (mem_compl.2 xR) r
      exact ⟨m, Finset.mem_sdiff.2 ⟨h.iU hm, mem_compl.1 this.1⟩, this.2, hm⟩
    have small : Small w c z M R := by
      have K1 : 1 ≤ Kv w c := le_max_left _ _
      have le : Kv w c ^ M * z ^ R ≤ Kv w c ^ (M + 1) * z ^ R :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ K1 (Nat.le_succ M))
          (pow_nonneg hz.z0.le _)
      exact ⟨hz.z0, hz.z1, le.trans hz.le_z,
        (mul_le_mul_of_nonneg_left le hp.w0.le).trans hz.half⟩
    obtain ⟨q, r⟩ := marked_pos hp h.marks hI small
      (sep.mono (Subset.refl _) (subset_insert _ _) le_rfl) h.ne1 w1 (filter_subset _ _) hm
    refine lt_of_lt_of_le (mul_pos (pow_pos (lt_min ?_ (by norm_num)) _) q) r
    have := hz.z1
    linarith
  rw [a, b]
  refine ⟨mul_pos p rest, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right lo rest.le
    linear_combination this
  · have := mul_le_mul_of_nonneg_right hi rest.le
    linear_combination this

/-! ## One step of the recursion -/

/-- Change the multipliers on the neighbours. -/
def onN (N J : Finset (Fin n)) (α β : ℝ) (s : Fin n → ℝ) : Fin n → ℝ :=
  fun x => if x ∈ N then (if x ∈ J then α else β) else s x

/-- A bound for all the coefficients met in one step. -/
noncomputable def Gmk (w c : ℝ) (d M : ℕ) : ℝ :=
  (1 + w + (1 + w) ^ d + (1 + w) * Kv w c ^ d) * Kv w c ^ M

lemma nstep (hp : Prm w c) (z0 : 0 < z) (z1 : z < 1) (d M : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ L, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n))) (U : Finset (Fin n))
      (v : Fin n) (k R : ℕ) (I : Finset (Fin n)) (s : Fin n → ℝ) (α β : ℝ),
      L ≤ R → k ≤ d → Nd w c G d E U v k (R + 1) I s → I.card ≤ M → -dl w ≤ α → β ≤ 1 →
      (∀ u ∈ nbr E v, ∀ s', Nd w c G d (del E v) (U.erase v) u (d - 1) R
          ((I ∪ nbr E v).erase u) s' →
        0 < W0 w c (fun x => z * s' x) (U.erase v) (del E v) ∅ u ∧
          α * W0 w c (fun x => z * s' x) (U.erase v) (del E v) ∅ u
            ≤ W1 w c (fun x => z * s' x) (U.erase v) (del E v) ∅ u ∧
          W1 w c (fun x => z * s' x) (U.erase v) (del E v) ∅ u
            ≤ β * W0 w c (fun x => z * s' x) (U.erase v) (del E v) ∅ u) →
      α ≤ β →
      0 < W0 w c (fun x => z * s x) U E ∅ v ∧
        (z * fv w c α ^ k - ε) * W0 w c (fun x => z * s x) U E ∅ v
          ≤ W1 w c (fun x => z * s x) U E ∅ v ∧
        W1 w c (fun x => z * s x) U E ∅ v
          ≤ (z * fv w c β ^ k + ε) * W0 w c (fun x => z * s x) U E ∅ v := by
  have w0 := hp.w0
  have K1 : 1 ≤ Kv w c := le_max_left _ _
  set κ := min (1 - z) (1 / 2) with hκ
  have κ0 : 0 < κ := lt_min (by linarith) (by norm_num)
  have κ1 : κ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  set Γ := Gmk w c d M with hΓ
  set K := Kc w Γ (M + d) with hK
  have Γ1 : 1 ≤ Γ := by
    refine one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ K1)
    have h1 : (0 : ℝ) ≤ (1 + w) ^ d := pow_nonneg (by linarith) _
    have h2 : (0 : ℝ) ≤ (1 + w) * Kv w c ^ d := mul_nonneg (by linarith)
      (pow_nonneg (by linarith) _)
    linarith
  have KK : 1 ≤ K := Kc_one w0.le Γ1 _
  set C := ((M + d : ℕ) : ℝ) * K ^ (M + d) / κ ^ (M + d) with hC
  obtain ⟨L, hL⟩ := small_exists hp z0 z1 (M + d) C ε0
  refine ⟨L, fun n G E U v k R I s α β hR hk h hI αlo β1 child αβ => ?_⟩
  obtain ⟨small, err⟩ := hL R hR
  have vU := h.good.mem
  have hw : Wf U E := wf_of_good h.good
  set N := nbr E v with hN
  have Nk : N.card = k := h.good.deg_root
  have vN : v ∉ N := fun c => (nbr_adj c).ne rfl
  have NU : N ⊆ U.erase v := fun u hu => mem_erase.2 ⟨(nbr_adj hu).ne',
    h.good.within _ (mem_nbr.1 hu).1 _ (Sym2.mem_mk_right _ _)⟩
  have NI : ∀ x ∈ N, x ∉ I := by
    intro x hx xI
    have := h.far x xI (Walk.cons (nbr_adj hx) Walk.nil)
    have L1 : 1 ≤ R := by
      by_contra c
      have R0 : R = 0 := by omega
      have le := small.le_z
      rw [R0, pow_zero, mul_one] at le
      exact absurd (le.trans_lt z1) (not_lt.2 (one_le_pow₀ K1))
    rw [Walk.length_cons, Walk.length_nil] at this
    omega
  set I' := I ∪ N with hI'
  set U' := U.erase v with hU'
  set E' := del E v with hE'
  have I'card : I'.card ≤ M + d := (card_union_le _ _).trans (by omega)
  have I'U : I' ⊆ U' := union_subset (fun x hx => mem_erase.2 ⟨fun e => h.vI (e ▸ hx), h.iU hx⟩) NU
  have w' : Wf U' E' := del_within hw
  have reach' := reach_marks h
  rw [← hN, ← hI', ← hU', ← hE'] at reach'
  have dist' : ∀ a ∈ I', ∀ b ∈ I', a ≠ b → ∀ q : (gr E').Walk a b, R ≤ q.length := by
    have on : ∀ a ∈ I, ∀ u ∈ N, ∀ q : (gr E').Walk u a, R ≤ q.length := by
      intro a ha u hu q
      have := h.far a ha (Walk.cons (nbr_adj hu) (q.mapLe (del_le E v)))
      rw [Walk.length_cons, Walk.length_map] at this
      omega
    intro a ha b hb ne q
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · have := h.dist a ha b hb ne (q.mapLe (del_le E v))
      rw [Walk.length_map] at this
      omega
    · have := on a ha b hb q.reverse
      rwa [Walk.length_reverse] at this
    · exact on b hb a ha q
    · have := sep_nbr h.good ha hb ne q
      omega
  have sep' : Sep E' I' R := sep_of_walk dist'
  set σ : Finset (Fin n) → Fin n → ℝ := fun J => onN N J (av w c) (bv w) s with hσ
  have av1 : av w c ≠ 1 := (av_bounds hp).1.ne
  have bv1 : bv w ≠ 1 := by
    have : bv w < 1 := (div_lt_one (by linarith)).2 (by linarith)
    exact this.ne
  have mkσ : ∀ J, IsMk w c I' (σ J) := by
    intro J
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [hI', mem_union, not_or] at hx
      change onN N J (av w c) (bv w) s x = 1
      rw [onN, ite_eq_right hx.2]
      exact h.marks.1 x hx.1
    · have e : σ J x = onN N J (av w c) (bv w) s x := rfl
      rw [e]
      unfold onN
      by_cases xN : x ∈ N
      · rw [ite_eq_left xN]
        split_ifs
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rw [ite_eq_right xN]
        exact h.marks.2 x ((mem_union.1 hx).resolve_right xN)
  have ne1σ : ∀ J, ∀ x ∈ I', σ J x ≠ 1 := by
    intro J x hx
    change onN N J (av w c) (bv w) s x ≠ 1
    unfold onN
    by_cases xN : x ∈ N
    · rw [ite_eq_left xN]; split_ifs
      exacts [av1, bv1]
    · rw [ite_eq_right xN]
      exact h.ne1 x ((mem_union.1 hx).resolve_right xN)
  have zpos : ∀ J, 0 < Zs w c (pin z I') U' E' ∅ ∧
      κ ^ (M + d) * Zs w c (pin z I') U' E' ∅ ≤ Zs w c (fun x => z * σ J x) U' E' ∅ :=
    fun J => marked_pos hp (mkσ J) I'card small sep' (ne1σ J) w' (Subset.refl _) reach'
  have Zpos : ∀ J, 0 < Zs w c (fun x => z * σ J x) U' E' ∅ := fun J =>
    (mul_pos (pow_pos κ0 _) (zpos J).1).trans_le (zpos J).2
  -- changing the neighbours one at a time
  have chain : ∀ J ⊆ N, ∃ P : ℝ, fv w c α ^ J.card ≤ P ∧ P ≤ fv w c β ^ J.card ∧
      Zs w c (fun x => z * σ J x) U' E' ∅
        = Zs w c (fun x => z * σ ∅ x) U' E' ∅ * (1 + w) ^ J.card * P := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; exact ⟨1, by simp, by simp, by simp⟩
    | insert u J uJ ih =>
      intro sub
      have uN : u ∈ N := sub (mem_insert_self _ _)
      obtain ⟨P, p1, p2, pe⟩ := ih ((subset_insert _ _).trans sub)
      have uI : u ∉ I := NI u uN
      have uU : u ∈ U' := NU uN
      set s' : Fin n → ℝ := fun x => if x = u then 1 else σ J x with hs'
      have node : Nd w c G d E' U' u (d - 1) R (I'.erase u) s' := by
        have st := Good.step h.good h.far uN
        rw [← hN] at st
        have er : I'.erase u = I ∪ N.erase u := by
          rw [hI', erase_union_distrib, erase_eq_of_notMem uI]
        refine ⟨st.1, ?_, notMem_erase _ _, ?_, ?_, ?_, ?_, ?_⟩
        · exact (erase_subset _ _).trans I'U
        · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · change (if x = u then 1 else σ J x) = 1
            split_ifs with e
            · rfl
            exact (mkσ J).1 x fun c => hx (mem_erase.2 ⟨e, c⟩)
          · obtain ⟨e, hx⟩ := mem_erase.1 hx
            have : s' x = σ J x := ite_eq_right e
            rw [this]
            exact (mkσ J).2 x hx
        · intro x hx
          obtain ⟨e, hx⟩ := mem_erase.1 hx
          have : s' x = σ J x := ite_eq_right e
          rw [this]
          exact ne1σ J x hx
        · rw [er]; exact st.2
        · intro a ha b hb ne q
          exact dist' a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne q
        · intro x hx
          obtain ⟨m, _, r, mI⟩ := reach' x hx
          by_cases e : m = u
          · exact Or.inl (e ▸ r.symm)
          · exact Or.inr ⟨m, mem_erase.2 ⟨e, mI⟩, r⟩
      obtain ⟨p0, lo, hi⟩ := child u uN s' node
      set τ := fun x => z * s' x with hτ
      set A := W0 w c τ U' E' ∅ u with hA
      set B := W1 w c τ U' E' ∅ u with hB
      have τu : τ u = z := by simp [hτ, hs']
      have Bu : B = z * W1 w c (Function.update τ u 1) U' E' ∅ u := by
        rw [hB, ← W1_update, ← τu, Function.update_eq_self]
      have val : ∀ (K : Finset (Fin n)), (∀ x, x ≠ u → σ K x = σ J x) →
          Zs w c (fun x => z * σ K x) U' E' ∅ = A + c * σ K u * B := by
        intro K same
        have e : (fun x => z * σ K x) = Function.update τ u (z * σ K u) := by
          funext x
          by_cases hx : x = u
          · subst hx; simp
          · rw [Function.update_of_ne hx, hτ]
            simp only [hs', hx, ite_false, same x hx]
        rw [e, Zs_update uU, Bu]
        ring
      have vJ := val J fun _ _ => rfl
      have vI := val (insert u J) fun x hx => by
        simp only [hσ, onN, mem_insert, hx, false_or]
      have sJ : σ J u = bv w := by simp only [hσ, onN, uN, ite_true, uJ, ite_false]
      have sI : σ (insert u J) u = av w c := by
        simp only [hσ, onN, uN, ite_true, mem_insert_self]
      set ρ := B / A with hρ
      have Bρ : B = ρ * A := (div_mul_cancel₀ _ p0.ne').symm
      have ρlo : α ≤ ρ := (le_div_iff₀ p0).2 lo
      have ρhi : ρ ≤ β := (div_le_iff₀ p0).2 hi
      have ρ1 : ρ ≤ 1 := ρhi.trans β1
      have fα : fv w c α ≤ fv w c ρ := fv_mono hp ρlo ρ1
      have fβ : fv w c ρ ≤ fv w c β := fv_mono hp ρhi β1
      have f0 : 0 ≤ fv w c α := (fv_pos hp αlo (αβ.trans β1)).le
      have step : Zs w c (fun x => z * σ (insert u J) x) U' E' ∅
          = Zs w c (fun x => z * σ J x) U' E' ∅ * ((1 + w) * fv w c ρ) := by
        have w1 : (1 + w : ℝ) ≠ 0 := by positivity
        have c0 : c ≠ 0 := by have := hp.hi; intro h; linarith
        rw [vI, vJ, sI, sJ, Bρ]
        rcases hp.lo.eq_or_lt with e | lo
        · have ec : c = -(1 + w) := by linarith
          rw [fv_const e.symm, ec]
          unfold av bv
          have m1 : (-(1 + w) : ℝ) ≠ 0 := neg_ne_zero.2 w1
          rw [show w + -(1 + w) = -1 by ring]
          field_simp
        have d' := (sden_pos' hp lo ρ1).ne'
        rw [fv_quot' hp d']
        unfold av bv
        field_simp
      refine ⟨P * fv w c ρ, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem uJ, pow_succ]
        exact mul_le_mul p1 fα f0 ((pow_nonneg f0 _).trans p1)
      · rw [card_insert_of_notMem uJ, pow_succ]
        exact mul_le_mul p2 fβ (f0.trans fα) (pow_nonneg (f0.trans (fα.trans fβ)) _)
      · rw [step, pe, card_insert_of_notMem uJ, pow_succ]
        ring
  obtain ⟨P, P1, P2, Pe⟩ := chain N (Subset.refl _)
  rw [Nk] at P1 P2 Pe
  -- the identities of the deletion of the root
  set τ := fun x => z * s x with hτ
  obtain ⟨d0, d1⟩ := W_del (v := v) (c := c) w0.le hw τ
  rw [← hN, ← hU', ← hE'] at d0 d1
  have thσ : ∀ J X, th (fun x => z * σ J x) X * ∏ x ∈ X ∩ N, s x
      = th τ X * ∏ x ∈ X ∩ N, σ J x := by
    intro J X
    unfold th
    have split : ∀ f : Fin n → ℝ, ∏ x ∈ X, f x = (∏ x ∈ X ∩ N, f x) * ∏ x ∈ X \ N, f x :=
      fun f => by rw [prod_inter_mul_prod_sdiff]
    have off : ∏ x ∈ X \ N, z * σ J x = ∏ x ∈ X \ N, τ x :=
      prod_congr rfl fun x hx => by
        simp only [hσ, onN, (Finset.mem_sdiff.1 hx).2, ite_false, hτ]
    rw [split (fun x => z * σ J x), split τ, off]
    simp only [hτ, prod_mul_distrib]
    ring
  have s1N : ∀ X : Finset (Fin n), ∏ x ∈ X ∩ N, s x = 1 := fun X =>
    prod_eq_one fun x hx => h.marks.1 x (NI x (mem_inter.1 hx).2)
  have thσ' : ∀ J X, th (fun x => z * σ J x) X = th τ X * ∏ x ∈ X ∩ N, σ J x := by
    intro J X
    have := thσ J X
    rwa [s1N, mul_one] at this
  have cover : ∀ A : Finset (Sym2 (Fin n)), ∑ X ∈ comps A U', (N ∩ X).card = k := by
    intro A
    rw [← Nk, ← card_biUnion]
    · congr 1
      ext x
      simp only [mem_biUnion, mem_inter]
      constructor
      · rintro ⟨_, _, hx, _⟩; exact hx
      · exact fun hx => ⟨comp A x, mem_image_of_mem _ (NU hx), hx, self_mem_comp _ _⟩
    · exact fun X hX Y hY ne => (comps_pairwiseDisjoint A U' hX hY ne).mono
        inter_subset_right inter_subset_right
  have D0 : W0 w c τ U E ∅ v = (1 + w) ^ k * Zs w c (fun x => z * σ ∅ x) U' E' ∅ := by
    rw [d0]
    unfold Zs Zg
    rw [mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [← mul_assoc, mul_comm ((1 + w) ^ k), mul_assoc]
    congr 1
    rw [← cover (A ∪ ∅), ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun X _ => ?_
    have pb : ∏ x ∈ X ∩ N, σ ∅ x = bv w ^ (N ∩ X).card := by
      rw [inter_comm, ← prod_const]
      refine prod_congr rfl fun x hx => ?_
      simp only [hσ, onN, (mem_inter.1 hx).1, ite_true, notMem_empty, ite_false]
    have one : (1 + w) ^ (N ∩ X).card * bv w ^ (N ∩ X).card = 1 := by
      rw [← mul_pow, bv, mul_one_div_cancel (by positivity), one_pow]
    simp only [phi]
    rw [thσ', pb]
    linear_combination -(c * th τ X) * one
  set γ1 : Finset (Fin n) → ℝ := fun T =>
    (c + (1 + w) ^ (T ∩ N).card - 1) * ∏ x ∈ T \ N, s x with hγ1
  set γa : Finset (Fin n) → ℝ := fun T =>
    c * av w c ^ (T ∩ N).card * ∏ x ∈ T \ N, s x with hγa
  have traces : ∀ X : Finset (Fin n), (X ∩ I') ∩ N = N ∩ X ∧
      th τ X = z ^ X.card * ∏ x ∈ (X ∩ I') \ N, s x := by
    intro X
    constructor
    · ext x
      simp only [mem_inter, hI', mem_union]
      tauto
    · unfold th
      simp only [hτ, prod_mul_distrib, prod_const]
      congr 1
      symm
      refine prod_subset (sdiff_subset.trans inter_subset_left) fun x hx hn => ?_
      refine h.marks.1 x fun xI => hn (Finset.mem_sdiff.2 ⟨mem_inter.2 ⟨hx, mem_union_left _ xI⟩,
        fun xN => NI x xN xI⟩)
  have D1 : W1 w c τ U E ∅ v = z * Zγ w z I' γ1 U' E' ∅ := by
    have τv : τ v = z := by simp only [hτ, h.marks.1 v h.vI, mul_one]
    rw [d1, τv]
    congr 1
    refine sum_congr rfl fun A _ => congrArg _ (prod_congr rfl fun X _ => ?_)
    obtain ⟨t1, t2⟩ := traces X
    rw [fg, hγ1]
    dsimp only
    rw [t1, phi, t2]
    ring
  have Da : Zs w c (fun x => z * σ N x) U' E' ∅ = Zγ w z I' γa U' E' ∅ := by
    refine sum_congr rfl fun A _ => congrArg _ (prod_congr rfl fun X _ => ?_)
    obtain ⟨t1, t2⟩ := traces X
    have pa : ∏ x ∈ X ∩ N, σ N x = av w c ^ (N ∩ X).card := by
      rw [inter_comm, ← prod_const]
      refine prod_congr rfl fun x hx => ?_
      simp only [hσ, onN, (mem_inter.1 hx).1, ite_true]
    rw [fg, hγa]
    dsimp only
    rw [t1, phi, thσ', pa, t2]
    ring
  have cabs : |c| ≤ 1 + w := (av_bounds hp).2.2.2
  have prods : ∀ T : Finset (Fin n), |∏ x ∈ T \ N, s x| ≤ Kv w c ^ M := by
    intro T
    have e : ∏ x ∈ T \ N, s x = ∏ x ∈ (T \ N) ∩ I, s x :=
      (prod_subset inter_subset_left fun x hx hn => h.marks.1 x fun xI =>
        hn (mem_inter.2 ⟨hx, xI⟩)).symm
    rw [e, abs_prod]
    have le : ∀ x ∈ (T \ N) ∩ I, |s x| ≤ Kv w c := by
      intro x hx
      obtain ⟨b0, b1, _, _⟩ := bv_bounds (c := c) hp
      rcases h.marks.2 x (mem_inter.1 hx).2 with e | e | e | e <;> rw [e]
      · rwa [abs_one]
      · rw [abs_zero]; linarith
      · rw [abs_of_pos b0]; exact b1.trans K1
      · exact le_max_right _ _
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) le).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ K1 ((card_le_card inter_subset_right).trans hI)
  have jd : ∀ T : Finset (Fin n), (T ∩ N).card ≤ d := fun T =>
    (card_le_card inter_subset_right).trans (Nk ▸ hk)
  have coef : Coef c Γ γ1 γa := by
    have h1 : (0 : ℝ) ≤ (1 + w) ^ d := pow_nonneg (by linarith) _
    have h2 : (0 : ℝ) ≤ (1 + w) * Kv w c ^ d := mul_nonneg (by linarith)
      (pow_nonneg (by linarith) _)
    refine ⟨Γ1, by simp [hγ1], by simp [hγa], fun T => ?_, fun T => ?_, fun x => ?_⟩
    · rw [hγ1]
      dsimp only
      rw [abs_mul, hΓ, Gmk]
      refine mul_le_mul ?_ (prods T) (abs_nonneg _) (by linarith)
      have p1 : 1 ≤ (1 + w) ^ (T ∩ N).card := one_le_pow₀ (by linarith)
      have p2 : (1 + w) ^ (T ∩ N).card ≤ (1 + w) ^ d :=
        pow_le_pow_right₀ (by linarith) (jd T)
      have cb := abs_le.1 cabs
      rw [abs_le]
      constructor <;> linarith [cb.1, cb.2]
    · rw [hγa]
      dsimp only
      rw [abs_mul, hΓ, Gmk]
      refine mul_le_mul ?_ (prods T) (abs_nonneg _) (by linarith)
      rw [abs_mul, abs_pow]
      have : |c| * |av w c| ^ (T ∩ N).card ≤ (1 + w) * Kv w c ^ d := by
        refine mul_le_mul cabs ?_ (pow_nonneg (abs_nonneg _) _) (by linarith)
        exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ K1 (jd T))
      linarith
    · rw [hγ1, hγa]
      dsimp only
      have c0 : c ≠ 0 := by have := hp.hi; intro h; linarith
      have ca : c * av w c = w + c := by rw [av, mul_div_cancel₀ _ c0]
      by_cases xN : x ∈ N
      · have a : ({x} : Finset (Fin n)) ∩ N = {x} := singleton_inter_of_mem xN
        have b : ({x} : Finset (Fin n)) \ N = ∅ := by
          rw [sdiff_eq_empty_iff_subset, singleton_subset_iff]; exact xN
        rw [a, b, card_singleton, prod_empty, pow_one, pow_one, ca]
        ring
      · have a : ({x} : Finset (Fin n)) ∩ N = ∅ := singleton_inter_of_notMem xN
        have b : ({x} : Finset (Fin n)) \ N = {x} := by
          rw [Finset.sdiff_eq_self_iff_disjoint, disjoint_singleton_left]; exact xN
        rw [a, b, card_empty, prod_singleton, pow_zero, pow_zero]
        ring
  have reachγ : ∀ x ∈ U', ∃ u ∈ U', (gr (E' ∪ ∅)).Reachable x u ∧ u ∈ I' := by
    simpa only [union_empty] using reach'
  obtain ⟨_, _, diff⟩ := err_bound (w := w) (c := c) hp z0 z1 coef sep' I'card U' E' ∅
    (by rwa [union_empty]) (by rw [union_empty]) reachγ
  rw [← hK] at diff
  set Z0 := Zs w c (pin z I') U' E' ∅ with hZ0
  have Z00 : 0 < Z0 := (zpos ∅).1
  set Zb := Zs w c (fun x => z * σ ∅ x) U' E' ∅ with hZb
  have Zb0 : 0 < Zb := Zpos ∅
  set e := Zγ w z I' γ1 U' E' ∅ - Zγ w z I' γa U' E' ∅ with he
  have eb : |e| ≤ ε * Zb := by
    have m : (I' ∩ U').card ≤ M + d := (card_le_card inter_subset_left).trans I'card
    have zR : (0 : ℝ) ≤ z ^ R := pow_nonneg z0.le _
    have a : |e| ≤ ((M + d : ℕ) : ℝ) * K ^ (M + d) * z ^ R * Z0 := by
      refine diff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ zR) Z00.le)
      exact mul_le_mul (by exact_mod_cast m) (pow_le_pow_right₀ KK m) (pow_nonneg (by linarith) _)
        (Nat.cast_nonneg _)
    have b : ((M + d : ℕ) : ℝ) * K ^ (M + d) * z ^ R = C * z ^ R * κ ^ (M + d) := by
      have := (pow_pos κ0 (M + d)).ne'
      rw [hC]; field_simp
    rw [b, mul_assoc] at a
    exact a.trans (mul_le_mul err (zpos ∅).2 (mul_nonneg (pow_nonneg κ0.le _) Z00.le) ε0.le)
  have pk : (0 : ℝ) < (1 + w) ^ k := pow_pos (by linarith) _
  have pk1 : (1 : ℝ) ≤ (1 + w) ^ k := one_le_pow₀ (by linarith)
  have W1e : W1 w c τ U E ∅ v = z * P * W0 w c τ U E ∅ v + z * e := by
    rw [D1, D0, he, ← Da, Pe]
    ring
  have W0b : Zb ≤ W0 w c τ U E ∅ v := D0 ▸ le_mul_of_one_le_left Zb0.le pk1
  have W00 : 0 < W0 w c τ U E ∅ v := Zb0.trans_le W0b
  have ze : |z * e| ≤ ε * W0 w c τ U E ∅ v := by
    rw [abs_mul, abs_of_pos z0]
    refine (mul_le_of_le_one_left (abs_nonneg _) z1.le).trans (eb.trans ?_)
    exact mul_le_mul_of_nonneg_left W0b ε0.le
  obtain ⟨zl, zu⟩ := abs_le.1 ze
  refine ⟨W00, ?_, ?_⟩
  · rw [W1e]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P1 z0.le) W00.le
    linear_combination this + zl
  · rw [W1e]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P2 z0.le) W00.le
    linear_combination this + zu

/-! ## The recursion -/

lemma cont_fv (hp : Prm w c) (k : ℕ) {t ε : ℝ} (t1 : t ≤ 1) (ε0 : 0 < ε) :
    ∃ δ > 0, ∀ u, |u - t| ≤ δ → |z * fv w c u ^ k - z * fv w c t ^ k| ≤ ε := by
  have h := hm_cont (z := z) hp k t1
  rw [Metric.continuousAt_iff] at h
  obtain ⟨δ, δ0, h⟩ := h ε ε0
  refine ⟨δ / 2, half_pos δ0, fun u hu => ?_⟩
  have := h (x := u) (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at this
  exact this.le

lemma nodes (hp : Prm w c) (z0 : 0 < z) (z1 : z < 1) (d t : ℕ) :
    ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∃ L, ∀ (n : ℕ) (G : SimpleGraph (Fin n))
      (E : Finset (Sym2 (Fin n))) (U : Finset (Fin n)) (v : Fin n) (R : ℕ) (I : Finset (Fin n))
      (s : Fin n → ℝ), L ≤ R → Nd w c G d E U v (d - 1) R I s → I.card ≤ M →
      0 < W0 w c (fun x => z * s x) U E ∅ v ∧
        (lov w c z (d - 1) t - ε) * W0 w c (fun x => z * s x) U E ∅ v
          ≤ W1 w c (fun x => z * s x) U E ∅ v ∧
        W1 w c (fun x => z * s x) U E ∅ v
          ≤ (hiv w c z (d - 1) t + ε) * W0 w c (fun x => z * s x) U E ∅ v := by
  induction t with
  | zero =>
    intro M ε ε0
    obtain ⟨L, hL⟩ := small_exists hp z0 z1 (M + 1) (Kv w c ^ (M + 1)) ε0
    refine ⟨L, fun n G E U v R I s hR h hI => ?_⟩
    obtain ⟨small, err⟩ := hL R hR
    obtain ⟨p, lo, hi⟩ := node_base hp h hI small
    refine ⟨p, le_trans ?_ lo, hi.trans (mul_le_mul_of_nonneg_right ?_ p.le)⟩
    · refine mul_le_mul_of_nonneg_right ?_ p.le
      simp only [lov]
      linarith
    · simp only [hiv]
      linarith
  | succ t ih =>
    intro M ε ε0
    set k := d - 1 with hk
    have lr := lov_range hp z0.le z1.le k t
    have hr := hiv_range hp z0.le z1.le k t
    obtain ⟨δ1, δ10, c1⟩ := cont_fv (z := z) hp k (lr.2.trans z1.le) (half_pos ε0)
    obtain ⟨δ2, δ20, c2⟩ := cont_fv (z := z) hp k (hr.2.trans z1.le) (half_pos ε0)
    set δ := min (min δ1 δ2) (min (dl w) (1 - z)) with hδ
    have δ0 : 0 < δ := lt_min (lt_min δ10 δ20) (lt_min (dl_pos hp.w0) (by linarith))
    have δa : δ ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
    have δb : δ ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
    have δc : δ ≤ dl w := (min_le_right _ _).trans (min_le_left _ _)
    have δd : δ ≤ 1 - z := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨L1, h1⟩ := ih (M + d) δ δ0
    obtain ⟨L2, h2⟩ := nstep hp z0 z1 d M (half_pos ε0)
    refine ⟨max L1 L2 + 1, fun n G E U v R I s hR h hI => ?_⟩
    obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    have R1 : L1 ≤ R' := (le_max_left L1 L2).trans (by omega)
    have R2 : L2 ≤ R' := (le_max_right L1 L2).trans (by omega)
    set α := lov w c z k t - δ with hα
    set β := hiv w c z k t + δ with hβ
    have lh : lov w c z k t ≤ hiv w c z k t := by
      clear hα hβ c1 c2 δ0
      have : ∀ t, lov w c z k t ≤ hiv w c z k t := by
        intro t
        induction t with
        | zero => exact z0.le
        | succ t ih =>
          exact hmap_mono hp z0.le k (lov_range hp z0.le z1.le k t).1 ih
            ((hiv_range hp z0.le z1.le k t).2.trans z1.le)
      exact this t
    obtain ⟨p, lo, hi⟩ := h2 n G E U v k R' I s α β R2 (by omega) h hI
      (by linarith [lr.1]) (by linarith [hr.2]) (fun u hu s' node => by
        have card : ((I ∪ nbr E v).erase u).card ≤ M + d := by
          refine (card_erase_le).trans ((card_union_le _ _).trans ?_)
          have := h.good.deg_root
          omega
        exact h1 n G _ _ u R' _ s' R1 node card) (by linarith)
    refine ⟨p, le_trans (mul_le_mul_of_nonneg_right ?_ p.le) lo,
      hi.trans (mul_le_mul_of_nonneg_right ?_ p.le)⟩
    · have := (abs_le.1 (c1 α (by
        rw [hα, sub_sub_cancel_left, abs_neg, abs_of_pos δ0]; exact δa))).1
      change hmap w c z k (lov w c z k t) - ε ≤ z * fv w c α ^ k - ε / 2
      unfold hmap
      linarith
    · have := (abs_le.1 (c2 β (by
        rw [hβ, add_sub_cancel_left, abs_of_pos δ0]; exact δb))).2
      change z * fv w c β ^ k + ε / 2 ≤ hmap w c z k (hiv w c z k t) + ε
      unfold hmap
      linarith

/-- **The uniform local limit of the rooted ratio** (section 4 of `signed.md`). -/
theorem root_limit (hp : Prm w c) (z0 : 0 < z) (z1 : z < 1) (d : ℕ) :
    ∃ r, 0 ≤ r ∧ r ≤ z ∧ hmap w c z (d - 1) r = r ∧ ∀ ε > 0, ∃ L, ∀ (n : ℕ)
      (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n))) (U : Finset (Fin n)) (v : Fin n)
      (R : ℕ) (I : Finset (Fin n)) (s : Fin n → ℝ), L ≤ R → Nd w c G d E U v d R I s →
      I.card ≤ 1 →
      0 < W0 w c (fun x => z * s x) U E ∅ v ∧
        |W1 w c (fun x => z * s x) U E ∅ v / W0 w c (fun x => z * s x) U E ∅ v
          - z * fv w c r ^ d| ≤ ε := by
  set k := d - 1 with hk
  obtain ⟨r, r0, rz, tl, th⟩ := rec_limit hp z0.le z1 k
  have r1 : r ≤ 1 := rz.trans z1.le
  have fix : hmap w c z k r = r := by
    have a := ((hm_cont (z := z) hp k r1).tendsto).comp tl
    have b := tl.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique a (b.congr fun _ => rfl)
  refine ⟨r, r0, rz, fix, fun ε ε0 => ?_⟩
  obtain ⟨δ, δ0, hc⟩ := cont_fv (z := z) hp d r1 (half_pos ε0)
  set δ' := min δ (min (dl w) (1 - z)) with hδ'
  have δ'0 : 0 < δ' := lt_min δ0 (lt_min (dl_pos hp.w0) (by linarith))
  have δa : δ' ≤ δ := min_le_left _ _
  have δc : δ' ≤ dl w := (min_le_right _ _).trans (min_le_left _ _)
  have δd : δ' ≤ 1 - z := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨t, t1, t2⟩ : ∃ t, |lov w c z k t - r| ≤ δ' / 2 ∧ |hiv w c z k t - r| ≤ δ' / 2 := by
    have a := Metric.tendsto_nhds.1 tl (δ' / 2) (half_pos δ'0)
    have b := Metric.tendsto_nhds.1 th (δ' / 2) (half_pos δ'0)
    obtain ⟨t, h1, h2⟩ := (a.and b).exists
    rw [Real.dist_eq] at h1 h2
    exact ⟨t, h1.le, h2.le⟩
  have lr := lov_range hp z0.le z1.le k t
  have hr := hiv_range hp z0.le z1.le k t
  obtain ⟨L1, h1⟩ := nodes hp z0 z1 d t (1 + d) (δ' / 2) (half_pos δ'0)
  obtain ⟨L2, h2⟩ := nstep hp z0 z1 d 1 (half_pos ε0)
  refine ⟨max L1 L2 + 1, fun n G E U v R I s hR h hI => ?_⟩
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have R1 : L1 ≤ R' := (le_max_left L1 L2).trans (by omega)
  have R2 : L2 ≤ R' := (le_max_right L1 L2).trans (by omega)
  set α := lov w c z k t - δ' / 2 with hα
  set β := hiv w c z k t + δ' / 2 with hβ
  have lh : ∀ t, lov w c z k t ≤ hiv w c z k t := by
    intro t
    induction t with
    | zero => exact z0.le
    | succ t ih =>
      exact hmap_mono hp z0.le k (lov_range hp z0.le z1.le k t).1 ih
        ((hiv_range hp z0.le z1.le k t).2.trans z1.le)
  obtain ⟨p, lo, hi⟩ := h2 n G E U v d R' I s α β R2 le_rfl h hI
    (by linarith [lr.1]) (by linarith [hr.2]) (fun u hu s' node => by
      have card : ((I ∪ nbr E v).erase u).card ≤ 1 + d := by
        refine (card_erase_le).trans ((card_union_le _ _).trans ?_)
        have := h.good.deg_root
        omega
      exact h1 n G _ _ u R' _ s' R1 node card) (by linarith [lh t])
  refine ⟨p, abs_sub_le_iff.2 ⟨?_, ?_⟩⟩
  · have := (abs_le.1 (hc β (by
      obtain ⟨a, b⟩ := abs_le.1 t2
      rw [abs_le]; constructor <;> linarith))).2
    have q := (div_le_iff₀ p).2 hi
    linarith
  · have := (abs_le.1 (hc α (by
      obtain ⟨a, b⟩ := abs_le.1 t1
      rw [abs_le]; constructor <;> linarith))).1
    have q := (le_div_iff₀ p).2 lo
    linarith

end RandomClusterRegular
