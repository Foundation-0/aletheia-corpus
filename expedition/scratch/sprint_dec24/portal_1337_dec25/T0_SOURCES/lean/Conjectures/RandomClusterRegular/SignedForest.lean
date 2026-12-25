import Conjectures.RandomClusterRegular.SignedMarks

/-!
# Section 2 of `signed.md`

Separated multipliers of either sign.
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

variable {n : ℕ} {w c z : ℝ} {U S I0 : Finset (Fin n)} {E C D Es : Finset (Sym2 (Fin n))}
  {v : Fin n} {M L : ℕ}

/-- The multiplier `a` of `signed.md`. -/
noncomputable def av (w c : ℝ) : ℝ := (w + c) / c

/-- The multiplier `b` of `signed.md`. -/
noncomputable def bv (w : ℝ) : ℝ := 1 / (1 + w)

noncomputable def Kv (w c : ℝ) : ℝ := max 1 |av w c|

/-- Every connected set containing two distinct marks has at least `L` vertices. -/
def Sep (Es : Finset (Sym2 (Fin n))) (I : Finset (Fin n)) (L : ℕ) : Prop :=
  ∀ S, Con Es S → ∀ a ∈ S, ∀ b ∈ S, a ∈ I → b ∈ I → a ≠ b → L ≤ S.card

lemma Sep.mono {Es Es' : Finset (Sym2 (Fin n))} {I J : Finset (Fin n)} {L L' : ℕ}
    (h : Sep Es I L) (hE : Es' ⊆ Es) (hI : J ⊆ I) (hL : L' ≤ L) : Sep Es' J L' :=
  fun S hS a ha b hb ha' hb' hab => hL.trans (h S (hS.mono hE) a ha b hb (hI ha') (hI hb') hab)

/-- The smallness of the error `K ^ M z ^ L`. -/
structure Small (w c z : ℝ) (M L : ℕ) : Prop where
  z0 : 0 < z
  z1 : z < 1
  le_z : Kv w c ^ M * z ^ L ≤ z
  half : w * (Kv w c ^ M * z ^ L) ≤ 1 / 2

/-- A marking: `s x = 1` off the marks. -/
def IsMk (w c : ℝ) (I : Finset (Fin n)) (s : Fin n → ℝ) : Prop :=
  (∀ x ∉ I, s x = 1) ∧ ∀ x ∈ I, s x = 1 ∨ s x = 0 ∨ s x = bv w ∨ s x = av w c

lemma av_bounds (hp : Prm w c) : av w c < 1 ∧ -1 ≤ c * av w c ∧ c * av w c < w ∧ |c| ≤ 1 + w := by
  have := hp.w0
  have := hp.lo
  have := hp.hi
  have c0 : c < 0 := by linarith
  have e : c * av w c = w + c := by rw [av, mul_div_cancel₀ _ c0.ne]
  refine ⟨?_, by rw [e]; linarith, by rw [e]; linarith, by rw [abs_of_neg c0]; linarith⟩
  rw [av, div_lt_one_of_neg c0]
  linarith

lemma bv_bounds (hp : Prm w c) : 0 < bv w ∧ bv w ≤ 1 ∧ -1 ≤ c * bv w ∧ c * bv w ≤ 0 := by
  have w0 := hp.w0
  have := hp.lo
  have := hp.hi
  have h : (0 : ℝ) < 1 + w := by linarith
  have b0 : 0 < bv w := div_pos one_pos h
  refine ⟨b0, (div_le_one h).2 (by linarith), ?_, mul_nonpos_of_nonpos_of_nonneg (by linarith) b0.le⟩
  rw [bv, mul_one_div, le_div_iff₀ h]
  linarith

/-- The bounds on a connected product of marked multipliers. -/
lemma th_marked (hp : Prm w c) {s : Fin n → ℝ} (hs : IsMk w c I0 s) (hI : I0.card ≤ M)
    (hz : Small w c z M L) (hsep : Sep Es I0 L) (hS : Con Es S) (hne : S.Nonempty) :
    th (fun x => z * s x) S ≤ z ∧
      ∀ v ∈ S, s v = 1 → v ∈ I0 → -(Kv w c ^ M * z ^ L) ≤ th (fun x => z * s x) S := by
  have z0 := hz.z0
  have z1 := hz.z1
  obtain ⟨a1, _, _, _⟩ := av_bounds (w := w) (c := c) hp
  obtain ⟨b0, b1, _, _⟩ := bv_bounds (w := w) (c := c) hp
  have K1 : 1 ≤ Kv w c := le_max_left _ _
  have sK : ∀ x, |s x| ≤ Kv w c := by
    intro x
    by_cases hx : x ∈ I0
    · rcases hs.2 x hx with h | h | h | h
      · rw [h, abs_one]; exact K1
      · rw [h, abs_zero]; linarith
      · rw [h, abs_of_pos b0]; exact b1.trans K1
      · rw [h]; exact le_max_right _ _
    · rw [hs.1 x hx, abs_one]; exact K1
  have s1 : ∀ x, s x ≤ 1 := by
    intro x
    by_cases hx : x ∈ I0
    · rcases hs.2 x hx with h | h | h | h
      · rw [h]
      · rw [h]; exact zero_le_one
      · rw [h]; exact b1
      · rw [h]; exact a1.le
    · rw [hs.1 x hx]
  have e : th (fun x => z * s x) S = z ^ S.card * ∏ x ∈ S ∩ I0, s x := by
    unfold th
    rw [prod_mul_distrib, prod_const]
    congr 1
    exact (prod_subset inter_subset_left fun x hx h =>
      hs.1 x fun c => h (mem_inter.2 ⟨hx, c⟩)).symm
  have big : (∃ a ∈ S, ∃ b ∈ S, a ∈ I0 ∧ b ∈ I0 ∧ a ≠ b) →
      |th (fun x => z * s x) S| ≤ Kv w c ^ M * z ^ L := by
    rintro ⟨a, ha, b, hb, ha', hb', hab⟩
    have hL := hsep S hS a ha b hb ha' hb' hab
    rw [e, abs_mul, abs_pow, abs_of_pos z0, abs_prod, mul_comm]
    refine mul_le_mul ?_ (pow_le_pow_of_le_one z0.le z1.le hL) (pow_nonneg z0.le _)
      (pow_nonneg (by linarith) _)
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun x _ => sK x).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ K1 ((card_le_card inter_subset_right).trans hI)
  constructor
  · by_cases h : ∃ a ∈ S, ∃ b ∈ S, a ∈ I0 ∧ b ∈ I0 ∧ a ≠ b
    · exact (le_abs_self _).trans ((big h).trans hz.le_z)
    have one : ∏ x ∈ S ∩ I0, s x ≤ 1 := by
      rcases (S ∩ I0).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
      · rw [h0, prod_empty]
      have : S ∩ I0 = {x} := by
        refine eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩
        by_contra hne
        rw [mem_inter] at hx hy
        exact h ⟨y, hy.1, x, hx.1, hy.2, hx.2, hne⟩
      rw [this, prod_singleton]
      exact s1 x
    have pz : z ^ S.card ≤ z := by
      have := pow_le_pow_of_le_one z0.le z1.le hne.card_pos
      rwa [pow_one] at this
    rw [e]
    exact (mul_le_mul_of_nonneg_left one (pow_nonneg z0.le _)).trans (by rw [mul_one]; exact pz)
  · intro v hv sv vI
    have nn : 0 ≤ Kv w c ^ M * z ^ L :=
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg z0.le _)
    by_cases h : ∃ x ∈ S, x ∈ I0 ∧ x ≠ v
    · obtain ⟨x, hx, xI, xv⟩ := h
      exact (abs_le.1 (big ⟨x, hx, v, hv, xI, vI, xv⟩)).1
    have : 0 ≤ ∏ x ∈ S ∩ I0, s x := by
      refine prod_nonneg fun x hx => ?_
      rw [mem_inter] at hx
      have : x = v := by
        by_contra hne
        exact h ⟨x, hx.1, hx.2, hne⟩
      rw [this, sv]
      exact zero_le_one
    rw [e]
    exact le_trans (neg_nonpos.2 nn) (mul_nonneg (pow_nonneg z0.le _) this)

/-- The rooted ratio with separated marks, the root being an unmarked point of the separated
set. -/
lemma rho_marked (hp : Prm w c) {s : Fin n → ℝ} (hs : IsMk w c I0 s) (hI : I0.card ≤ M)
    (hz : Small w c z M L) (hsep : Sep Es I0 L) (hw : Wf U (E ∪ C)) (hc : Cnn U (E ∪ C) v)
    (hEs : E ∪ C ⊆ Es) (sv : s v = 1) (vI : v ∈ I0) :
    0 < W0 w c (fun x => z * s x) U E C v ∧
      -(Kv w c ^ M * z ^ L) * W0 w c (fun x => z * s x) U E C v
        ≤ W1 w c (fun x => z * s x) U E C v ∧
      W1 w c (fun x => z * s x) U E C v ≤ z * W0 w c (fun x => z * s x) U E C v := by
  have nn : 0 ≤ Kv w c ^ M * z ^ L :=
    mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (pow_nonneg hz.z0.le _)
  refine inv hp _ hz.z0.le (Or.inl hz.z1) (Es := Es)
    (fun S hS hne => (th_marked hp hs hI hz hsep hS hne).1) E U C v hw hc hEs _ _
    ⟨hz.z0.le, nn, fun S hS => ?_⟩
  rw [mem_Cn] at hS
  have hS' := hS.2.2.2.mono hEs
  have h := th_marked hp hs hI hz hsep hS' ⟨v, hS.2.1⟩
  exact ⟨h.2 v hS.2.1 sv vI, h.1⟩

/-- The multipliers with only the marks in `J` released. -/
def tJ (z : ℝ) (I0 : Finset (Fin n)) (s : Fin n → ℝ) (J : Finset (Fin n)) : Fin n → ℝ :=
  fun x => if x ∈ I0 then (if x ∈ J then z * s x else 0) else z

lemma unit_tJ (z0 : 0 ≤ z) (z1 : z ≤ 1) (I0 J : Finset (Fin n)) :
    Unit01 (tJ z I0 (fun _ => 1) J) := by
  intro x
  unfold tJ
  split_ifs <;> constructor <;> linarith

lemma gd_tJ (z0 : 0 ≤ z) (z1 : z < 1) (w c : ℝ) (I0 : Finset (Fin n)) (s : Fin n → ℝ) :
    Gd w c (tJ z I0 s ∅) := by
  refine Or.inr ⟨z, z1, fun x => ?_⟩
  unfold tJ
  simp only [notMem_empty, ite_false]
  split_ifs
  exacts [z0, le_rfl]

/-- Releasing the marks one at a time costs a bounded factor each. -/
lemma Zs_marked_conn (hp : Prm w c) {s : Fin n → ℝ} (hs : IsMk w c I0 s) (hI : I0.card ≤ M)
    (hz : Small w c z M L) (hsep : Sep Es I0 L) (hs1 : ∀ x ∈ I0, s x ≠ 1)
    (hw : Wf U (E ∪ C)) {r : Fin n}
    (hc : Cnn U (E ∪ C) r) (hEs : E ∪ C ⊆ Es) (J : Finset (Fin n)) (hJ : J ⊆ I0 ∩ U) :
    min (1 - z) (1 / 2) ^ J.card * Zs w c (tJ z I0 s ∅) U E C ≤ Zs w c (tJ z I0 s J) U E C := by
  have z0 := hz.z0
  have z1 := hz.z1
  set κ := min (1 - z) (1 / 2) with hκ
  have κ0 : 0 ≤ κ := le_min (by linarith) (by norm_num)
  induction J using Finset.induction_on with
  | empty => simp
  | insert v J hvJ ih =>
    have hv := hJ (mem_insert_self _ _)
    rw [mem_inter] at hv
    obtain ⟨vI, vU⟩ := hv
    have hJ' : J ⊆ I0 ∩ U := (subset_insert _ _).trans hJ
    have ih' := ih hJ'
    have cnv : Cnn U (E ∪ C) v := ⟨vU, fun x hx => (hc.2 v vU).symm.trans (hc.2 x hx)⟩
    -- the multipliers with `v` unmarked and the other marks outside `J` pinned
    set s' : Fin n → ℝ := fun x => if x = v then 1 else if x ∈ I0 then (if x ∈ J then s x else 0)
      else 1 with hs'
    have mk : IsMk w c I0 s' := by
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have : x ≠ v := fun h => hx (h ▸ vI)
        simp [hs', this, hx]
      by_cases hxv : x = v
      · exact Or.inl (by simp [hs', hxv])
      by_cases hxJ : x ∈ J
      · have e : s' x = s x := by simp [hs', hxv, hx, hxJ]
        rw [e]; exact hs.2 x hx
      · exact Or.inr (Or.inl (by simp [hs', hxv, hx, hxJ]))
    have e1 : (fun x => z * s' x) = Function.update (tJ z I0 s J) v z := by
      funext x
      by_cases hxv : x = v
      · subst hxv
        simp [hs']
      rw [Function.update_of_ne hxv]
      simp only [hs', tJ, hxv, ite_false]
      split_ifs <;> ring
    have e0 : Function.update (tJ z I0 s J) v 0 = tJ z I0 s J := by
      refine Function.update_eq_self_iff.2 ?_
      simp [tJ, vI, hvJ]
    have eJ : tJ z I0 s (insert v J) = Function.update (tJ z I0 s J) v (z * s v) := by
      funext x
      by_cases hxv : x = v
      · subst hxv
        simp [tJ, vI]
      rw [Function.update_of_ne hxv]
      simp [tJ, hxv]
    have s'v : s' v = 1 := by simp [hs']
    obtain ⟨p, lo, hi⟩ := rho_marked hp mk hI hz hsep hw cnv hEs s'v vI
    rw [e1] at p lo hi
    rw [W0_update] at p lo hi
    set P := W0 w c (tJ z I0 s J) U E C v with hP
    set Q := W1 w c (Function.update (tJ z I0 s J) v 1) U E C v with hQ
    have eQ : W1 w c (Function.update (tJ z I0 s J) v z) U E C v = z * Q := W1_update z
    rw [eQ] at lo hi
    have zJ : Zs w c (tJ z I0 s J) U E C = P := by
      conv_lhs => rw [← e0]
      rw [Zs_update vU, mul_zero, zero_mul, add_zero]
    have zi : Zs w c (tJ z I0 s (insert v J)) U E C = P + c * s v * (z * Q) := by
      rw [eJ, Zs_update vU]; ring
    have d : -1 ≤ c * s v ∧ c * s v ≤ w := by
      have w0 := hp.w0
      obtain ⟨_, a2, a3, _⟩ := av_bounds (w := w) (c := c) hp
      obtain ⟨_, _, b3, b4⟩ := bv_bounds (w := w) (c := c) hp
      rcases hs.2 v vI with h | h | h | h <;> rw [h]
      · exact absurd h (hs1 v vI)
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨b3, by linarith⟩
      · exact ⟨a2, a3.le⟩
    have key : κ * P ≤ P + c * s v * (z * Q) := by
      have κ1 : κ ≤ 1 - z := min_le_left _ _
      have κ2 : κ ≤ 1 / 2 := min_le_right _ _
      have w0 := hp.w0
      set ρ := z * Q with hρ
      rcases le_or_gt 0 ρ with h | h
      · have h1 : -ρ ≤ c * s v * ρ := by
          have := mul_le_mul_of_nonneg_right d.1 h
          linarith
        have h2 := mul_le_mul_of_nonneg_right κ1 p.le
        linear_combination h1 + hi + h2
      · have h1 : w * ρ ≤ c * s v * ρ := mul_le_mul_of_nonpos_right d.2 h.le
        have h2 := mul_le_mul_of_nonneg_left lo w0.le
        have h3 := mul_le_mul_of_nonneg_right hz.half p.le
        have h4 := mul_le_mul_of_nonneg_right κ2 p.le
        linear_combination h1 + h2 + h3 + h4
    rw [card_insert_of_notMem hvJ, pow_succ, zi]
    rw [zJ] at ih'
    refine le_trans ?_ key
    rw [mul_comm (κ ^ J.card), mul_assoc]
    exact mul_le_mul_of_nonneg_left ih' κ0

/-- The same bound when every component carries a mark. -/
lemma Zs_marked (hp : Prm w c) {s : Fin n → ℝ} (hs : IsMk w c I0 s) (hI : I0.card ≤ M)
    (hz : Small w c z M L) (hsep : Sep Es I0 L) (hs1 : ∀ x ∈ I0, s x ≠ 1) : ∀ (U : Finset (Fin n))
    (E C : Finset (Sym2 (Fin n))), Wf U (E ∪ C) → E ∪ C ⊆ Es →
    (∀ x ∈ U, ∃ u ∈ U, (gr (E ∪ C)).Reachable x u ∧ u ∈ I0) →
    min (1 - z) (1 / 2) ^ (I0 ∩ U).card * Zs w c (tJ z I0 s ∅) U E C
      ≤ Zs w c (tJ z I0 s I0) U E C := by
  intro U
  induction U using Finset.strongInduction with
  | _ U ih =>
    intro E C hw hEs hm
    have z0 := hz.z0
    have z1 := hz.z1
    have κ0 : (0 : ℝ) ≤ min (1 - z) (1 / 2) := le_min (by linarith) (by norm_num)
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [Zs, Zg, comps]
    obtain ⟨u, hu, _, hui⟩ := hm x hx
    set R := comp (E ∪ C) u with hR
    have cl : Closed (E ∪ C) R := closed_comp _ _
    obtain ⟨w2, c2, uR⟩ := comp_state hw hu
    rw [← hR] at w2 c2 uR
    have w1 : Wf (U \ R) (inR E Rᶜ ∪ inR C Rᶜ) := by rw [← inR_union]; exact hw.inRc
    have sub1 : inR E Rᶜ ∪ inR C Rᶜ ⊆ Es := by
      rw [← inR_union]; exact (filter_subset _ _).trans hEs
    have sub2 : inR E R ∪ inR C R ⊆ Es := by
      rw [← inR_union]; exact (filter_subset _ _).trans hEs
    have lt : U \ R ⊂ U := (ssubset_iff_of_subset sdiff_subset).2
      ⟨u, hu, fun h => (Finset.mem_sdiff.1 h).2 (mem_inter.1 uR).2⟩
    have m1 : ∀ y ∈ U \ R, ∃ t ∈ U \ R, (gr (inR E Rᶜ ∪ inR C Rᶜ)).Reachable y t ∧ t ∈ I0 := by
      intro y hy
      obtain ⟨hyU, hyR⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨t, ht, hr, tI⟩ := hm y hyU
      have := reach_inR cl.compl (mem_compl.2 hyR) hr
      rw [inR_union] at this
      exact ⟨t, Finset.mem_sdiff.2 ⟨ht, mem_compl.1 this.1⟩, this.2, tI⟩
    have h1 := ih _ lt _ _ w1 sub1 m1
    have h2 := Zs_marked_conn hp hs hI hz hsep hs1 w2 c2 sub2 (I0 ∩ (U ∩ R)) (Subset.refl _)
    have eq : Zs w c (tJ z I0 s (I0 ∩ (U ∩ R))) (U ∩ R) (inR E R) (inR C R)
        = Zs w c (tJ z I0 s I0) (U ∩ R) (inR E R) (inR C R) := by
      refine Zs_congr w2 fun y hy => ?_
      simp [tJ, hy]
    rw [eq] at h2
    have pos : ∀ (V : Finset (Fin n)) (E' C' : Finset (Sym2 (Fin n))), Wf V (E' ∪ C') →
        (∀ y ∈ V, ∃ t ∈ V, (gr (E' ∪ C')).Reachable y t ∧ t ∈ I0) →
        0 < Zs w c (tJ z I0 s ∅) V E' C' := by
      intro V E' C' hV hmV
      have u01 : Unit01 (tJ z I0 s ∅) := by
        intro y
        unfold tJ
        simp only [notMem_empty, ite_false]
        split_ifs <;> constructor <;> linarith
      refine Zs_pos hp (gd_tJ z0.le z1 w c I0 s) u01 V E' C' hV fun y hy => ?_
      obtain ⟨t, ht, hr, tI⟩ := hmV y hy
      exact ⟨t, ht, hr, by simp [tJ, tI]⟩
    have m2 : ∀ y ∈ U ∩ R, ∃ t ∈ U ∩ R, (gr (inR E R ∪ inR C R)).Reachable y t ∧ t ∈ I0 :=
      fun y hy => ⟨u, uR, (c2.2 y hy).symm, hui⟩
    have p1 := pos _ _ _ w1 m1
    have p2 := pos _ _ _ w2 m2
    have cd : (I0 ∩ U).card = (I0 ∩ (U \ R)).card + (I0 ∩ (U ∩ R)).card := by
      rw [← card_union_of_disjoint, ← inter_union_distrib_left, sdiff_union_inter]
      exact Finset.disjoint_left.2 fun y a b =>
        (Finset.mem_sdiff.1 (mem_inter.1 a).2).2 (mem_inter.1 (mem_inter.1 b).2).2
    rw [Zs_split cl, Zs_split (U := U) cl, cd, pow_add, mul_mul_mul_comm]
    exact mul_le_mul h1 h2 (mul_nonneg (pow_nonneg κ0 _) p2.le)
      ((mul_nonneg (pow_nonneg κ0 _) p1.le).trans h1)

end RandomClusterRegular
