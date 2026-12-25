import Conjectures.RandomClusterRegular.SignedBase

/-!
# Sections 1 and 2 of `signed.md`: positivity, monotonicity and separated multipliers
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

variable {n : ℕ} {w c : ℝ} {U S : Finset (Fin n)} {E C D Es : Finset (Sym2 (Fin n))}
  {v : Fin n} {τ : Fin n → ℝ}

lemma con_union {S1 S2 : Finset (Fin n)} (h1 : Con D S1) (h2 : Con D S2) {a b : Fin n}
    (ha : a ∈ S1) (hb : b ∈ S2) (hab : a ≠ b) (he : s(a, b) ∈ D) : Con D (S1 ∪ S2) := by
  have m1 : ∀ x ∈ S1, ∀ y ∈ S1, (gr (inR D (S1 ∪ S2))).Reachable x y := fun x hx y hy =>
    reach_mono (fun f hf => mem_filter.2 ⟨(mem_filter.1 hf).1,
      (mem_filter.1 hf).2.trans subset_union_left⟩) (h1 x hx y hy)
  have m2 : ∀ x ∈ S2, ∀ y ∈ S2, (gr (inR D (S1 ∪ S2))).Reachable x y := fun x hx y hy =>
    reach_mono (fun f hf => mem_filter.2 ⟨(mem_filter.1 hf).1,
      (mem_filter.1 hf).2.trans subset_union_right⟩) (h2 x hx y hy)
  have adj : (gr (inR D (S1 ∪ S2))).Reachable a b := by
    refine Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 (mem_filter.2 ⟨he, ?_⟩), hab⟩)
    rw [Sym2.toFinset_mk_eq]
    exact insert_subset (mem_union_left _ ha) (singleton_subset_iff.2 (mem_union_right _ hb))
  have toa : ∀ x ∈ S1 ∪ S2, (gr (inR D (S1 ∪ S2))).Reachable x a := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact m1 x hx a ha
    · exact (m2 x hx b hb).trans adj.symm
  exact fun x hx y hy => (toa x hx).trans (toa y hy).symm

lemma th_union {S1 S2 : Finset (Fin n)} (h : Disjoint S1 S2) :
    th τ (S1 ∪ S2) = th τ S1 * th τ S2 := prod_union h

/-- The invariant behind sections 1 and 2: the rooted ratio lies between the negative and the
positive connected products. -/
lemma inv (hp : Prm w c) (τ : Fin n → ℝ) {z0 : ℝ} (z00 : 0 ≤ z0)
    (z01 : z0 < 1 ∨ 0 < 1 + w + c ∧ z0 ≤ 1)
    (H : ∀ S, Con Es S → S.Nonempty → th τ S ≤ z0) :
    ∀ (E : Finset (Sym2 (Fin n))) (U : Finset (Fin n)) (C : Finset (Sym2 (Fin n))) (v : Fin n),
      Wf U (E ∪ C) → Cnn U (E ∪ C) v → E ∪ C ⊆ Es → ∀ al be : ℝ, Bnd τ U E C v al be →
        0 < W0 w c τ U E C v ∧ -be * W0 w c τ U E C v ≤ W1 w c τ U E C v ∧
          W1 w c τ U E C v ≤ al * W0 w c τ U E C v := by
  have w0 := hp.w0
  have z1' : z0 ≤ 1 := by rcases z01 with h | h; exacts [h.le, h.2]
  have clo := hp.lo
  have chi := hp.hi
  intro E
  induction E using Finset.strongInduction with
  | _ E ih =>
    intro U C v hw hc hEs al be hB
    by_cases hbd : ∃ a b : Fin n, s(a, b) ∈ E ∧ a ∈ comp C v ∧ b ∉ comp C v
    swap
    · -- no free edge leaves the root cluster
      push Not at hbd
      have all : ∀ x ∈ U, x ∈ comp C v := by
        intro x hx
        have h := hc.2 x hx
        rw [reachable_iff_reflTransGen] at h
        rw [mem_comp]
        clear hx
        induction h with
        | refl => exact Reachable.refl _
        | @tail y z _ hadj ih' =>
          obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).1 hadj
          rcases mem_union.1 (mem_coe.1 hmem) with h | h
          · exact mem_comp.1 (hbd y z h (mem_comp.2 ih'))
          · exact ih'.trans (Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 h, hne⟩))
      have clus : comp C v = U :=
        Subset.antisymm (comp_sub ((hw.mono subset_union_right).closed) hc.1) all
      have cA : ∀ A ∈ E.powerset, comp (A ∪ C) v = U := by
        intro A hA
        have wA : Wf U (A ∪ C) :=
          hw.mono (union_subset_union (mem_powerset.1 hA) (Subset.refl _))
        refine Subset.antisymm (comp_sub wA.closed hc.1) fun x hx => ?_
        exact mem_comp.2 (reach_mono subset_union_right (mem_comp.1 (all x hx)))
      have er : ∀ A ∈ E.powerset,
          (comps (A ∪ C) U).erase (comp (A ∪ C) v) = ∅ := by
        intro A hA
        refine eq_empty_of_forall_notMem fun X hX => ?_
        obtain ⟨hne, hX⟩ := mem_erase.1 hX
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
        refine hne (comp_eq_iff.2 ?_)
        rw [← cA A hA, mem_comp] at hx
        exact hx.symm
      have pos : 0 < ∑ A ∈ E.powerset, w ^ A.card :=
        sum_pos (fun _ _ => pow_pos w0 _) ⟨∅, empty_mem_powerset _⟩
      have e0 : W0 w c τ U E C v = ∑ A ∈ E.powerset, w ^ A.card :=
        sum_congr rfl fun A hA => by rw [er A hA, prod_empty, mul_one]
      have e1 : W1 w c τ U E C v = th τ U * ∑ A ∈ E.powerset, w ^ A.card := by
        rw [mul_sum]
        exact sum_congr rfl fun A hA => by rw [er A hA, prod_empty, one_mul, cA A hA, mul_comm]
      have hU := hB.2.2 U (univ_mem_Cn hw hc)
      rw [e0, e1]
      exact ⟨pos, mul_le_mul_of_nonneg_right hU.1 pos.le, mul_le_mul_of_nonneg_right hU.2 pos.le⟩
    obtain ⟨a, b, he, ha, hb⟩ := hbd
    set E' := E.erase s(a, b) with hE'
    have hE'E : E' ⊂ E := erase_ssubset he
    have sub : E' ∪ C ⊆ E ∪ C := union_subset_union (erase_subset _ _) (Subset.refl _)
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have hva : (gr C).Reachable v a := mem_comp.1 ha
    have haU : a ∈ U := comp_sub ((hw.mono subset_union_right).closed) hc.1 ha
    have hbU : b ∈ U := (hw _ (mem_union_left _ he)).1
      (Sym2.mem_toFinset.2 (Sym2.mem_mk_right _ _))
    have ins : E' ∪ insert s(a, b) C = E ∪ C := by
      rw [union_insert, ← insert_union, insert_erase he]
    by_cases hr : (gr (E' ∪ C)).Reachable v b
    · -- deletion and contraction
      have c1 : Cnn U (E' ∪ C) v := by
        refine ⟨hc.1, fun x hx => ?_⟩
        have h := hc.2 x hx
        have e : E ∪ C = insert s(a, b) (E' ∪ C) := by rw [← insert_union, insert_erase he]
        rw [e] at h
        have va : (gr (E' ∪ C)).Reachable v a := reach_mono subset_union_right hva
        rcases reach_insert h with h | ⟨_, h | h⟩
        · exact h
        · exact va.trans h.symm
        · exact hr.trans h.symm
      have c2 : Cnn U (E' ∪ insert s(a, b) C) v := ins ▸ hc
      have b1 : Bnd τ U E' C v al be := ⟨hB.1, hB.2.1, fun S hS => by
        rw [mem_Cn] at hS
        exact hB.2.2 S (mem_Cn.2 ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.mono sub⟩)⟩
      have b2 : Bnd τ U E' (insert s(a, b) C) v al be := ⟨hB.1, hB.2.1, fun S hS => by
        rw [mem_Cn] at hS
        refine hB.2.2 S (mem_Cn.2 ⟨hS.1, hS.2.1, ?_, ins ▸ hS.2.2.2⟩)
        refine Subset.trans (fun x hx => ?_) hS.2.2.1
        exact mem_comp.2 (reach_mono (subset_insert _ _) (mem_comp.1 hx))⟩
      obtain ⟨p1, l1, u1⟩ := ih E' hE'E U C v (hw.mono sub) c1 (sub.trans hEs) al be b1
      obtain ⟨p2, l2, u2⟩ := ih E' hE'E U (insert s(a, b) C) v (ins ▸ hw) c2 (ins ▸ hEs) al be b2
      have s0 : W0 w c τ U E C v
          = W0 w c τ U E' C v + w * W0 w c τ U E' (insert s(a, b) C) v :=
        sum_dc he C w fun D => ∏ X ∈ (comps D U).erase (comp D v), phi c τ X
      have s1 : W1 w c τ U E C v
          = W1 w c τ U E' C v + w * W1 w c τ U E' (insert s(a, b) C) v :=
        sum_dc he C w fun D =>
          (∏ X ∈ (comps D U).erase (comp D v), phi c τ X) * th τ (comp D v)
      rw [s0, s1]
      refine ⟨add_pos p1 (mul_pos w0 p2), ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left l2 w0.le
        linear_combination l1 + this
      · have := mul_le_mul_of_nonneg_left u2 w0.le
        linear_combination u1 + this
    · -- a bridge
      set R := comp (E' ∪ C) b with hR
      have cl : Closed (E' ∪ C) R := closed_comp _ _
      have hbR : b ∈ R := self_mem_comp _ _
      have hvR : v ∉ R := fun h => hr (mem_comp.1 h).symm
      have haR : a ∉ R := fun h => hr
        ((reach_mono subset_union_right hva).trans (mem_comp.1 h).symm)
      obtain ⟨s0, s1⟩ := W_bridge (w := w) (c := c) (τ := τ) (U := U) he cl haR hbR hvR hbU hva
      set U1 := U \ R with hU1
      set U2 := U ∩ R with hU2
      set E1 := inR E' Rᶜ with hE1
      set C1 := inR C Rᶜ with hC1
      set E2 := inR E' R with hE2
      set C2 := inR C R with hC2
      have i1 : E1 ∪ C1 = inR (E' ∪ C) Rᶜ := (inR_union _ _ _).symm
      have i2 : E2 ∪ C2 = inR (E' ∪ C) R := (inR_union _ _ _).symm
      have w' : Wf U (E' ∪ C) := hw.mono sub
      have w1 : Wf U1 (E1 ∪ C1) := i1 ▸ w'.inRc
      have w2 : Wf U2 (E2 ∪ C2) := i2 ▸ w'.inR
      have RU : R ⊆ U := comp_sub w'.closed hbU
      have cn1 : Cnn U1 (E1 ∪ C1) v := by
        refine ⟨Finset.mem_sdiff.2 ⟨hc.1, hvR⟩, fun x hx => ?_⟩
        obtain ⟨hxU, hxR⟩ := Finset.mem_sdiff.1 hx
        have h := hc.2 x hxU
        have e : E ∪ C = insert s(a, b) (E' ∪ C) := by rw [← insert_union, insert_erase he]
        rw [e] at h
        have va : (gr (E' ∪ C)).Reachable v a := reach_mono subset_union_right hva
        have nb : ¬ (gr (E' ∪ C)).Reachable x b := fun h => hxR (mem_comp.2 h.symm)
        have h' : (gr (E' ∪ C)).Reachable v x := by
          rcases reach_insert h with h | ⟨_, h | h⟩
          · exact h
          · exact va.trans h.symm
          · exact absurd h nb
        rw [i1]
        exact (reach_inR cl.compl (mem_compl.2 hvR) h').2
      have cn2 : Cnn U2 (E2 ∪ C2) b := by
        refine ⟨mem_inter.2 ⟨hbU, hbR⟩, fun x hx => ?_⟩
        rw [i2]
        exact (reach_inR cl hbR (mem_comp.1 (mem_inter.1 hx).2)).2
      have clC : Closed C R := cl.mono subset_union_right
      have cv1 : comp C1 v = comp C v := (comp_inR clC.compl (mem_compl.2 hvR)).symm
      have s1sub : ∀ S ∈ Cn U1 E1 C1 v, S ∈ Cn U E C v := by
        intro S hS
        rw [mem_Cn] at hS
        refine mem_Cn.2 ⟨hS.1.trans sdiff_subset, hS.2.1, cv1 ▸ hS.2.2.1, hS.2.2.2.mono ?_⟩
        rw [i1]
        exact (filter_subset _ _).trans sub
      have ssub2 : E2 ∪ C2 ⊆ E ∪ C := i2 ▸ (filter_subset _ _).trans sub
      have union : ∀ S1 ∈ Cn U1 E1 C1 v, ∀ S2 ∈ Cn U2 E2 C2 b,
          S1 ∪ S2 ∈ Cn U E C v ∧ th τ (S1 ∪ S2) = th τ S1 * th τ S2 := by
        intro S1 h1 S2 h2
        have m1 := s1sub S1 h1
        rw [mem_Cn] at h1 h2 m1
        have d : Disjoint S1 S2 := Finset.disjoint_left.2 fun x x1 x2 =>
          (Finset.mem_sdiff.1 (h1.1 x1)).2 (mem_inter.1 (h2.1 x2)).2
        refine ⟨mem_Cn.2 ⟨union_subset m1.1 (h2.1.trans inter_subset_left),
          mem_union_left _ h1.2.1, m1.2.2.1.trans subset_union_left, ?_⟩, th_union d⟩
        refine con_union m1.2.2.2 (h2.2.2.2.mono ssub2) (m1.2.2.1 ha) h2.2.1 hab
          (mem_union_left _ he)
      have ne1 : (Cn U1 E1 C1 v).Nonempty := ⟨U1, univ_mem_Cn w1 cn1⟩
      have ne2 : (Cn U2 E2 C2 b).Nonempty := ⟨U2, univ_mem_Cn w2 cn2⟩
      -- the best bounds on the two sides
      set al1 := (Cn U1 E1 C1 v).sup' ne1 fun S => max (th τ S) 0 with hal1
      set be1 := (Cn U1 E1 C1 v).sup' ne1 fun S => max (-th τ S) 0 with hbe1
      set al2 := (Cn U2 E2 C2 b).sup' ne2 fun S => max (th τ S) 0 with hal2
      set be2 := (Cn U2 E2 C2 b).sup' ne2 fun S => max (-th τ S) 0 with hbe2
      have nn : ∀ (K : Finset (Finset (Fin n))) (hK : K.Nonempty) (f : Finset (Fin n) → ℝ),
          0 ≤ K.sup' hK (fun S => max (f S) 0) := fun K hK f => by
        obtain ⟨S, hS⟩ := hK
        exact (le_max_right (f S) 0).trans (le_sup' (fun S => max (f S) 0) hS)
      have B1 : Bnd τ U1 E1 C1 v al1 be1 := by
        refine ⟨nn _ _ _, nn _ _ _, fun S hS => ?_⟩
        have h1 : max (th τ S) 0 ≤ al1 := le_sup' (fun S => max (th τ S) 0) hS
        have h2 : max (-th τ S) 0 ≤ be1 := le_sup' (fun S => max (-th τ S) 0) hS
        exact ⟨by linarith [le_max_left (-th τ S) 0], (le_max_left _ _).trans h1⟩
      have B2 : Bnd τ U2 E2 C2 b al2 be2 := by
        refine ⟨nn _ _ _, nn _ _ _, fun S hS => ?_⟩
        have h1 : max (th τ S) 0 ≤ al2 := le_sup' (fun S => max (th τ S) 0) hS
        have h2 : max (-th τ S) 0 ≤ be2 := le_sup' (fun S => max (-th τ S) 0) hS
        exact ⟨by linarith [le_max_left (-th τ S) 0], (le_max_left _ _).trans h1⟩
      have e1 : E1 ⊂ E := lt_of_le_of_lt (filter_subset _ _) hE'E
      have e2 : E2 ⊂ E := lt_of_le_of_lt (filter_subset _ _) hE'E
      obtain ⟨p1, l1, u1⟩ := ih E1 e1 U1 C1 v w1 cn1
        (i1 ▸ (filter_subset _ _).trans (sub.trans hEs)) al1 be1 B1
      obtain ⟨p2, l2, u2⟩ := ih E2 e2 U2 C2 b w2 cn2 (ssub2.trans hEs) al2 be2 B2
      -- comparison with the bounds of the whole state
      obtain ⟨T1, hT1, q1⟩ := exists_mem_eq_sup' ne1 fun S => max (th τ S) 0
      obtain ⟨T1', hT1', q1'⟩ := exists_mem_eq_sup' ne1 fun S => max (-th τ S) 0
      obtain ⟨T2', hT2', q2'⟩ := exists_mem_eq_sup' ne2 fun S => max (-th τ S) 0
      have a1le : al1 ≤ al := by
        rw [hal1, q1]
        exact max_le (hB.2.2 T1 (s1sub _ hT1)).2 hB.1
      have b1le : be1 ≤ be := by
        rw [hbe1, q1']
        refine max_le ?_ hB.2.1
        linarith [(hB.2.2 T1' (s1sub _ hT1')).1]
      have bbal : be1 * be2 ≤ al := by
        rw [hbe1, hbe2, q1', q2']
        rcases le_total (-th τ T1') 0 with h | h
        · rw [max_eq_right h, zero_mul]; exact hB.1
        rcases le_total (-th τ T2') 0 with h' | h'
        · rw [max_eq_right h', mul_zero]; exact hB.1
        rw [max_eq_left h, max_eq_left h', neg_mul_neg, ← (union _ hT1' _ hT2').2]
        exact (hB.2.2 _ (union _ hT1' _ hT2').1).2
      have abbe : al1 * be2 ≤ be := by
        rw [hal1, hbe2, q1, q2']
        rcases le_total (th τ T1) 0 with h | h
        · rw [max_eq_right h, zero_mul]; exact hB.2.1
        rcases le_total (-th τ T2') 0 with h' | h'
        · rw [max_eq_right h', mul_zero]; exact hB.2.1
        rw [max_eq_left h, max_eq_left h', mul_neg, ← (union _ hT1 _ hT2').2]
        linarith [(hB.2.2 _ (union _ hT1 _ hT2').1).1]
      have al2z : al2 ≤ z0 := by
        refine sup'_le _ _ fun S hS => max_le ?_ z00
        rw [mem_Cn] at hS
        exact H S (hS.2.2.2.mono (ssub2.trans hEs)) ⟨b, hS.2.1⟩
      have be20 : 0 ≤ be2 := B2.2.1
      have be10 : 0 ≤ be1 := B1.2.1
      have al10 : 0 ≤ al1 := B1.1
      set P1 := W0 w c τ U1 E1 C1 v with hP1
      set P2 := W0 w c τ U2 E2 C2 b with hP2
      set Q1 := W1 w c τ U1 E1 C1 v with hQ1
      set Q2 := W1 w c τ U2 E2 C2 b with hQ2
      set r1 := Q1 / P1 with hr1
      set r2 := Q2 / P2 with hr2
      have q1e : Q1 = r1 * P1 := (div_mul_cancel₀ _ p1.ne').symm
      have q2e : Q2 = r2 * P2 := (div_mul_cancel₀ _ p2.ne').symm
      have r1lo : -be1 ≤ r1 := (le_div_iff₀ p1).2 l1
      have r1hi : r1 ≤ al1 := (div_le_iff₀ p1).2 u1
      have r2lo : -be2 ≤ r2 := (le_div_iff₀ p2).2 l2
      have r2hi : r2 ≤ z0 := ((div_le_iff₀ p2).2 u2).trans al2z
      have r21 : r2 ≤ 1 := r2hi.trans z1'
      set A := 1 + w + c * r2 with hA
      set B := 1 + (w + c) * r2 with hBd
      have A0 : 0 < A := by
        rw [hA]
        rcases z01 with h | h
        · have : c * 1 < c * r2 := mul_lt_mul_of_neg_left (r2hi.trans_lt h) (by linarith)
          linarith
        · have : c * 1 ≤ c * r2 := mul_le_mul_of_nonpos_left r21 (by linarith)
          linarith [h.1]
      have BA : B ≤ A := by
        rw [hA, hBd]
        linear_combination mul_le_mul_of_nonneg_left r21 w0.le
      have f0 : (1 + w) * P2 + c * Q2 = P2 * A := by rw [q2e, hA]; ring
      have f1 : P2 + (w + c) * Q2 = P2 * B := by rw [q2e, hBd]; ring
      have main : -be * A ≤ r1 * B ∧ r1 * B ≤ al * A := by
        rcases le_or_gt 0 B with h | h
        · constructor
          · have h1 := mul_le_mul_of_nonneg_right r1lo h
            have h2 := mul_le_mul_of_nonneg_left BA be10
            have h3 := mul_le_mul_of_nonneg_right b1le A0.le
            linear_combination h1 + h2 + h3
          · exact (mul_le_mul_of_nonneg_right r1hi h).trans
              ((mul_le_mul_of_nonneg_left BA al10).trans (mul_le_mul_of_nonneg_right a1le A0.le))
        · have r20 : r2 < 0 := by
            by_contra h'
            push Not at h'
            have h1 : (-1) * r2 ≤ (w + c) * r2 := mul_le_mul_of_nonneg_right (by linarith) h'
            rw [hBd] at h
            linarith
          have Bge : r2 * A ≤ B := by
            have e : B - r2 * A = (1 - r2) * (1 + c * r2) := by rw [hA, hBd]; ring
            have : 0 ≤ (1 - r2) * (1 + c * r2) :=
              mul_nonneg (by linarith)
                (by have := mul_nonneg_of_nonpos_of_nonpos (show c ≤ 0 by linarith) r20.le; linarith)
            linarith
          have mB : -B ≤ be2 * A := by
            have := mul_le_mul_of_nonneg_right r2lo A0.le
            linarith
          constructor
          · have h1 : r1 * B ≥ al1 * B := mul_le_mul_of_nonpos_right r1hi h.le
            have h2 := mul_le_mul_of_nonneg_left mB al10
            have h3 := mul_le_mul_of_nonneg_right abbe A0.le
            linear_combination h1 + h2 + h3
          · have h1 : r1 * B ≤ (-be1) * B := mul_le_mul_of_nonpos_right r1lo h.le
            have h2 := mul_le_mul_of_nonneg_left mB be10
            have h3 := mul_le_mul_of_nonneg_right bbal A0.le
            linear_combination h1 + h2 + h3
      rw [s0, s1, f0, f1, q1e]
      have P0 : 0 < P1 * P2 := mul_pos p1 p2
      refine ⟨by rw [← mul_assoc]; exact mul_pos P0 A0, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left main.1 P0.le
        linear_combination this
      · have := mul_le_mul_of_nonneg_left main.2 P0.le
        linear_combination this

/-! ## Multipliers in `[0, 1]` -/

def Unit01 (τ : Fin n → ℝ) : Prop := ∀ x, 0 ≤ τ x ∧ τ x ≤ 1

lemma th_nonneg (h : Unit01 τ) (S : Finset (Fin n)) : 0 ≤ th τ S :=
  prod_nonneg fun x _ => (h x).1

lemma th_anti (h : Unit01 τ) {S T : Finset (Fin n)} (hST : S ⊆ T) : th τ T ≤ th τ S := by
  unfold th
  rw [← prod_sdiff hST]
  exact mul_le_of_le_one_left (th_nonneg h S) (prod_le_one₀ (fun x _ => (h x).1) fun x _ => (h x).2)

lemma th_le_one (h : Unit01 τ) (S : Finset (Fin n)) : th τ S ≤ 1 :=
  prod_le_one₀ (fun x _ => (h x).1) fun x _ => (h x).2

/-- Either `c > -1 - w` or the multipliers stay away from `1`. -/
def Gd (w c : ℝ) (τ : Fin n → ℝ) : Prop := 0 < 1 + w + c ∨ ∃ z0 < 1, ∀ x, τ x ≤ z0

lemma Gd.mono {τ' : Fin n → ℝ} (h : Gd w c τ) (le : ∀ x, τ' x ≤ τ x) : Gd w c τ' := by
  rcases h with h | ⟨z0, z1, h⟩
  exacts [Or.inl h, Or.inr ⟨z0, z1, fun x => (le x).trans (h x)⟩]

lemma inv01 (hp : Prm w c) (hb : Gd w c τ) (h : Unit01 τ) (hw : Wf U (E ∪ C)) (hc : Cnn U (E ∪ C) v) :
    0 < W0 w c τ U E C v ∧ 0 ≤ W1 w c τ U E C v ∧
      W1 w c τ U E C v ≤ th τ (comp C v) * W0 w c τ U E C v := by
  have B : Bnd τ U E C v (th τ (comp C v)) 0 := by
    refine ⟨th_nonneg h _, le_rfl, fun S hS => ?_⟩
    rw [mem_Cn] at hS
    rw [neg_zero]
    exact ⟨th_nonneg h _, th_anti h hS.2.2.1⟩
  obtain ⟨z0, z00, z01, zt⟩ : ∃ z0 : ℝ, 0 ≤ z0 ∧ (z0 < 1 ∨ 0 < 1 + w + c ∧ z0 ≤ 1) ∧
      ∀ S : Finset (Fin n), S.Nonempty → th τ S ≤ z0 := by
    rcases hb with lo | ⟨z0, z1, le⟩
    · exact ⟨1, zero_le_one, Or.inr ⟨lo, le_rfl⟩, fun S _ => th_le_one h S⟩
    refine ⟨max z0 0, le_max_right _ _, Or.inl (max_lt z1 zero_lt_one), fun S ⟨x, hx⟩ => ?_⟩
    refine le_trans ?_ ((le x).trans (le_max_left _ _))
    exact (th_anti h (singleton_subset_iff.2 hx)).trans_eq (prod_singleton _ _)
  obtain ⟨a, b, d⟩ := inv hp τ z00 z01 (Es := E ∪ C) (fun S _ ne => zt S ne)
    E U C v hw hc (Subset.refl _) _ _ B
  rw [neg_zero, zero_mul] at b
  exact ⟨a, b, d⟩

/-! ## Dependence on one multiplier -/

lemma th_update_of_notMem {X : Finset (Fin n)} (h : v ∉ X) (t : ℝ) :
    th (Function.update τ v t) X = th τ X :=
  prod_congr rfl fun x hx => Function.update_of_ne (fun c : x = v => h (c ▸ hx)) _ _

lemma th_update_of_mem {X : Finset (Fin n)} (h : v ∈ X) (t : ℝ) :
    th (Function.update τ v t) X = t * th (Function.update τ v 1) X := by
  unfold th
  rw [prod_update_of_mem h, prod_update_of_mem h, one_mul]

lemma notMem_of_erase {U : Finset (Fin n)} {D : Finset (Sym2 (Fin n))} {X : Finset (Fin n)}
    (hX : X ∈ (comps D U).erase (comp D v)) : v ∉ X := by
  obtain ⟨hne, hX⟩ := mem_erase.1 hX
  exact fun h => hne (comp_of_mem_comps hX h)

lemma W0_update (t : ℝ) : W0 w c (Function.update τ v t) U E C v = W0 w c τ U E C v :=
  sum_congr rfl fun A _ => congrArg _ (prod_congr rfl fun X hX => by
    rw [phi, phi, th_update_of_notMem (notMem_of_erase hX)])

lemma W1_update (t : ℝ) :
    W1 w c (Function.update τ v t) U E C v = t * W1 w c (Function.update τ v 1) U E C v := by
  unfold W1
  rw [mul_sum]
  refine sum_congr rfl fun A _ => ?_
  have h : ∀ s : ℝ, ∏ X ∈ (comps (A ∪ C) U).erase (comp (A ∪ C) v),
      phi c (Function.update τ v s) X
        = ∏ X ∈ (comps (A ∪ C) U).erase (comp (A ∪ C) v), phi c τ X := fun s =>
    prod_congr rfl fun X hX => by rw [phi, phi, th_update_of_notMem (notMem_of_erase hX)]
  rw [h, h, th_update_of_mem (self_mem_comp _ _)]
  ring

lemma Zs_update (hv : v ∈ U) (t : ℝ) :
    Zs w c (Function.update τ v t) U E C
      = W0 w c τ U E C v + c * t * W1 w c (Function.update τ v 1) U E C v := by
  rw [Zs_eq_W hv, W0_update, W1_update]
  ring

lemma Zs_affine (hv : v ∈ U) (t : ℝ) :
    Zs w c (Function.update τ v t) U E C
      = (1 - t) * Zs w c (Function.update τ v 0) U E C
        + t * Zs w c (Function.update τ v 1) U E C := by
  rw [Zs_update hv, Zs_update hv, Zs_update hv]
  ring

lemma Zs_congr {τ' : Fin n → ℝ} (hw : Wf U (E ∪ C)) (h : ∀ x ∈ U, τ x = τ' x) :
    Zs w c τ U E C = Zs w c τ' U E C := by
  refine sum_congr rfl fun A hA => congrArg _ (prod_congr rfl fun X hX => ?_)
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
  have wA : Wf U (A ∪ C) := hw.mono (union_subset_union (mem_powerset.1 hA) (Subset.refl _))
  rw [phi, phi, th, th, prod_congr rfl fun y hy => h y (comp_sub wA.closed hx hy)]

lemma Zs_split {R : Finset (Fin n)} (h : Closed (E ∪ C) R) (τ : Fin n → ℝ) :
    Zs w c τ U E C
      = Zs w c τ (U \ R) (inR E Rᶜ) (inR C Rᶜ) * Zs w c τ (U ∩ R) (inR E R) (inR C R) :=
  Zg_split h

/-- A vertex together with its component, as a connected state. -/
lemma comp_state (hw : Wf U (E ∪ C)) {x : Fin n} (hx : x ∈ U) :
    let R := comp (E ∪ C) x
    Wf (U ∩ R) (inR E R ∪ inR C R) ∧ Cnn (U ∩ R) (inR E R ∪ inR C R) x ∧ x ∈ U ∩ R := by
  intro R
  have cl : Closed (E ∪ C) R := closed_comp _ _
  have xR : x ∈ U ∩ R := mem_inter.2 ⟨hx, self_mem_comp _ _⟩
  rw [← inR_union]
  refine ⟨hw.inR, ⟨xR, fun y hy => ?_⟩, xR⟩
  exact (reach_inR cl (self_mem_comp _ _) (mem_comp.1 (mem_inter.1 hy).2)).2

lemma Zs_empty : 0 < ∑ A ∈ E.powerset, w ^ A.card * (1 : ℝ) → 0 < Zs w c τ ∅ E C := by
  intro h
  simpa [Zs, Zg, comps] using h

/-- Positivity when every component has a pinned vertex. -/
lemma Zs_pos (hp : Prm w c) (hb : Gd w c τ) (h01 : Unit01 τ) : ∀ (U : Finset (Fin n))
    (E C : Finset (Sym2 (Fin n))), Wf U (E ∪ C) →
    (∀ x ∈ U, ∃ u ∈ U, (gr (E ∪ C)).Reachable x u ∧ τ u = 0) → 0 < Zs w c τ U E C := by
  intro U
  induction U using Finset.strongInduction with
  | _ U ih =>
    intro E C hw hpin
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · refine Zs_empty ?_
      exact sum_pos (fun _ _ => by rw [mul_one]; exact pow_pos hp.w0 _)
        ⟨∅, empty_mem_powerset _⟩
    obtain ⟨u, hu, _, hu0⟩ := hpin x hx
    set R := comp (E ∪ C) u with hR
    have cl : Closed (E ∪ C) R := closed_comp _ _
    obtain ⟨w2, c2, uR⟩ := comp_state hw hu
    rw [← hR] at w2 c2 uR
    rw [Zs_split cl]
    refine mul_pos (ih _ ?_ _ _ ?_ fun y hy => ?_) ?_
    · exact (ssubset_iff_of_subset sdiff_subset).2
        ⟨u, hu, fun h => (Finset.mem_sdiff.1 h).2 (mem_inter.1 uR).2⟩
    · rw [← inR_union]; exact hw.inRc
    · obtain ⟨hyU, hyR⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨t, ht, hr, t0⟩ := hpin y hyU
      have := reach_inR cl.compl (mem_compl.2 hyR) hr
      rw [inR_union] at this
      exact ⟨t, Finset.mem_sdiff.2 ⟨ht, mem_compl.1 this.1⟩, this.2, t0⟩
    · rw [Zs_eq_W uR]
      have z : W1 w c τ (U ∩ R) (inR E R) (inR C R) u = 0 := by
        refine sum_eq_zero fun A _ => ?_
        have : th τ (comp (A ∪ inR C R) u) = 0 := prod_eq_zero (self_mem_comp _ _) hu0
        rw [this, mul_zero, mul_zero]
      rw [z, mul_zero, add_zero]
      exact (inv01 hp hb h01 w2 c2).1

lemma unit_update (h : Unit01 τ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Unit01 (Function.update τ v t) := by
  intro x
  rw [Function.update_apply]
  split
  exacts [⟨t0, t1⟩, h x]

/-- Lowering one multiplier does not decrease the sum. -/
lemma Zs_le_update (hp : Prm w c) (hb : Gd w c τ) (h01 : Unit01 τ) (hw : Wf U (E ∪ C)) {t : ℝ} (_t0 : 0 ≤ t)
    (ht : t ≤ τ v)
    (hpin : v ∈ U → ∀ x ∈ U, ¬ (gr (E ∪ C)).Reachable x v →
      ∃ u ∈ U, (gr (E ∪ C)).Reachable x u ∧ τ u = 0) :
    Zs w c τ U E C ≤ Zs w c (Function.update τ v t) U E C := by
  by_cases hv : v ∈ U
  swap
  · refine (Zs_congr hw fun x hx => ?_).le
    rw [Function.update_of_ne fun c : x = v => hv (c ▸ hx)]
  have key : Zs w c (Function.update τ v 1) U E C ≤ Zs w c (Function.update τ v 0) U E C := by
    set R := comp (E ∪ C) v with hR
    have cl : Closed (E ∪ C) R := closed_comp _ _
    obtain ⟨w2, c2, vR⟩ := comp_state hw hv
    rw [← hR] at w2 c2 vR
    have rest : ∀ s : ℝ, Zs w c (Function.update τ v s) (U \ R) (inR E Rᶜ) (inR C Rᶜ)
        = Zs w c τ (U \ R) (inR E Rᶜ) (inR C Rᶜ) := by
      intro s
      refine Zs_congr (by rw [← inR_union]; exact hw.inRc) fun x hx => ?_
      exact Function.update_of_ne
        (fun c : x = v => (Finset.mem_sdiff.1 hx).2 (c ▸ (mem_inter.1 vR).2)) _ _
    rw [Zs_split cl, Zs_split (U := U) cl, rest, rest]
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · obtain ⟨s, s0, s1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ Gd w c (Function.update τ v s) := by
        rcases hb with lo | ⟨z0, z1, le⟩
        · exact ⟨1, one_pos, le_rfl, Or.inl lo⟩
        have m1 : max z0 (1 / 2) < 1 := max_lt z1 (by norm_num)
        refine ⟨max z0 (1 / 2), lt_max_of_lt_right (by norm_num), m1.le, Or.inr ⟨_, m1, fun x => ?_⟩⟩
        rw [Function.update_apply]
        split
        exacts [le_rfl, (le x).trans (le_max_left _ _)]
      have u := unit_update (v := v) h01 s0.le s1
      have W1nn := (inv01 hp hs u w2 c2).2.1
      have drop : Zs w c (Function.update τ v s) (U ∩ R) (inR E R) (inR C R)
          ≤ Zs w c (Function.update τ v 0) (U ∩ R) (inR E R) (inR C R) := by
        have e0 : Zs w c (Function.update τ v 0) (U ∩ R) (inR E R) (inR C R)
            = W0 w c (Function.update τ v s) (U ∩ R) (inR E R) (inR C R) v := by
          rw [show Function.update τ v 0 = Function.update (Function.update τ v s) v 0 by
            rw [Function.update_idem], Zs_update vR, mul_zero, zero_mul, add_zero]
        rw [e0, Zs_eq_W vR]
        have := mul_nonpos_of_nonpos_of_nonneg (show c ≤ 0 by linarith [hp.hi]) W1nn
        linarith
      rw [Zs_affine vR s] at drop
      refine le_of_mul_le_mul_left ?_ s0
      linear_combination drop
    · refine (Zs_pos hp hb h01 _ _ _ (by rw [← inR_union]; exact hw.inRc) fun x hx => ?_).le
      obtain ⟨hxU, hxR⟩ := Finset.mem_sdiff.1 hx
      obtain ⟨u, hu, hr, u0⟩ := hpin hv x hxU fun h => hxR (mem_comp.2 h.symm)
      have := reach_inR cl.compl (mem_compl.2 hxR) hr
      rw [inR_union] at this
      exact ⟨u, Finset.mem_sdiff.2 ⟨hu, mem_compl.1 this.1⟩, this.2, u0⟩
  have e : τ = Function.update τ v (τ v) := (Function.update_eq_self _ _).symm
  conv_lhs => rw [e]
  rw [Zs_affine hv (τ v), Zs_affine hv t]
  have := mul_le_mul_of_nonneg_left key (sub_nonneg.2 ht)
  linear_combination this

/-- The sum is antitone in the multipliers, on states whose components are pinned or which are
connected. -/
lemma Zs_anti (hp : Prm w c) {τ' : Fin n → ℝ} (hb : Gd w c τ) (h01 : Unit01 τ) (h01' : Unit01 τ')
    (hw : Wf U (E ∪ C)) (hle : ∀ x, τ' x ≤ τ x)
    (hpin : (∃ r, Cnn U (E ∪ C) r) ∨
      ∀ x ∈ U, ∃ u ∈ U, (gr (E ∪ C)).Reachable x u ∧ τ u = 0) :
    Zs w c τ U E C ≤ Zs w c τ' U E C := by
  have key : ∀ T : Finset (Fin n), ∀ σ : Fin n → ℝ, Unit01 σ → (∀ x, τ' x ≤ σ x) →
      (∀ x, σ x ≤ τ x) → (∀ x ∉ T, σ x = τ' x) → Zs w c σ U E C ≤ Zs w c τ' U E C := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro σ _ _ _ h
      exact (Zs_congr hw fun x _ => h x (notMem_empty x)).le
    | insert v T _ ih =>
      intro σ s01 lo hi h
      refine (Zs_le_update hp (hb.mono hi) s01 hw (h01' v).1 (lo v) fun hvU x hx hr => ?_).trans
        (ih _ (unit_update s01 (h01' v).1 (h01' v).2) (fun x => ?_) (fun x => ?_) fun x hx => ?_)
      · rcases hpin with ⟨r, hc⟩ | hpin
        · exact absurd ((hc.2 x hx).symm.trans (hc.2 v hvU)) hr
        · obtain ⟨u, hu, hr', u0⟩ := hpin x hx
          exact ⟨u, hu, hr', le_antisymm ((hi u).trans u0.le) (s01 u).1⟩
      · rw [Function.update_apply]
        split
        · next e => rw [e]
        · exact lo x
      · rw [Function.update_apply]
        split
        · next e => rw [e]; exact (lo v).trans (hi v)
        · exact hi x
      · rw [Function.update_apply]
        split
        · next e => rw [e]
        · next e => exact h x (by rw [mem_insert, not_or]; exact ⟨e, hx⟩)
  exact key univ τ h01 hle (fun _ => le_rfl) fun x hx => absurd (mem_univ x) hx

end RandomClusterRegular
