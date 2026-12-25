import Conjectures.SylverCoinage16.Fixed

/-!
# Multiples of fixed residues, and the fixed residue `g/2`
-/

namespace SylverCoinage16

open Filter Finset

variable {S : AddSubmonoid ℕ} {P : Pairing S}

/-- Moving an eventual statement along a multiple. -/
theorem eventually_mul {p : ℕ → Prop} (k : ℕ) (hk : 0 < k) (h : ∀ᶠ x : ℕ in atTop, p x) :
    ∀ᶠ x : ℕ in atTop, p (k * x) :=
  (tendsto_atTop_mono (fun x => Nat.le_mul_of_pos_left x hk) tendsto_id).eventually h

/-- There are arbitrarily large starts on every nonzero fixed residue. -/
theorem exists_start (hS : ∃ s ∈ S, 0 < s) (T : Tau P) (r : ZMod (gg S)) (hr : r ≠ 0)
    (hfix : T.τ r = r) (X : ℕ) :
    ∃ x : ℕ, X ≤ x ∧ (x : ZMod (gg S)) = r ∧ x < P.π x := by
  have := neZero_mm hS
  obtain ⟨A, hAsub, hcard, ev⟩ := half P hS T r hr hfix
  have hpos : 0 < (lifts hS r).card := by
    have h := card_lifts hS r
    have := (mm_spec hS).2
    rcases Nat.eq_zero_or_pos (lifts hS r).card with h0 | h0
    · rw [h0, mul_zero] at h; omega
    · exact h0
  obtain ⟨i, hi⟩ : A.Nonempty := card_pos.1 (by omega)
  have hir := (mem_lifts hS).1 (hAsub hi)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 ev
  set k := max X Y
  have hx := le_prog hS i.val k
  have hcl := class_of hS i k
  have hxr : ((i.val + k * mm S : ℕ) : ZMod (gg S)) = r := by
    rw [← φ_natCast hS, hcl, hir]
  refine ⟨i.val + k * mm S, by omega, hxr, ?_⟩
  exact (hY _ (by omega) hxr).2 (by rw [hcl]; exact hi)

/-- The multiples `k r` below the order of a fixed residue `r` are fixed, and `k x` is a start
whenever `x` is a large start of residue `r`. -/
theorem multiples (hS : ∃ s ∈ S, 0 < s) (T : Tau P) (r : ZMod (gg S)) (hr : r ≠ 0)
    (hfix : T.τ r = r) : ∀ k, 0 < k → k < addOrderOf r →
      T.τ (k • r) = k • r ∧
        ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = r → x < P.π x → k * x < P.π (k * x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk0 hk
    obtain ⟨B, hB⟩ := bounded P hS
    have hkr : k • r ≠ 0 := by
      intro c
      have := Nat.le_of_dvd hk0 (addOrderOf_dvd_of_nsmul_eq_zero c)
      omega
    obtain ⟨Z, hZ⟩ := eventually_atTop.1 T.ev
    have key : ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = r → x < P.π x →
        T.τ (k • r) = k • r ∧ k * x < P.π (k * x) := by
      filter_upwards [eventually_ge_atTop (Z + 2 * B + mm S + 1 + k * B), large_dom P, T.ev,
        eventually_mul k hk0 (large_dom P), eventually_mul k hk0 T.ev] with x hx h1 h2 h3 h4 hxr hst
      have hx0 : (x : ZMod (gg S)) ≠ 0 := by rw [hxr]; exact hr
      have hkx : ((k * x : ℕ) : ZMod (gg S)) = k • r := by
        rw [Nat.cast_mul, hxr, nsmul_eq_mul]
      have hkx0 : ((k * x : ℕ) : ZMod (gg S)) ≠ 0 := by rw [hkx]; exact hkr
      have hDx := h1 hx0
      have hDk := h3 hkx0
      set y := P.π x with hy
      have hyB : y ≤ x + B := hB x hDx
      have hyr : (y : ZMod (gg S)) = r := by rw [h2 hx0, hxr, hfix]
      have hkxM : k * x ∈ adj (adj S x) y := by
        refine mem_adj_of_mem (mem_adj.2 ⟨0, S.zero_mem, k, by simp⟩)
      set u := P.π (k * x) with hu
      have huM : u ∈ adj (adj S x) y := P.whole x (k * x) hDx hDk hkxM
      have huB : u ≤ k * x + B := hB _ hDk
      have hxkx : x ≤ k * x := Nat.le_mul_of_pos_left x hk0
      have hkxu : k * x ≤ u + B := by
        have := hB _ (P.dom _ hDk)
        rwa [← hu, P.invol _ hDk] at this
      have hDu : P.Dom u := P.dom _ hDk
      obtain ⟨s, hs, i, j, hij⟩ := mem_adj2.1 huM
      have hn : i + j ≤ k := by
        by_contra c
        have e1 : (k + 1) * x ≤ (i + j) * x := Nat.mul_le_mul_right x (by omega)
        have e2 : j * x ≤ j * y := Nat.mul_le_mul_left j (by omega)
        have e3 : (k + 1) * x = k * x + x := by ring
        have e4 : (i + j) * x = i * x + j * x := by ring
        omega
      have hun : (u : ZMod (gg S)) = (i + j) • r := by
        rw [hij]
        push_cast
        rw [cast_of_mem hs, hxr, hyr, nsmul_eq_mul]
        push_cast; ring
      have hnk : i + j = k := by
        by_contra c
        have hlt : i + j < k := by omega
        rcases Nat.eq_zero_or_pos (i + j) with h0 | h0
        · have hi : i = 0 := by omega
          have hj : j = 0 := by omega
          subst hi hj
          exact P.notMem u hDu (by rw [hij]; simpa using hs)
        have hfix' := (ih (i + j) hlt h0 (by omega)).1
        have hu0 : (u : ZMod (gg S)) ≠ 0 := by
          rw [hun]
          intro c'
          have := Nat.le_of_dvd h0 (addOrderOf_dvd_of_nsmul_eq_zero c')
          omega
        have hπu : k • r = (i + j) • r := by
          have h := hZ u (by omega) hu0
          rw [hu, P.invol _ hDk, hkx, ← hu, hun, hfix'] at h
          exact h
        have : (k - (i + j)) • r = 0 := by
          have e : k • r = (k - (i + j)) • r + (i + j) • r := by
            rw [← add_nsmul]; congr 1; omega
          rw [hπu] at e
          exact right_eq_add.1 e
        have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero this)
        omega
      rw [hnk] at hun
      refine ⟨?_, ?_⟩
      · have := h4 hkx0
        rw [hun, hkx] at this
        exact this.symm
      · have e1 : (i + j) * x = k * x := by rw [hnk]
        have e2 : j * x ≤ j * y := Nat.mul_le_mul_left j (by omega)
        have e4 : (i + j) * x = i * x + j * x := by ring
        have hle : k * x ≤ u := by omega
        have hne : u ≠ k * x := by
          intro e
          exact P.indep _ hDk (by rw [← hu, e]; exact self_mem_adj S _)
        omega
    obtain ⟨Y, hY⟩ := eventually_atTop.1 key
    obtain ⟨x, hx, hxr, hst⟩ := exists_start hS T r hr hfix Y
    exact ⟨(hY x hx hxr hst).1, key.mono fun x h hxr hst => (h hxr hst).2⟩

/-- A fixed-point-free involution forces even cardinality. -/
theorem even_card_of_involution {α : Type*} (F : Finset α) (f : α → α)
    (hm : ∀ a ∈ F, f a ∈ F) (hne : ∀ a ∈ F, f a ≠ a) (hinv : ∀ a ∈ F, f (f a) = a) :
    Even F.card := by
  have h : ∑ _a ∈ F, (1 : ZMod 2) = 0 :=
    sum_involution (fun a _ => f a) (fun _ _ => by decide) (fun a ha _ => hne a ha)
      hm hinv
  rw [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h
  exact even_iff_two_dvd.2 h

/-- With even gcd the residue `g/2` is fixed. -/
theorem half_fixed (hS : ∃ s ∈ S, 0 < s) (T : Tau P) (hg : Even (gg S)) :
    ((gg S / 2 : ℕ) : ZMod (gg S)) ≠ 0 ∧
      T.τ ((gg S / 2 : ℕ) : ZMod (gg S)) = ((gg S / 2 : ℕ) : ZMod (gg S)) := by
  classical
  have := neZero_gg hS
  have hg0 := gg_pos hS
  obtain ⟨q, hq⟩ := hg
  have hq2 : gg S / 2 = q := by omega
  set t : ZMod (gg S) := ((gg S / 2 : ℕ) : ZMod (gg S)) with ht
  have htval : t.val = q := by
    rw [ht, ZMod.val_natCast, hq2, Nat.mod_eq_of_lt (by omega)]
  have ht0 : t ≠ 0 := by
    intro c
    rw [c, ZMod.val_zero] at htval
    omega
  have uniq : ∀ r : ZMod (gg S), r ≠ 0 → r + r = 0 → r = t := by
    intro r hr h
    have h1 : ((r.val + r.val : ℕ) : ZMod (gg S)) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, h]
    have hd := (ZMod.natCast_eq_zero_iff _ _).1 h1
    have hv := ZMod.val_lt r
    have hv0 : r.val ≠ 0 := fun c => hr ((ZMod.val_eq_zero r).1 c)
    have : r.val + r.val = gg S := by
      obtain ⟨c, hc⟩ := hd
      have : c < 2 := by
        by_contra h2
        have : gg S * 2 ≤ gg S * c := Nat.mul_le_mul_left _ (by omega)
        omega
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> omega
    apply ZMod.val_injective
    omega
  refine ⟨ht0, ?_⟩
  by_contra hτ
  set F := (Finset.univ : Finset (ZMod (gg S))).filter fun r => r ≠ 0 ∧ T.τ r = r with hF
  set M := (Finset.univ : Finset (ZMod (gg S))).filter fun r => r ≠ 0 ∧ T.τ r ≠ r with hM
  have neg : ∀ r, r ≠ 0 → T.τ r = r → T.τ (-r) = -r ∧ -r ≠ r := by
    intro r hr hfix
    have hord : 1 < addOrderOf r := by
      have h0 : 0 < addOrderOf r := addOrderOf_pos r
      have : addOrderOf r ≠ 1 := fun c => hr (AddMonoid.addOrderOf_eq_one_iff.1 c)
      omega
    have e : (addOrderOf r - 1) • r = -r := by
      apply eq_neg_of_add_eq_zero_left
      rw [← succ_nsmul, show addOrderOf r - 1 + 1 = addOrderOf r by omega,
        addOrderOf_nsmul_eq_zero]
    have := (multiples hS T r hr hfix (addOrderOf r - 1) (by omega) (by omega)).1
    rw [e] at this
    refine ⟨this, fun c => ?_⟩
    have h2 : r + r = 0 := by
      nth_rewrite 1 [← c]
      exact neg_add_cancel r
    exact hτ (uniq r hr h2 ▸ hfix)
  have eF : Even F.card := by
    refine even_card_of_involution F (fun r => -r) ?_ ?_ (fun r _ => neg_neg r)
    · intro r hr
      rw [hF, mem_filter] at hr ⊢
      exact ⟨mem_univ _, neg_ne_zero.2 hr.2.1, (neg r hr.2.1 hr.2.2).1⟩
    · intro r hr
      rw [hF, mem_filter] at hr
      exact (neg r hr.2.1 hr.2.2).2
  have eM : Even M.card := by
    refine even_card_of_involution M T.τ ?_ ?_ ?_
    · intro r hr
      rw [hM, mem_filter] at hr ⊢
      obtain ⟨h1, h2⟩ := T.inv r hr.2.1
      exact ⟨mem_univ _, h1, by rw [h2]; exact hr.2.2.symm⟩
    · intro r hr
      rw [hM, mem_filter] at hr
      exact hr.2.2
    · intro r hr
      rw [hM, mem_filter] at hr
      exact (T.inv r hr.2.1).2
  have total : F.card + M.card + 1 = gg S := by
    have h1 : F ∪ M = Finset.univ.erase 0 := by
      ext r
      rw [mem_union, hF, hM, mem_filter, mem_filter, mem_erase]
      simp only [mem_univ, true_and, and_true]
      tauto
    have h2 : Disjoint F M := by
      rw [disjoint_left]
      intro r h1 h2
      rw [hF, mem_filter] at h1
      rw [hM, mem_filter] at h2
      exact h2.2.2 h1.2.2
    rw [← card_union_of_disjoint h2, h1, card_erase_add_one (mem_univ _), card_univ, ZMod.card]
  obtain ⟨a, ha⟩ := eF
  obtain ⟨b, hb⟩ := eM
  omega

/-- With even gcd the quotient `m/g` of the least element by the gcd is even. -/
theorem even_quot (P : Pairing S) (hS : ∃ s ∈ S, 0 < s) (hg : Even (gg S)) :
    Even (mm S / gg S) := by
  obtain ⟨T⟩ := tau_nonempty P hS
  obtain ⟨h1, h2⟩ := half_fixed hS T hg
  obtain ⟨A, _, hc, _⟩ := half P hS T _ h1 h2
  have h := card_lifts hS ((gg S / 2 : ℕ) : ZMod (gg S))
  have e : mm S / gg S = 2 * A.card :=
    Nat.div_eq_of_eq_mul_right (gg_pos hS) (h.symm.trans (congrArg _ hc.symm))
  exact e ▸ even_two_mul _

end SylverCoinage16
