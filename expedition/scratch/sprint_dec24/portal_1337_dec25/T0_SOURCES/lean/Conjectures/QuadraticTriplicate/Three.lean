import Conjectures.QuadraticTriplicate.Cases

/-!
# A two-dimensional change space: the factorization in three independent forms
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Conjectures.QuadraticTriplicate

open Finset F4

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

private lemma binary_l : ∀ p q l : F4, (p * (p + l)).im = 0 → (q * (q + l)).im = 0 →
    (p * (p + l) ≠ 0 ∨ q * (q + l) ≠ 0) → l = 0 ∨ l = 1 := by decide

set_option maxRecDepth 20000 in
private lemma binary_pair_zero : ∀ p p' q q' : F4, p * p = p' * p' → (p * p).im = 0 →
    (q * q) = q' * q' → (q * q).im = 0 → p + p' = 0 ∧ q + q' = 0 := by decide

private lemma sq_binary : ∀ a : F4, a.im = 0 → a * a = a := by decide

private lemma w_sum : ∀ a b : F4, ∀ e : ZMod 2, a * (a + 1) + b * (b + 1) = ⟨e, 0⟩ →
    (a + b + w * ⟨e, 0⟩).im = 0 := by decide

private lemma klein : ∀ a₁ a₂ b₁ b₂ e₁ e₂ : ZMod 2, ¬(a₁ = 0 ∧ a₂ = 0) → ¬(b₁ = 0 ∧ b₂ = 0) →
    ¬(e₁ = 0 ∧ e₂ = 0) → ¬(a₁ = b₁ ∧ a₂ = b₂) → ¬(e₁ = a₁ ∧ e₂ = a₂) →
    ¬(e₁ = b₁ ∧ e₂ = b₂) → a₁ + b₁ = e₁ ∧ a₂ + b₂ = e₂ := by decide

namespace Plane

variable {F : V → W} {J : V →+ V} (P : Plane F J) {m : ℕ} (hF : Triplicate F m) (hJ : Rot J)

include hF hJ in
/-- The case of three independent forms. -/
lemma not_three {A B L : V →+ F4} (hA : IsLin J A) (hB : IsLin J B) (hL : IsLin J L)
    (s : Surj3 A B L) (e1 : ∀ x, P.h₁ x = A x * (A x + L x))
    (e2 : ∀ x, P.h₂ x = B x * (B x + L x)) : False := by
  obtain ⟨X, Y, hp⟩ := P.choose_pairs hF hJ
  -- facts about an exceptional pair
  have facts : ∀ d ∈ P.E, (L (X d) = L (Y d)) ∧ (L (X d) = 0 ∨ L (X d) = 1) ∧
      L (X d + Y d) = 0 ∧ (A (X d + Y d)).im = 0 ∧ (B (X d + Y d)).im = 0 ∧
      P.h₁ (X d + Y d) = A (X d + Y d) * A (X d + Y d) ∧
      P.h₂ (X d + Y d) = B (X d + Y d) * B (X d + Y d) ∧
      ¬(P.h₁ (X d + Y d) = P.h₁ (X d) ∧ P.h₂ (X d + Y d) = P.h₂ (X d)) := by
    intro d hd
    have p := hp d hd
    set x := X d
    set y := Y d
    have hz := p.nonzero hJ
    have i1 : (P.h₁ x).im = 0 := by rw [p.h₁x hJ]
    have i2 : (P.h₂ x).im = 0 := by rw [p.h₂x hJ]
    have y1 := p.h₁y hJ
    have y2 := p.h₂y hJ
    -- the pair difference has a different value
    have hu : ¬(P.h₁ (x + y) = P.h₁ x ∧ P.h₂ (x + y) = P.h₂ x) := by
      rintro ⟨c1, c2⟩
      have hsp := (p.split hF hJ).1
      rw [P.mem_sp] at hsp
      have qf : ∀ (g : V → ZMod 2), IsJQuad J g → formOf J g (x + y) = formOf J g x →
          formOf J g y = formOf J g x → formOf J g (x + J y) = 0 := by
        intro g hg c c'
        have hh := hg.isQF hJ
        set h := formOf J g
        have hpol : pol h x y = h x := by
          unfold pol; rw [c, c', F4.add_self, zero_add]
        have hsm : J y = sm J w y := (sm_w J y).symm
        rw [hh.map_add, hsm, hh.sm, hh.pol_sm_right, hpol, c']
        have : ∀ t : F4, t + w * w * t + w * t = 0 := by decide
        exact this _
      have g1 := hF.quad_rdiff hJ P.φ₁
      have g2 := hF.quad_rdiff hJ P.φ₂
      rcases hsp with c | c
      · exact c (qf P.g₁ g1 c1 y1)
      · exact c (qf P.g₂ g2 c2 y2)
    rw [e1] at i1 y1
    rw [e2] at i2 y2
    rw [e1 x] at y1
    rw [e2 x] at y2
    rw [e1, e2] at hz
    have lx := binary_l _ _ _ i1 i2 hz
    have ly : L y = 0 ∨ L y = 1 := binary_l _ _ _ (by rw [y1]; exact i1) (by rw [y2]; exact i2)
      (by rw [y1, y2]; exact hz)
    -- a pair with different values of `L` is impossible
    have mixed : ∀ a b : V, (a = x ∧ b = y) ∨ (a = y ∧ b = x) → L a = 1 → L b = 0 → False := by
      intro a b hab la lb
      apply hu
      have va : P.h₁ a = P.h₁ x ∧ P.h₂ a = P.h₂ x := by
        rcases hab with ⟨r, -⟩ | ⟨r, -⟩ <;> subst r
        · exact ⟨rfl, rfl⟩
        · exact ⟨p.h₁y hJ, p.h₂y hJ⟩
      have vb : P.h₁ b = P.h₁ x ∧ P.h₂ b = P.h₂ x := by
        rcases hab with ⟨-, r⟩ | ⟨-, r⟩ <;> subst r
        · exact ⟨p.h₁y hJ, p.h₂y hJ⟩
        · exact ⟨rfl, rfl⟩
      have hab' : a + b = x + y := by
        rcases hab with ⟨r, t⟩ | ⟨r, t⟩ <;> subst r <;> subst t
        · rfl
        · exact add_comm _ _
      have luv : L (x + y) = 1 := by rw [← hab', _root_.map_add, la, lb, add_zero]
      have key : ∀ (f : V → F4) (C : V →+ F4), (∀ z, f z = C z * (C z + L z)) →
          f a = f x → f b = f x → (f x).im = 0 → f (x + y) = f x := by
        intro f C hf fa fb fi
        have hb : f x = C b * C b := by rw [← fb, hf, lb, add_zero]
        have ha : C a * (C a + 1) = C b * C b := by rw [← hb, ← fa, hf, la]
        have hsum : C (x + y) = C a + C b := by rw [← hab', _root_.map_add]
        have fin : ∀ p p' t : F4, p * (p + 1) = p' * p' → (p' * p').im = 0 → t = p + p' →
            t * (t + 1) = p' * p' := by decide
        rw [hf, luv, hb]
        exact fin _ _ _ ha (hb ▸ fi) hsum
      exact ⟨key P.h₁ A e1 va.1 vb.1 (by rw [p.h₁x hJ]),
        key P.h₂ B e2 va.2 vb.2 (by rw [p.h₂x hJ])⟩
    have leq : L x = L y := by
      rcases lx with a | a <;> rcases ly with b | b
      · rw [a, b]
      · exact (mixed y x (Or.inr ⟨rfl, rfl⟩) b a).elim
      · exact (mixed x y (Or.inl ⟨rfl, rfl⟩) a b).elim
      · rw [a, b]
    have lu : L (x + y) = 0 := by rw [_root_.map_add, leq, F4.add_self]
    have au : A (x + y) = A x + A y := _root_.map_add _ _ _
    have bu : B (x + y) = B x + B y := _root_.map_add _ _ _
    have bin : (A (x + y)).im = 0 ∧ (B (x + y)).im = 0 := by
      rw [au, bu]
      rcases lx with a | a
      · have b : L y = 0 := by rw [← leq, a]
        rw [a, add_zero] at i1 i2
        rw [a, b, add_zero, add_zero] at y1 y2
        obtain ⟨c1, c2⟩ := binary_pair_zero _ _ _ _ y1.symm i1 y2.symm i2
        rw [c1, c2]; exact ⟨rfl, rfl⟩
      · have b : L y = 1 := by rw [← leq, a]
        rw [a] at i1 i2
        rw [a, b] at y1 y2
        have key : ∀ p p' : F4, p' * (p' + 1) = p * (p + 1) → (p * (p + 1)).im = 0 →
            (p + p').im = 0 := by decide
        exact ⟨key _ _ y1 i1, key _ _ y2 i2⟩
    have v1 : P.h₁ (x + y) = A (x + y) * A (x + y) := by rw [e1, lu, add_zero]
    have v2 : P.h₂ (x + y) = B (x + y) * B (x + y) := by rw [e2, lu, add_zero]
    exact ⟨leq, lx, lu, bin.1, bin.2, v1, v2, hu⟩
  -- cosets whose pair difference lies in the common kernel
  let K : Finset V := (univ.filter fun v => A v = 0 ∧ B v = 0 ∧ L v = 0).erase 0
  let E₀ := P.E.filter fun d => A (X d + Y d) = 0 ∧ B (X d + Y d) = 0
  let E₁ := P.E.filter fun d => ¬(A (X d + Y d) = 0 ∧ B (X d + Y d) = 0)
  have hsplit : E₀.card + E₁.card = P.E.card := card_filter_add_card_filter_not _
  have hN0 : E₀.card ≤ K.card := by
    refine P.card_le_kernel hF hJ E₀ X Y (fun d hd => hp d (mem_filter.1 hd).1) K
      (fun u hu => ?_) (fun d hd => ?_)
    · obtain ⟨h0, hu⟩ := mem_erase.1 hu
      obtain ⟨-, a, b, c⟩ := mem_filter.1 hu
      refine mem_erase.2 ⟨mt (hJ.eq_zero_iff u).1 h0, mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩⟩
      · rw [hA, a, mul_zero]
      · rw [hB, b, mul_zero]
      · rw [hL, c, mul_zero]
    · obtain ⟨hdE, a, b⟩ := mem_filter.1 hd
      have p := hp d hdE
      exact mem_erase.2 ⟨fun h => p.ne (by rw [add_eq_zero_iff_eq'.1 h]),
        mem_filter.2 ⟨mem_univ _, a, b, (facts d hdE).2.2.1⟩⟩
  -- the others are determined by the pair difference
  let U : Finset V := univ.filter fun v =>
    L v = 0 ∧ (A v).im = 0 ∧ (B v).im = 0 ∧ ¬(A v = 0 ∧ B v = 0)
  have hN1 : E₁.card ≤ U.card := by
    refine card_le_card_of_injOn (fun d => X d + Y d) (fun d hd => ?_) (fun d hd d' hd' h => ?_)
    · obtain ⟨hdE, ne⟩ := mem_filter.1 hd
      obtain ⟨-, -, lu, au, bu, -⟩ := facts d hdE
      exact mem_filter.2 ⟨mem_univ _, lu, au, bu, ne⟩
    by_contra hdd
    obtain ⟨hdE, ne⟩ := mem_filter.1 hd
    obtain ⟨hdE', -⟩ := mem_filter.1 hd'
    have p := hp d hdE
    have p' := hp d' hdE'
    obtain ⟨leq, lx, lu, au, bu, v1, v2, hu⟩ := facts d hdE
    obtain ⟨-, lx', -, -, -, -, -, hu'⟩ := facts d' hdE'
    set x := X d
    set y := Y d
    set v := X d'
    set v' := Y d'
    change x + y = v + v' at h
    set u := x + y with hudef
    have hz : F x + F y ≠ F v + F v' := fun e =>
      hdd (P.pair_inj hF hJ p p' 0 (by rw [Function.iterate_zero_apply, ← h]) e)
    set e₁ := (A u).re with he1
    set e₂ := (B u).re with he2
    have Au : A u = ⟨e₁, 0⟩ := by rw [he1, ← au]
    have Bu : B u = ⟨e₂, 0⟩ := by rw [he2, ← bu]
    have h1u : P.h₁ u = ⟨e₁, 0⟩ := by rw [v1, sq_binary _ au, Au]
    have h2u : P.h₂ u = ⟨e₂, 0⟩ := by rw [v2, sq_binary _ bu, Bu]
    have gu1 : P.g₁ u = 0 := congrArg F4.im h1u
    have gu2 : P.g₂ u = 0 := congrArg F4.im h2u
    have gJu1 : P.g₁ (J u) = e₁ := congrArg F4.re h1u
    have gJu2 : P.g₂ (J u) = e₂ := congrArg F4.re h2u
    have ene : ¬(e₁ = 0 ∧ e₂ = 0) := by
      rintro ⟨a, b⟩
      exact ne ⟨by rw [Au, a]; rfl, by rw [Bu, b]; rfl⟩
    have Ru : Rdiff F J u = 0 := (P.rdiff_zero_iff u).2 ⟨gu1, gu2⟩
    set zu := Rdiff F J (J u) with hzu
    have φ1 : P.φ₁ zu = e₁ := gJu1
    have φ2 : P.φ₂ zu = e₂ := gJu2
    have zsum : (F x + F y) + (F v + F v') = zu := by
      have coords : ∀ c c' : W, c ∈ P.Z → c' ∈ P.Z → P.φ₁ c = P.φ₁ c' → P.φ₂ c = P.φ₂ c' →
          c = c' := by
        intro c c' hc hc' a b
        have := P.eq_zero_of (add_mem hc hc')
          (by rw [_root_.map_add, a]; exact CharTwo.add_self_eq_zero _)
          (by rw [_root_.map_add, b]; exact CharTwo.add_self_eq_zero _)
        exact add_eq_zero_iff_eq'.1 this
      have nz : ∀ c : W, c ∈ P.Z → c ≠ 0 → ¬(P.φ₁ c = 0 ∧ P.φ₂ c = 0) :=
        fun c hc h0 h => h0 (P.eq_zero_of hc h.1 h.2)
      have i1 : (⟨P.φ₁ (F x + F y), 0⟩ : F4) = P.h₁ x := (p.h₁x hJ).symm
      have i2 : (⟨P.φ₂ (F x + F y), 0⟩ : F4) = P.h₂ x := (p.h₂x hJ).symm
      have i1' : (⟨P.φ₁ (F v + F v'), 0⟩ : F4) = P.h₁ v := (p'.h₁x hJ).symm
      have i2' : (⟨P.φ₂ (F v + F v'), 0⟩ : F4) = P.h₂ v := (p'.h₂x hJ).symm
      have zuZ : zu ∈ P.Z := P.mem (J u)
      have k := klein (P.φ₁ (F x + F y)) (P.φ₂ (F x + F y)) (P.φ₁ (F v + F v'))
        (P.φ₂ (F v + F v')) e₁ e₂ (nz _ p.zmem p.zne) (nz _ p'.zmem p'.zne) ene
        (fun c => hz (coords _ _ p.zmem p'.zmem c.1 c.2))
        (fun c => hu ⟨by rw [h1u, ← i1, c.1], by rw [h2u, ← i2, c.2]⟩)
        (fun c => by
          have huv : v + v' = u := h.symm
          apply hu'
          rw [huv]
          exact ⟨by rw [h1u, ← i1', c.1], by rw [h2u, ← i2', c.2]⟩)
      refine coords _ _ (add_mem p.zmem p'.zmem) zuZ ?_ ?_
      · rw [_root_.map_add, φ1]; exact k.1
      · rw [_root_.map_add, φ2]; exact k.2
    -- both values of `L` are one
    have lone : ∀ (q q' : V) (d : W ⧸ P.Z), P.IsPair d q q' → L q = L q' → (L q = 0 ∨ L q = 1) →
        q + q' = u → L q = 1 := by
      intro q q' d q0 le lq hq
      rcases lq with a | a
      swap
      · exact a
      exfalso
      have b : L q' = 0 := by rw [← le, a]
      have i1 : (P.h₁ q).im = 0 := by rw [q0.h₁x hJ]
      have i2 : (P.h₂ q).im = 0 := by rw [q0.h₂x hJ]
      have y1 := q0.h₁y hJ
      have y2 := q0.h₂y hJ
      rw [e1, e1, a, b, add_zero, add_zero] at y1
      rw [e2, e2, a, b, add_zero, add_zero] at y2
      rw [e1, a, add_zero] at i1
      rw [e2, a, add_zero] at i2
      obtain ⟨c1, c2⟩ := binary_pair_zero _ _ _ _ y1.symm i1 y2.symm i2
      apply ne
      rw [← hq, _root_.map_add, _root_.map_add]
      exact ⟨c1, c2⟩
    have hvv : v + v' = u := h.symm
    have l1 : L x = 1 := lone x y d p leq lx hudef.symm
    have l2 : L v = 1 := lone v v' d' p' (facts d' hdE').1 lx' hvv
    set w₀ := x + v + J u with hw0
    have Lw : L w₀ = 0 := by
      rw [hw0, _root_.map_add, _root_.map_add, hL, lu, mul_zero, add_zero, l1, l2, F4.add_self]
    have binw : ∀ (C : V →+ F4), IsLin J C → ∀ (e : ZMod 2), C u = ⟨e, 0⟩ →
        C x * (C x + 1) + C v * (C v + 1) = ⟨e, 0⟩ → (C w₀).im = 0 ∧ (C (w₀ + u)).im = 0 := by
      intro C hC e cu hs
      have h1 : (C w₀).im = 0 := by
        rw [hw0, _root_.map_add, _root_.map_add, hC, cu]
        exact w_sum _ _ _ hs
      refine ⟨h1, ?_⟩
      rw [_root_.map_add, F4.add_im, h1, cu, zero_add]
    have sumφ : ∀ φ : W →+ ZMod 2, φ (F x + F y) + φ (F v + F v') = φ zu := fun φ => by
      rw [← _root_.map_add, zsum]
    have pair01 : ∀ a b c : ZMod 2, a + b = c → (⟨a, 0⟩ : F4) + ⟨b, 0⟩ = ⟨c, 0⟩ := by decide
    have bA := binw A hA e₁ Au (by
      have a1 : A x * (A x + 1) = ⟨P.φ₁ (F x + F y), 0⟩ := by
        rw [← p.h₁x hJ, e1, l1]
      have a2 : A v * (A v + 1) = ⟨P.φ₁ (F v + F v'), 0⟩ := by
        rw [← p'.h₁x hJ, e1, l2]
      rw [a1, a2]
      exact pair01 _ _ _ ((sumφ P.φ₁).trans φ1))
    have bB := binw B hB e₂ Bu (by
      have a1 : B x * (B x + 1) = ⟨P.φ₂ (F x + F y), 0⟩ := by
        rw [← p.h₂x hJ, e2, l1]
      have a2 : B v * (B v + 1) = ⟨P.φ₂ (F v + F v'), 0⟩ := by
        rw [← p'.h₂x hJ, e2, l2]
      rw [a1, a2]
      exact pair01 _ _ _ ((sumφ P.φ₂).trans φ2))
    have Rzero : ∀ t : V, L t = 0 → (A t).im = 0 → (B t).im = 0 → F (J t) = F (J (J t)) := by
      intro t lt at' bt
      have g1 : P.g₁ t = 0 := by
        have : (P.h₁ t).im = 0 := by rw [e1, lt, add_zero, sq_binary _ at']; exact at'
        exact this
      have g2 : P.g₂ t = 0 := by
        have : (P.h₂ t).im = 0 := by rw [e2, lt, add_zero, sq_binary _ bt]; exact bt
        exact this
      exact add_eq_zero_iff_eq'.1 ((P.rdiff_zero_iff t).2 ⟨g1, g2⟩)
    have Lwu : L (w₀ + u) = 0 := by rw [_root_.map_add, Lw, lu, add_zero]
    have c1 := Rzero w₀ Lw bA.1 bB.1
    have c2 := Rzero (w₀ + u) Lwu bA.2 bB.2
    -- the translates of `w₀` by `u` have the same value
    have Dadd : ∀ s a b c : V, F (a + b + c) + F (a + b + c + s)
        = (F a + F (a + s)) + (F b + F (b + s)) + (F c + F (c + s)) := by
      intro s a b c
      have D : ∀ t, F t + F (t + s) = F s + polar F s t := by
        intro t
        rw [hF.map_add t s, polar_comm F t s]
        have : F t + (F t + F s + polar F s t) = (F t + F t) + (F s + polar F s t) := by abel
        rw [this, add_self, zero_add]
      rw [D, D, D, D, hF.polar_add_right, hF.polar_add_right]
      have : (F s + polar F s a) + (F s + polar F s b) + (F s + polar F s c)
          = (F s + F s) + (F s + (polar F s a + polar F s b + polar F s c)) := by abel
      rw [this, add_self, zero_add]
    have huJ : ∀ (k : ℕ), k = 1 ∨ k = 2 → F (J^[k] w₀) = F (J^[k] (w₀ + u)) := by
      intro k hk
      have main : ∀ (s a b c : V), F a + F (a + s) = F x + F y →
          F b + F (b + s) = F v + F v' → F c + F (c + s) = zu → F (a + b + c) = F (a + b + c + s) := by
        intro s a b c ha hb hc
        have := Dadd s a b c
        rw [ha, hb, hc, zsum, add_self] at this
        exact add_eq_zero_iff_eq'.1 this
      have xy : x + u = y := by rw [hudef, ← add_assoc, add_self, zero_add]
      have vv : v + u = v' := by rw [← hvv, ← add_assoc, add_self, zero_add]
      have Ruu : F (J u) = F (J (J u)) := add_eq_zero_iff_eq'.1 Ru
      rcases hk with rfl | rfl
      · have := main (J u) (J x) (J v) (J (J u))
          (by rw [← _root_.map_add, xy]; exact p.diff.1)
          (by rw [← _root_.map_add, vv]; exact p'.diff.1)
          (by
            rw [add_eq_zero_iff_eq'.1 (hJ u), hzu]
            change _ = F (J (J u)) + F (J (J (J u)))
            rw [hJ.cube])
        simp only [Function.iterate_one]
        rw [_root_.map_add J w₀, hw0, _root_.map_add, _root_.map_add]
        exact this
      · have := main (J (J u)) (J (J x)) (J (J v)) (J (J (J u)))
          (by rw [← _root_.map_add, ← _root_.map_add, xy]; exact p.diff.2)
          (by rw [← _root_.map_add, ← _root_.map_add, vv]; exact p'.diff.2)
          (by
            have e : J (J (J u)) + J (J u) = J u := by
              rw [hJ.cube, hJ.sq u, ← add_assoc, add_self, zero_add]
            rw [e, hJ.cube, hzu]
            change F u + F (J u) = F (J (J u)) + F (J (J (J u)))
            rw [hJ.cube, ← Ruu, add_comm])
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
        rw [_root_.map_add J w₀, _root_.map_add J (J w₀), hw0, _root_.map_add, _root_.map_add,
          _root_.map_add, _root_.map_add]
        exact this
    have d1 := huJ 1 (Or.inl rfl)
    have d2 := huJ 2 (Or.inr rfl)
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at d1 d2
    have u0 : u ≠ 0 := fun h => p.ne (by rw [add_eq_zero_iff_eq'.1 h])
    have Ju0 : J u ≠ 0 := mt (hJ.eq_zero_iff u).1 u0
    have F0 : ∀ a b : V, F (J a) = F (J b) → a = 0 → b = 0 := by
      intro a b h ha
      rw [ha, _root_.map_zero, hF.F_zero] at h
      exact (hJ.eq_zero_iff b).1 ((hF.zero_iff _).1 h.symm)
    have w0ne : w₀ ≠ 0 := fun h => by
      have := F0 _ _ d1 h
      rw [h, zero_add] at this
      exact u0 this
    have wune : w₀ ≠ u := fun h => by
      have := F0 _ _ d1.symm (by rw [h, add_self])
      exact w0ne this
    have wJ : w₀ ≠ J u := fun h => by
      have ha := bA.1
      have hb := bB.1
      rw [h, hA, Au] at ha
      rw [h, hB, Bu] at hb
      have key : ∀ e : ZMod 2, (w * ⟨e, 0⟩ : F4).im = 0 → e = 0 := by decide
      exact ene ⟨key _ ha, key _ hb⟩
    have wJJ : w₀ ≠ J (J u) := fun h => by
      have ha := bA.1
      have hb := bB.1
      rw [h, hA, hA, Au] at ha
      rw [h, hB, hB, Bu] at hb
      have key : ∀ e : ZMod 2, (w * (w * ⟨e, 0⟩) : F4).im = 0 → e = 0 := by decide
      exact ene ⟨key _ ha, key _ hb⟩
    have Jw0 : J w₀ ≠ 0 := mt (hJ.eq_zero_iff _).1 w0ne
    have n1 : J w₀ ≠ J (J w₀) := fun e => hJ.ne_self Jw0 e.symm
    have n2 : J w₀ ≠ J (w₀ + u) := fun e => by
      have := hJ.injective e
      exact u0 (by
        have h := congrArg (w₀ + ·) this
        simp only [← add_assoc, add_self, zero_add] at h
        exact h.symm)
    have n3 : J (J w₀) ≠ J (J (w₀ + u)) := fun e => n2 (hJ.injective e)
    have n4 : J (w₀ + u) ≠ J (J (w₀ + u)) := fun e => by
      have h0 : w₀ + u ≠ 0 := fun h => wune (add_eq_zero_iff_eq'.1 h)
      exact hJ.ne_self (mt (hJ.eq_zero_iff _).1 h0) e.symm
    have n5 : J w₀ ≠ J (J (w₀ + u)) := fun e => by
      apply wJJ
      have h1 : w₀ = J (w₀ + u) := hJ.injective e
      have h2 : J (J w₀) = w₀ + u := by
        conv_lhs => rw [h1]
        exact hJ.cube _
      have h3 : J w₀ = u := add_left_cancel ((hJ.sq w₀).symm.trans h2)
      rw [← h3, hJ.cube]
    have n6 : J (J w₀) ≠ J (w₀ + u) := fun e => by
      apply wJ
      have h1 : J w₀ = w₀ + u := hJ.injective e
      have h2 : J (J (J w₀)) = w₀ := hJ.cube _
      rw [h1, _root_.map_add, _root_.map_add, hJ.sq w₀, h1, hJ.sq u] at h2
      -- `h2 : w₀ + (w₀ + u) + (u + J u) = w₀`
      have h3 : w₀ + (w₀ + u) + (u + J u) = J u := by
        have : w₀ + (w₀ + u) + (u + J u) = (w₀ + w₀) + (u + u) + J u := by abel
        rw [this, add_self, add_self, zero_add, zero_add]
      exact h2.symm.trans h3
    have t0 : F (J w₀) ≠ 0 := fun h => Jw0 ((hF.zero_iff _).1 h)
    have hfib := hF.card_fiber (hF.map_mem_T Jw0)
    have sub : ({J w₀, J (J w₀), J (w₀ + u), J (J (w₀ + u))} : Finset V)
        ⊆ (univ.erase (0 : V)).filter (fun z => F z = F (J w₀)) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      have val : F z = F (J w₀) := by
        rcases hz with rfl | rfl | rfl | rfl
        · rfl
        · exact c1.symm
        · exact d1.symm
        · exact d2.symm.trans c1.symm
      rw [mem_filter, mem_erase]
      refine ⟨⟨fun h => t0 (by rw [← val, h, hF.F_zero]), mem_univ _⟩, val⟩
    have := card_le_card sub
    rw [hfib, card_insert_of_notMem, card_insert_of_notMem, card_pair n4] at this
    · omega
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨n6, n3⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨n1, n2, n5⟩
  -- counting
  have c1 : P.sp.card * 64 = 4 ^ m * 51 := by
    have : P.sp = univ.filter fun x => A x * (A x + L x) ≠ 0 ∨ B x * (B x + L x) ≠ 0 := by
      ext x; rw [mem_filter]; simp only [mem_univ, true_and]; rw [P.mem_sp, e1, e2]
    rw [this]
    exact count3 s (fun a b l => a * (a + l) ≠ 0 ∨ b * (b + l) ≠ 0) hF.cardV (by decide)
  have c2 : (univ.filter fun v => A v = 0 ∧ B v = 0 ∧ L v = 0).card * 64 = 4 ^ m * 1 :=
    count3 s (fun a b c => a = 0 ∧ b = 0 ∧ c = 0) hF.cardV (by decide)
  have c3 : U.card * 64 = 4 ^ m * 3 :=
    count3 s (fun a b l => l = 0 ∧ a.im = 0 ∧ b.im = 0 ∧ ¬(a = 0 ∧ b = 0)) hF.cardV (by decide)
  have hK : K.card + 1 = (univ.filter fun v => A v = 0 ∧ B v = 0 ∧ L v = 0).card :=
    card_erase_add_one (by simp)
  have h1 := P.two_sp_le hF hJ
  have h2 := P.eight_sum_Ic_le hF
  have hQ : 0 < 4 ^ m := by positivity
  omega

end Plane

end Conjectures.QuadraticTriplicate
