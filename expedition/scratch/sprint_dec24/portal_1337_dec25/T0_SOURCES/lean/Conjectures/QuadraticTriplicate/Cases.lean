import Conjectures.QuadraticTriplicate.Pairs

/-!
# A two-dimensional change space: excluding the factorizations
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Conjectures.QuadraticTriplicate

open Finset F4

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- Multiplication of a linear form by a scalar. -/
def sc (c : F4) (A : V →+ F4) : V →+ F4 := (AddMonoidHom.mulLeft c).comp A

@[simp] lemma sc_apply (c : F4) (A : V →+ F4) (x : V) : sc c A x = c * A x := rfl

lemma IsLin.sc {J : V →+ V} {A : V →+ F4} (hA : IsLin J A) (c : F4) :
    IsLin J (Conjectures.QuadraticTriplicate.sc c A) := fun x => by
  simp only [sc_apply, hA x]; ring

/-- Three jointly surjective forms. -/
def Surj3 (A B C : V →+ F4) : Prop := Function.Surjective (A.prod (B.prod C))

/-- Four jointly surjective forms. -/
def Surj4 (A B C D : V →+ F4) : Prop := Function.Surjective (A.prod (B.prod (C.prod D)))

lemma Surj2.get {A B : V →+ F4} (h : Surj2 A B) (a b : F4) : ∃ x, A x = a ∧ B x = b := by
  obtain ⟨x, hx⟩ := h (a, b)
  exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩

lemma Surj2.mk {A B : V →+ F4} (h : ∀ a b, ∃ x, A x = a ∧ B x = b) : Surj2 A B := by
  rintro ⟨a, b⟩
  obtain ⟨x, h1, h2⟩ := h a b
  exact ⟨x, Prod.ext h1 h2⟩

lemma Surj3.get {A B C : V →+ F4} (h : Surj3 A B C) (a b c : F4) :
    ∃ x, A x = a ∧ B x = b ∧ C x = c := by
  obtain ⟨x, hx⟩ := h (a, b, c)
  exact ⟨x, congrArg Prod.fst hx, congrArg (fun p => p.2.1) hx, congrArg (fun p => p.2.2) hx⟩

lemma Surj3.mk {A B C : V →+ F4} (h : ∀ a b c, ∃ x, A x = a ∧ B x = b ∧ C x = c) :
    Surj3 A B C := by
  rintro ⟨a, b, c⟩
  obtain ⟨x, h1, h2, h3⟩ := h a b c
  exact ⟨x, Prod.ext h1 (Prod.ext h2 h3)⟩

lemma Surj4.get {A B C D : V →+ F4} (h : Surj4 A B C D) (a b c d : F4) :
    ∃ x, A x = a ∧ B x = b ∧ C x = c ∧ D x = d := by
  obtain ⟨x, hx⟩ := h (a, b, c, d)
  exact ⟨x, congrArg Prod.fst hx, congrArg (fun p => p.2.1) hx,
    congrArg (fun p => p.2.2.1) hx, congrArg (fun p => p.2.2.2) hx⟩

lemma inv_mul_c (c a : F4) (hc : c ≠ 0) : c * (c⁻¹ * a) = a := by
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma Surj2.swap {A B : V →+ F4} (h : Surj2 A B) : Surj2 B A := by
  refine Surj2.mk fun a b => ?_
  obtain ⟨x, h1, h2⟩ := h.get b a
  exact ⟨x, h2, h1⟩

lemma Surj2.of_sc_left {A B : V →+ F4} {c : F4} (hc : c ≠ 0) (h : Surj2 (sc c A) B) :
    Surj2 A B := by
  refine Surj2.mk fun a b => ?_
  obtain ⟨x, h1, h2⟩ := h.get (c * a) b
  exact ⟨x, mul_left_cancel₀ hc h1, h2⟩

lemma Surj2.sc_right {A B : V →+ F4} {c : F4} (hc : c ≠ 0) (h : Surj2 A B) :
    Surj2 A (sc c B) := by
  refine Surj2.mk fun a b => ?_
  obtain ⟨x, h1, h2⟩ := h.get a (c⁻¹ * b)
  exact ⟨x, h1, by rw [sc_apply, h2, inv_mul_c c b hc]⟩

/-- A linear form that is not independent of `A`, `B` is a combination of them. -/
lemma span2 {J : V →+ V} {A B C : V →+ F4} (hA : IsLin J A) (hB : IsLin J B) (hC : IsLin J C)
    (h : Surj2 A B) (hn : ¬ Surj3 A B C) : ∃ a b : F4, ∀ x, C x = a * A x + b * B x := by
  have ker : ∀ x, A x = 0 → B x = 0 → C x = 0 := by
    intro x ha hb
    by_contra hc
    refine hn (Surj3.mk fun a b c => ?_)
    obtain ⟨y, h1, h2⟩ := h.get a b
    refine ⟨y + sm J ((c + C y) * (C x)⁻¹) x, ?_, ?_, ?_⟩
    · rw [_root_.map_add, hA.sm, ha, mul_zero, add_zero, h1]
    · rw [_root_.map_add, hB.sm, hb, mul_zero, add_zero, h2]
    · rw [_root_.map_add, hC.sm, mul_assoc, inv_mul_cancel₀ hc, mul_one, add_comm c,
        ← add_assoc, F4.add_self, zero_add]
  obtain ⟨e, e1, e2⟩ := h.get 1 0
  obtain ⟨f, f1, f2⟩ := h.get 0 1
  refine ⟨C e, C f, fun x => ?_⟩
  have := ker (x + sm J (A x) e + sm J (B x) f) (by
    rw [_root_.map_add, _root_.map_add, hA.sm, hA.sm, e1, f1, mul_one, mul_zero, add_zero,
      F4.add_self]) (by
    rw [_root_.map_add, _root_.map_add, hB.sm, hB.sm, e2, f2, mul_one, mul_zero, add_zero,
      F4.add_self])
  rw [_root_.map_add, _root_.map_add, hC.sm, hC.sm, add_assoc, CharTwo.add_eq_zero] at this
  rw [this]; ring

lemma span3 {J : V →+ V} {A B C D : V →+ F4} (hA : IsLin J A) (hB : IsLin J B) (hC : IsLin J C)
    (hD : IsLin J D) (h : Surj3 A B C) (hn : ¬ Surj4 A B C D) :
    ∃ a b c : F4, ∀ x, D x = a * A x + b * B x + c * C x := by
  have ker : ∀ x, A x = 0 → B x = 0 → C x = 0 → D x = 0 := by
    intro x ha hb hc
    by_contra hd
    apply hn
    rintro ⟨a, b, c, d⟩
    obtain ⟨y, h1, h2, h3⟩ := h.get a b c
    refine ⟨y + sm J ((d + D y) * (D x)⁻¹) x, Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · change A _ = a
      rw [_root_.map_add, hA.sm, ha, mul_zero, add_zero, h1]
    · change B _ = b
      rw [_root_.map_add, hB.sm, hb, mul_zero, add_zero, h2]
    · change C _ = c
      rw [_root_.map_add, hC.sm, hc, mul_zero, add_zero, h3]
    · change D _ = d
      rw [_root_.map_add, hD.sm, mul_assoc, inv_mul_cancel₀ hd, mul_one, add_comm d,
        ← add_assoc, F4.add_self, zero_add]
  obtain ⟨e, e1, e2, e3⟩ := h.get 1 0 0
  obtain ⟨f, f1, f2, f3⟩ := h.get 0 1 0
  obtain ⟨k, k1, k2, k3⟩ := h.get 0 0 1
  refine ⟨D e, D f, D k, fun x => ?_⟩
  have := ker (x + sm J (A x) e + sm J (B x) f + sm J (C x) k) (by
    simp only [_root_.map_add, hA.sm, e1, f1, k1, mul_one, mul_zero, add_zero, F4.add_self]) (by
    simp only [_root_.map_add, hB.sm, e2, f2, k2, mul_one, mul_zero, add_zero, F4.add_self]) (by
    simp only [_root_.map_add, hC.sm, e3, f3, k3, mul_one, mul_zero, add_zero, F4.add_self])
  simp only [_root_.map_add, hD.sm] at this
  rw [add_assoc, add_assoc, CharTwo.add_eq_zero] at this
  rw [this]; ring

lemma card_preimage' {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (φ : V →+ G)
    (hφ : Function.Surjective φ) (p : G → Prop) [DecidablePred p] {Q n k : ℕ}
    (hQ : Fintype.card V = Q) (hn : Fintype.card G = n) (hk : (univ.filter p).card = k) :
    (univ.filter fun x => p (φ x)).card * n = Q * k := by
  have := card_preimage φ hφ (univ.filter p)
  simp only [mem_filter, mem_univ, true_and] at this
  rw [← hQ, ← hn, ← hk]; exact this

lemma count2 {A B : V →+ F4} (s : Surj2 A B) (p : F4 → F4 → Prop)
    [∀ a b, Decidable (p a b)] {Q k : ℕ} (hQ : Fintype.card V = Q)
    (hk : (univ.filter fun q : F4 × F4 => p q.1 q.2).card = k) :
    (univ.filter fun x => p (A x) (B x)).card * 16 = Q * k :=
  card_preimage' (A.prod B) s (fun q : F4 × F4 => p q.1 q.2) (n := 16) hQ (by decide) hk

lemma count3 {A B C : V →+ F4} (s : Surj3 A B C) (p : F4 → F4 → F4 → Prop)
    [∀ a b c, Decidable (p a b c)] {Q k : ℕ} (hQ : Fintype.card V = Q)
    (hk : (univ.filter fun q : F4 × F4 × F4 => p q.1 q.2.1 q.2.2).card = k) :
    (univ.filter fun x => p (A x) (B x) (C x)).card * 64 = Q * k :=
  card_preimage' (A.prod (B.prod C)) s (fun q : F4 × F4 × F4 => p q.1 q.2.1 q.2.2)
    (n := 64) hQ (by decide) hk

namespace Plane

variable {F : V → W} {J : V →+ V} (P : Plane F J) {m : ℕ} (hF : Triplicate F m) (hJ : Rot J)

include hF hJ in
/-- Exceptional cosets whose pair difference lies in a `J`-invariant set `K`. -/
lemma card_le_kernel (E' : Finset (W ⧸ P.Z)) (X Y : W ⧸ P.Z → V)
    (hp : ∀ d ∈ E', P.IsPair d (X d) (Y d)) (K : Finset V) (hK : ∀ u ∈ K, J u ∈ K)
    (hmem : ∀ d ∈ E', X d + Y d ∈ K) : E'.card ≤ K.card := by
  have hu : ∀ d ∈ E', X d + Y d ≠ 0 := fun d hd h =>
    (hp d hd).ne (by rw [add_eq_zero_iff_eq'.1 h])
  have hiter : ∀ k u, u ∈ K → J^[k] u ∈ K := by
    intro k
    induction k with
    | zero => exact fun u h => h
    | succ k ih => intro u h; rw [Function.iterate_succ_apply]; exact ih _ (hK u h)
  have key : (E' ×ˢ (univ : Finset (Fin 3))).card ≤ (K ×ˢ P.nz).card := by
    refine card_le_card_of_injOn
      (fun a => (J^[a.2.val] (X a.1 + Y a.1), F (X a.1) + F (Y a.1))) ?_ ?_
    · intro a ha
      have ha' := (mem_product.1 ha).1
      exact mem_product.2 ⟨hiter _ _ (hmem _ ha'),
        (P.mem_nz_iff _).2 ⟨(hp _ ha').zmem, (hp _ ha').zne⟩⟩
    · rintro ⟨d, k⟩ ha ⟨d', l⟩ hb h
      have ha' := (mem_product.1 ha).1
      have hb' := (mem_product.1 hb).1
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hcube : ∀ u : V, J^[3] u = u := fun u => hJ.cube u
      have h3 : X d + Y d = J^[3 - k.val + l.val] (X d' + Y d') := by
        rw [Function.iterate_add_apply, ← h1, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (by omega), hcube]
      have hd := P.pair_inj hF hJ (hp d ha') (hp d' hb') _ h3 h2
      subst hd
      have hne := hu d ha'
      have n1 : J (X d + Y d) ≠ X d + Y d := hJ.ne_self hne
      have n2 : J (J (X d + Y d)) ≠ X d + Y d := fun e => by
        have := congrArg J e
        rw [hJ.cube] at this
        exact n1 this.symm
      have n3 : J (J (X d + Y d)) ≠ J (X d + Y d) := fun e => n1 (hJ.injective e)
      have : k = l := by
        fin_cases k <;> fin_cases l <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one,
            Fin.val_two, Function.iterate_zero_apply, Function.iterate_succ_apply] at h1 <;>
          first
            | rfl
            | exact absurd h1.symm n1
            | exact absurd h1 n1
            | exact absurd h1.symm n2
            | exact absurd h1 n2
            | exact absurd h1.symm n3
            | exact absurd h1 n3
      rw [this]
  rw [card_product, card_product, card_univ, Fintype.card_fin] at key
  have : P.nz.card ≤ 3 := card_le_three
  have := Nat.mul_le_mul_left K.card this
  omega

include hF hJ in
lemma choose_pairs : ∃ X Y : W ⧸ P.Z → V, ∀ d ∈ P.E, P.IsPair d (X d) (Y d) := by
  have : ∀ d : W ⧸ P.Z, ∃ x y, d ∈ P.E → P.IsPair d x y := by
    intro d
    by_cases h : d ∈ P.E
    · obtain ⟨x, y, p⟩ := P.exists_pair hF hJ h
      exact ⟨x, y, fun _ => p⟩
    · exact ⟨0, 0, fun c => absurd c h⟩
  choose X Y h using this
  exact ⟨X, Y, h⟩

include hF hJ in
/-- The case where the two forms are proportional. -/
lemma not_proportional (hm : 3 ≤ m) {A B : V →+ F4} (s : Surj2 A B) (μ : F4) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (e1 : ∀ x, P.h₁ x = A x * B x)
    (e2 : ∀ x, P.h₂ x = μ * P.h₁ x) : False := by
  have hsp : ∀ x, x ∈ P.sp ↔ A x * B x ≠ 0 := by
    intro x
    rw [P.mem_sp, e2, e1]
    refine ⟨fun h => h.elim id fun h c => h (by rw [c, mul_zero]), Or.inl⟩
  have hcard : P.sp.card * 16 = 4 ^ m * 9 := by
    have : P.sp = univ.filter fun x => A x * B x ≠ 0 := by
      ext x; rw [mem_filter]; simp only [mem_univ, true_and]; exact hsp x
    rw [this]
    exact count2 s (fun a b => a * b ≠ 0) hF.cardV (by decide)
  have hE : P.E = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro d hd
    obtain ⟨x, y, p⟩ := P.exists_pair hF hJ hd
    have key : ∀ a b : ZMod 2, ∀ μ : F4, μ ≠ 0 → μ ≠ 1 → (⟨b, 0⟩ : F4) = μ * ⟨a, 0⟩ →
        (⟨a, 0⟩ : F4) = 0 ∧ (⟨b, 0⟩ : F4) = 0 := by decide
    have h := e2 x
    rw [p.h₁x hJ, p.h₂x hJ] at h
    have h' := key _ _ μ hμ0 hμ1 h
    rcases p.nonzero hJ with c | c
    · exact c (by rw [p.h₁x hJ]; exact h'.1)
    · exact c (by rw [p.h₂x hJ]; exact h'.2)
  have h1 := P.two_sp_le hF hJ
  have h2 := P.eight_sum_Ic_le hF
  rw [hE, card_empty, mul_zero, add_zero] at h1
  have hsum : 8 * ∑ c ∈ P.nz, Ic F c = 3 * 4 ^ m := by omega
  have hmem : ∀ c ∈ P.nz, c ∈ T F := by
    intro c hc
    have each : 8 * Ic F c = 4 ^ m := by
      have a := hF.eight_Ic_le P.z₁_ne
      have b := hF.eight_Ic_le P.z₂_ne
      have d := hF.eight_Ic_le P.z₃_ne
      rw [P.sum_nz] at hsum
      rcases (P.mem_nz c).1 hc with rfl | rfl | rfl <;> omega
    by_contra hT
    have h9 := hF.nine_Ic ((P.mem_nz_iff c).1 hc).2
    rw [ite_eq_right hT, sub_zero] at h9
    have each' : (8 : ℤ) * Ic F c = 4 ^ m := by exact_mod_cast each
    have hτ := tau_sq m
    have h4 : ((-2 : ℤ) ^ m - 4) ^ 2 = 0 := by linear_combination hτ + 8 * h9 - 9 * each'
    have h5 : (-2 : ℤ) ^ m = 4 := by
      have := (pow_eq_zero_iff two_ne_zero).1 h4; omega
    have h6 := congrArg Int.natAbs h5
    rw [Int.natAbs_pow] at h6
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have h7 : (2 : ℕ) ^ m = 4 := h6
    omega
  -- the coset of `Z` itself
  set d₀ : W ⧸ P.Z := Submodule.Quotient.mk 0 with hd₀
  have hTd : Td F P.Z d₀ = P.nz := by
    ext t
    rw [mem_Td, hd₀, mk_eq_mk_iff, add_zero]
    constructor
    · rintro ⟨ht, hz⟩
      exact (P.mem_nz_iff t).2 ⟨hz, fun e => hF.zero_notMem_T (e ▸ ht)⟩
    · intro ht
      exact ⟨hmem t ht, ((P.mem_nz_iff t).1 ht).1⟩
  have hnz : P.nz.card = 3 := by
    rw [nz, card_insert_of_notMem, card_pair (P.z₃_ne_z₂).symm]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨P.z₁_ne_z₂, (P.z₃_ne_z₁).symm⟩
  have htight : ∀ d ∈ (univ : Finset (W ⧸ P.Z)),
      2 * ((Pd F P.Z d).filter fun x => x ∈ P.sp).card
      = 3 * ((Td F P.Z d).card * ((Td F P.Z d).card - 1)) + if d ∈ P.E then 6 else 0 := by
    refine (Finset.sum_eq_sum_iff_of_le fun d _ => P.coset_sp_le hF hJ d).1 ?_
    rw [← P.two_card_sp hF hJ, P.sum_bound hF, hE, card_empty]
    omega
  have h9 := htight d₀ (mem_univ _)
  rw [hE, ite_eq_right (notMem_empty _), hTd, hnz] at h9
  have hP : (Pd F P.Z d₀).card = 9 := by rw [hF.card_Pd, hTd, hnz]
  have hall : (Pd F P.Z d₀).filter (fun x => x ∈ P.sp) = Pd F P.Z d₀ :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  obtain ⟨x, hx⟩ : (Pd F P.Z d₀).Nonempty := card_pos.1 (by omega)
  have m1 := hF.rot_mem_Pd hJ P.Z P.mem hx
  have m2 := hF.rot_mem_Pd hJ P.Z P.mem m1
  have hR : ∀ y ∈ Pd F P.Z d₀, Rdiff F J y ≠ 0 := by
    intro y hy h
    rw [← hall] at hy
    have hs := (hsp y).1 (mem_filter.1 hy).2
    obtain ⟨g1, g2⟩ := (P.rdiff_zero_iff y).1 h
    have i1 : (P.h₁ y).im = 0 := g1
    have i2 : (P.h₂ y).im = 0 := g2
    have key : ∀ a μ : F4, μ ≠ 0 → μ ≠ 1 → a.im = 0 → (μ * a).im = 0 → a = 0 := by decide
    exact hs ((e1 y).symm.trans (key _ μ hμ0 hμ1 i1 (e2 y ▸ i2)))
  have val : ∀ y ∈ Pd F P.Z d₀, F y ∈ P.nz := fun y hy => hTd ▸ (hF.mem_pts.1 hy).2
  have ne12 : F (J x) ≠ F (J (J x)) := fun e => hR x hx (by rw [Rdiff, e, add_self])
  have ne20 : F (J (J x)) ≠ F x := fun e => hR _ m1 (by rw [Rdiff, hJ.cube, e, add_self])
  have ne01 : F x ≠ F (J x) := fun e => hR _ m2 (by rw [Rdiff, hJ.cube, e, add_self])
  have hset : ({F x, F (J x), F (J (J x))} : Finset W) = P.nz := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [val _ hx, val _ m1, val _ m2]
    · rw [hnz, card_insert_of_notMem, card_pair ne12]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ne01, ne20.symm⟩
  have hs : ∑ t ∈ P.nz, t = 0 := by
    unfold nz
    rw [sum_insert, sum_pair (P.z₃_ne_z₂).symm, ← add_assoc, add_self]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨P.z₁_ne_z₂, (P.z₃_ne_z₁).symm⟩
  rw [← hset, sum_insert, sum_pair ne12, ← add_assoc] at hs
  · exact hF.orbit_sum_ne hJ (hF.mem_pts.1 hx).1 hs
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne01, ne20.symm⟩

include hF hJ in
/-- The case of a common factor. -/
lemma not_common {A B C : V →+ F4} (hA : IsLin J A) (hB : IsLin J B) (hC : IsLin J C)
    (s : Surj3 A B C ∨
      (Surj2 A B ∧ ∃ α β : F4, α ≠ 0 ∧ β ≠ 0 ∧ ∀ x, C x = α * A x + β * B x))
    (e1 : ∀ x, P.h₁ x = A x * B x) (e2 : ∀ x, P.h₂ x = A x * C x) : False := by
  have hsp : ∀ x, x ∈ P.sp ↔ A x ≠ 0 ∧ (B x ≠ 0 ∨ C x ≠ 0) := by
    intro x
    rw [P.mem_sp, e1, e2, mul_ne_zero_iff, mul_ne_zero_iff]; tauto
  obtain ⟨X, Y, hp⟩ := P.choose_pairs hF hJ
  let K : Finset V := (univ.filter fun v => A v = 0 ∧ B v = 0 ∧ C v = 0).erase 0
  have hmem : ∀ d ∈ P.E, X d + Y d ∈ K := by
    intro d hd
    have p := hp d hd
    set x := X d
    set y := Y d
    have nz := p.nonzero hJ
    have ax : A x ≠ 0 := by
      intro h
      rcases nz with c | c
      · exact c (by rw [e1, h, zero_mul])
      · exact c (by rw [e2, h, zero_mul])
    have h1 : A x * B x = A y * B y := by rw [← e1, ← e1, p.h₁y hJ]
    have h2 : A x * C x = A y * C y := by rw [← e2, ← e2, p.h₂y hJ]
    have ay : A y ≠ 0 := by
      intro h
      rcases nz with c | c
      · exact c (by rw [e1, h1, h, zero_mul])
      · exact c (by rw [e2, h2, h, zero_mul])
    have asplit : ∀ z ∈ P.sp, A z ≠ 0 := fun z hz => ((hsp z).1 hz).1
    obtain ⟨s1, s2⟩ := p.split hF hJ
    have a1 := asplit _ s1
    have a2 := asplit _ s2
    rw [_root_.map_add, hA] at a1
    rw [_root_.map_add, hA, hA] at a2
    have key : ∀ a b : F4, a ≠ 0 → b ≠ 0 → a + w * b ≠ 0 → a + w * (w * b) ≠ 0 → a = b := by
      decide
    have aeq := key _ _ ax ay a1 a2
    have beq : B x = B y := mul_left_cancel₀ ax (by rw [h1, aeq])
    have ceq : C x = C y := mul_left_cancel₀ ax (by rw [h2, aeq])
    refine mem_erase.2 ⟨fun h => p.ne (by rw [add_eq_zero_iff_eq'.1 h]),
      mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩⟩
    · rw [_root_.map_add, aeq, F4.add_self]
    · rw [_root_.map_add, beq, F4.add_self]
    · rw [_root_.map_add, ceq, F4.add_self]
  have hN : P.E.card ≤ K.card := by
    refine P.card_le_kernel hF hJ P.E X Y hp K (fun u hu => ?_) hmem
    obtain ⟨h0, hu⟩ := mem_erase.1 hu
    obtain ⟨-, a, b, c⟩ := mem_filter.1 hu
    refine mem_erase.2 ⟨mt (hJ.eq_zero_iff u).1 h0, mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩⟩
    · rw [hA, a, mul_zero]
    · rw [hB, b, mul_zero]
    · rw [hC, c, mul_zero]
  have hK : K.card + 1 = (univ.filter fun v => A v = 0 ∧ B v = 0 ∧ C v = 0).card :=
    card_erase_add_one (by simp)
  have h1 := P.two_sp_le hF hJ
  have h2 := P.eight_sum_Ic_le hF
  have hQ : 0 < 4 ^ m := by positivity
  rcases s with s | ⟨s, α, β, hα, hβ, hC'⟩
  · have c1 : P.sp.card * 64 = 4 ^ m * 45 := by
      have : P.sp = univ.filter fun x => A x ≠ 0 ∧ (B x ≠ 0 ∨ C x ≠ 0) := by
        ext x; rw [mem_filter]; simp only [mem_univ, true_and]; exact hsp x
      rw [this]
      exact count3 s (fun a b c => a ≠ 0 ∧ (b ≠ 0 ∨ c ≠ 0)) hF.cardV (by decide)
    have c2 : (univ.filter fun v => A v = 0 ∧ B v = 0 ∧ C v = 0).card * 64 = 4 ^ m * 1 :=
      count3 s (fun a b c => a = 0 ∧ b = 0 ∧ c = 0) hF.cardV (by decide)
    omega
  · have c1 : P.sp.card * 16 = 4 ^ m * 12 := by
      have : P.sp = univ.filter fun x => A x ≠ 0 ∧ (B x ≠ 0 ∨ α * A x + β * B x ≠ 0) := by
        ext x; rw [mem_filter]; simp only [mem_univ, true_and]; rw [hsp, hC']
      rw [this]
      have key : ∀ α β : F4, α ≠ 0 → β ≠ 0 → (univ.filter fun p : F4 × F4 => p.1 ≠ 0 ∧
          (p.2 ≠ 0 ∨ α * p.1 + β * p.2 ≠ 0)).card = 12 := by decide
      exact count2 s (fun a b => a ≠ 0 ∧ (b ≠ 0 ∨ α * a + β * b ≠ 0)) hF.cardV (key α β hα hβ)
    have c2 : (univ.filter fun v => A v = 0 ∧ B v = 0 ∧ C v = 0).card * 16 = 4 ^ m * 1 := by
      have : (univ.filter fun v => A v = 0 ∧ B v = 0 ∧ C v = 0)
          = univ.filter fun x => A x = 0 ∧ B x = 0 := by
        refine filter_congr fun x _ => ?_
        constructor
        · exact fun h => ⟨h.1, h.2.1⟩
        · rintro ⟨a, b⟩
          exact ⟨a, b, by rw [hC', a, b, mul_zero, mul_zero, add_zero]⟩
      rw [this]
      exact count2 s (fun a b => a = 0 ∧ b = 0) hF.cardV (by decide)
    omega

end Plane

end Conjectures.QuadraticTriplicate
