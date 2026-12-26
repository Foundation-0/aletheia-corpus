import Conjectures.QuadraticTriplicate.Three

/-!
# The change space is never two-dimensional when `m ≥ 3`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Conjectures.QuadraticTriplicate

open Finset F4

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

lemma nonempty_plane {F : V → W} {J : V →+ V} (hJ : Rot J)
    (h4 : Nat.card (changeSpace F J) = 4) :
    ∃ P : Plane F J, P.Z = changeSpace F J := by
  set Z := changeSpace F J with hZ
  have hfin : (Z : Set W).Finite := Set.toFinite _
  set S := hfin.toFinset with hS
  have hScard : S.card = 4 := by
    rw [← h4, hS, ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    rfl
  have memS : ∀ c, c ∈ S ↔ c ∈ Z := fun c => by simp [hS]
  obtain ⟨z₁, h1, h10⟩ : ∃ z ∈ S, z ∉ ({0} : Finset W) :=
    exists_mem_notMem_of_card_lt_card (by rw [hScard, card_singleton]; norm_num)
  rw [mem_singleton] at h10
  obtain ⟨z₂, h2, h20⟩ : ∃ z ∈ S, z ∉ ({0, z₁} : Finset W) :=
    exists_mem_notMem_of_card_lt_card (by
      rw [hScard, card_pair (Ne.symm h10)]; norm_num)
  rw [mem_insert, mem_singleton, not_or] at h20
  obtain ⟨h20, h21⟩ := h20
  have sep : ∀ a b : W, a ≠ 0 → a ≠ b → ∃ φ : W →+ ZMod 2, φ a = 1 ∧ φ b = 0 := by
    intro a b a0 ab
    have : a ∉ Submodule.span (ZMod 2) {b} := by
      intro h
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
      rcases zmod2_cases r with rfl | rfl
      · rw [zero_smul] at hr; exact a0 hr.symm
      · rw [one_smul] at hr; exact ab hr.symm
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem this inferInstance
    refine ⟨f.toAddMonoidHom, zmod2_ne_zero hf, ?_⟩
    have : f b ∈ (Submodule.span (ZMod 2) {b}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self b)
    rw [hmap] at this
    simpa using this
  obtain ⟨φ₁, p11, p12⟩ := sep z₁ z₂ h10 (Ne.symm h21)
  obtain ⟨φ₂, p22, p21⟩ := sep z₂ z₁ h20 h21
  have z3 : z₁ + z₂ ∈ Z := add_mem ((memS _).1 h1) ((memS _).1 h2)
  have hset : ({0, z₁, z₂, z₁ + z₂} : Finset W) = S := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      exacts [(memS _).2 (zero_mem _), h1, h2, (memS _).2 z3]
    · have a : z₁ + z₂ ≠ 0 := fun h => h21 (add_eq_zero_iff_eq'.1 h).symm
      have b : z₁ + z₂ ≠ z₁ := fun h => h20 (by
        have := congrArg (z₁ + ·) h
        simpa [← add_assoc, add_self] using this)
      have c : z₁ + z₂ ≠ z₂ := fun h => h10 (by
        have := congrArg (· + z₂) h
        simpa [add_assoc, add_self] using this)
      rw [hScard, card_insert_of_notMem, card_insert_of_notMem, card_pair c.symm]
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨Ne.symm h21, b.symm⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨Ne.symm h10, Ne.symm h20, a.symm⟩
  refine ⟨⟨Z, Rdiff_mem hJ, z₁, z₂, φ₁, φ₂, fun c => ?_, p11, p12, p21, p22⟩, rfl⟩
  rw [← memS, ← hset]
  simp

lemma pol_mul (A B : V →+ F4) (z y : V) :
    pol (fun x => A x * B x) z y = A z * B y + B z * A y := by
  unfold pol
  simp only [_root_.map_add]
  linear_combination (A z * B z + A y * B y) * (CharTwo.two_eq_zero (R := F4))

private lemma count_ne_six : ∀ c₁ c₂ d₁ d₂ : F4, c₁ ≠ 0 → c₂ ≠ 0 → d₁ ≠ 0 → d₂ ≠ 0 →
    c₁ * d₂ ≠ c₂ * d₁ →
    (univ.filter fun q : F4 × F4 =>
      (q.1 * q.2 + (c₁ * q.1 + c₂ * q.2) * (d₁ * q.1 + d₂ * q.2)).im ≠ 0).card ≠ 6 := by
  decide

namespace Plane

variable {F : V → W} {J : V →+ V} (P : Plane F J) {m : ℕ} (hF : Triplicate F m) (hJ : Rot J)

include hF hJ in
/-- Equality in the weight bound forces every coset to have at most two values. -/
lemma card_Td_le_two (φ : W →+ ZMod 2) (c'' : W) (hker : ∀ c ∈ P.Z, φ c = 0 → c = 0 ∨ c = c'')
    (S : Finset W) (hS : ∀ c, c ∈ S ↔ c ∈ P.Z ∧ φ c ≠ 0)
    (heq : wt (fun x => φ (Rdiff F J x)) = 2 * ∑ c ∈ S, Ic F c) (d : W ⧸ P.Z) :
    (Td F P.Z d).card ≤ 2 := by
  have tight : ((Pd F P.Z d).filter fun x => φ (Rdiff F J x) ≠ 0).card
      = 2 * Triplicate.sep F P.Z φ d := by
    have h := (Finset.sum_eq_sum_iff_of_le (s := univ)
      (fun d _ => hF.coset_wt_sep hJ P.Z P.mem φ d)).1 (by
        rw [← hF.wt_eq_sum_cosets hJ P.Z P.mem φ, heq, ← Finset.mul_sum,
          hF.sum_Ic_sep P.Z φ S hS])
    exact h d (mem_univ _)
  have half : ∀ (A : Finset W), A ⊆ Td F P.Z d → (∀ t ∈ A, ∀ t' ∈ A, φ t = φ t') →
      A.card ≤ 2 := by
    intro A hA hφ
    rcases A.eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
    · simp [h]
    have : A ⊆ {t₀, t₀ + c''} := by
      intro t ht
      have z : t₀ + t ∈ P.Z := by
        rw [← mk_eq_mk_iff, ((mem_Td F P.Z d _).1 (hA ht₀)).2,
          ((mem_Td F P.Z d _).1 (hA ht)).2]
      rcases hker _ z (by rw [_root_.map_add, hφ t₀ ht₀ t ht]; exact CharTwo.add_self_eq_zero _)
        with h | h
      · rw [mem_insert]; exact Or.inl (add_eq_zero_iff_eq'.1 h).symm
      · rw [mem_insert, mem_singleton]; right
        rw [← h, ← add_assoc, add_self, zero_add]
    exact le_trans (card_le_card this) card_le_two
  have h0 := half ((Td F P.Z d).filter fun t => φ t = 0) (filter_subset _ _)
    (fun t ht t' ht' => by rw [(mem_filter.1 ht).2, (mem_filter.1 ht').2])
  have h1 := half ((Td F P.Z d).filter fun t => φ t ≠ 0) (filter_subset _ _)
    (fun t ht t' ht' => by
      rw [zmod2_ne_zero (mem_filter.1 ht).2, zmod2_ne_zero (mem_filter.1 ht').2])
  have hsum := Finset.card_filter_add_card_filter_not (s := Td F P.Z d) (fun t => φ t = 0)
  have hle := hF.coset_wt_le hJ P.Z P.mem φ d
  rw [tight, Triplicate.sep_eq P.Z φ d] at hle
  by_contra hc
  set a := ((Td F P.Z d).filter fun t => φ t = 0).card
  set b := ((Td F P.Z d).filter fun t => φ t ≠ 0).card
  have hab : a + b = (Td F P.Z d).card := hsum
  have : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by omega
  rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at hle <;> omega

include hF in
/-- With at most two values per coset the pair counts are bounded by the number of values. -/
lemma sum_Ic_le_card_T (h2 : ∀ d, (Td F P.Z d).card ≤ 2) :
    ∑ c ∈ P.nz, Ic F c ≤ (T F).card := by
  have : (T F).card = ∑ d : W ⧸ P.Z, (Td F P.Z d).card := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (univ : Finset (W ⧸ P.Z)))
      (f := fun t => Submodule.Quotient.mk t) (fun _ _ => mem_univ _)]
    exact Finset.sum_congr rfl fun d _ => congrArg card (by ext t; simp [mem_Td])
  rw [P.sum_Ic_nz hF, this]
  refine Finset.sum_le_sum fun d _ => ?_
  have h := h2 d
  have : (Td F P.Z d).card - 1 ≤ 1 := by omega
  exact le_trans (Nat.mul_le_mul_left _ this) (by omega)

include hF in
lemma nine_bounds (hm : 3 ≤ m) {c : W} (hc : c ≠ 0) :
    9 * (Ic F c : ℤ) + 8 ≤ 4 ^ m + 2 * 2 ^ m := by
  have h := hF.nine_Ic hc
  have habs : ((-2 : ℤ) ^ m = 2 ^ m) ∨ ((-2 : ℤ) ^ m = -2 ^ m) := by
    rcases Nat.even_or_odd m with e | e
    · left; rw [e.neg_pow]
    · right; rw [e.neg_pow]
  have h8 : (8 : ℤ) ≤ 2 ^ m := by
    have : (2 : ℤ) ^ 3 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
    simpa using this
  split_ifs at h <;> rcases habs with e | e <;> rw [e] at h <;> omega

include hF hJ in
/-- Each nonzero component has minimal weight, apart from one possibility when `m = 4`. -/
lemma comp_wt (hm : 3 ≤ m) (hZ : P.Z = changeSpace F J) (φ : W →+ ZMod 2) {c c' c'' : W}
    (hnz : P.nz = {c, c', c''}) (h1 : c ≠ c') (h2 : c ≠ c'') (h3 : c' ≠ c'')
    (p1 : φ c ≠ 0) (p2 : φ c' ≠ 0) (p3 : φ c'' = 0) :
    8 * wt (fun x => φ (Rdiff F J x)) = 3 * 4 ^ m ∨
      (m = 4 ∧ wt (fun x => φ (Rdiff F J x)) = 120 ∧ ∀ d, (Td F P.Z d).card ≤ 2) := by
  have memnz : ∀ x, x ∈ P.nz ↔ x = c ∨ x = c' ∨ x = c'' := fun x => by rw [hnz]; simp
  have z1 := ((P.mem_nz_iff c).1 ((memnz c).2 (Or.inl rfl)))
  have z2 := ((P.mem_nz_iff c').1 ((memnz c').2 (Or.inr (Or.inl rfl))))
  have z3 := ((P.mem_nz_iff c'').1 ((memnz c'').2 (Or.inr (Or.inr rfl))))
  have hS : ∀ x, x ∈ ({c, c'} : Finset W) ↔ x ∈ P.Z ∧ φ x ≠ 0 := by
    intro x
    rw [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨z1.1, p1⟩, ⟨z2.1, p2⟩]
    · rintro ⟨hx, hφ⟩
      have x0 : x ≠ 0 := fun e => hφ (by rw [e, _root_.map_zero])
      rcases (memnz x).1 ((P.mem_nz_iff x).2 ⟨hx, x0⟩) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd p3 (h ▸ hφ)
  have hker : ∀ x ∈ P.Z, φ x = 0 → x = 0 ∨ x = c'' := by
    intro x hx hφ
    by_cases x0 : x = 0
    · exact Or.inl x0
    rcases (memnz x).1 ((P.mem_nz_iff x).2 ⟨hx, x0⟩) with h | h | h
    · exact absurd (h ▸ hφ) p1
    · exact absurd (h ▸ hφ) p2
    · exact Or.inr h
  have hg := hF.quad_rdiff hJ φ
  have hne : ∃ x, φ (Rdiff F J x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : changeSpace F J ≤ LinearMap.ker (φ.toZModLinearMap 2) := by
      rw [changeSpace_eq hJ, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact hcon x
    exact p1 (this (hZ ▸ z1.1))
  have hle := hF.wt_le hJ P.Z P.mem φ _ hS
  rw [sum_pair h1] at hle
  by_cases h38 : 8 * wt (fun x => φ (Rdiff F J x)) = 3 * 4 ^ m
  · exact Or.inl h38
  right
  have hgap := hg.wt_gap hJ hF.cardV hne h38
  have b1 := nine_bounds hF hm z1.2
  have b2 := nine_bounds hF hm z2.2
  have e1 := hF.eight_Ic_le z1.2
  have e2 := hF.eight_Ic_le z2.2
  have lower : ∀ x : W, x ≠ 0 → (9 * (Ic F x : ℤ) = 4 ^ m + (-2) ^ m - 2 ∨
      9 * (Ic F x : ℤ) = 4 ^ m - 2 * (-2) ^ m - 8) := by
    intro x hx
    have h := hF.nine_Ic hx
    split_ifs at h
    · right; omega
    · left; omega
  have big : ∑ x ∈ P.nz, Ic F x = Ic F c + Ic F c' + Ic F c'' := by
    rw [hnz, sum_insert, sum_pair h3, add_assoc]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h1, h2⟩
  have tight : wt (fun x => φ (Rdiff F J x)) = 2 * (Ic F c + Ic F c') →
      ∀ d, (Td F P.Z d).card ≤ 2 := fun h d =>
    P.card_Td_le_two hF hJ φ c'' hker _ hS (by rw [sum_pair h1]; exact h) d
  have hT := hF.card_T
  rcases (show m = 3 ∨ m = 4 ∨ m = 5 ∨ 6 ≤ m by omega) with rfl | rfl | rfl | h6
  · exfalso
    have w24 : wt (fun x => φ (Rdiff F J x)) = 32 := by
      have hsum := sum_sg_eq_wt (fun x => φ (Rdiff F J x))
      rw [hF.cardV] at hsum
      rcases hg.sum_cases hJ hF.cardV hne with h | ⟨j, hj, hr, -, h⟩
      · rw [h] at hsum
        omega
      have hj1 : j = 1 := by
        by_contra hj1
        have h16 : 16 ^ 2 ≤ 16 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hr0 : (radg fun x => φ (Rdiff F J x)).card ≠ 0 := fun e => by
          rw [e, zero_mul] at hr
          exact absurd hr (by norm_num)
        have h' := Nat.le_mul_of_pos_left (16 ^ j) (Nat.pos_of_ne_zero hr0)
        rw [hr] at h'
        omega
      subst hj1
      rw [pow_one] at h
      norm_num at h hsum
      omega
    have i1 : Ic F c = 8 ∧ Ic F c' = 8 := by omega
    have i3 : 6 ≤ Ic F c'' := by
      rcases lower c'' z3.2 with h | h <;> norm_num at h <;> omega
    have := P.sum_Ic_le_card_T hF (tight (by omega))
    rw [big] at this
    omega
  · have i1 : Ic F c ≤ 30 := by
      rcases lower c z1.2 with h | h <;> norm_num at h <;> omega
    have i2 : Ic F c' ≤ 30 := by
      rcases lower c' z2.2 with h | h <;> norm_num at h <;> omega
    have w120 : wt (fun x => φ (Rdiff F J x)) = 120 := by omega
    exact ⟨rfl, w120, tight (by omega)⟩
  · exfalso
    have i1 : Ic F c ≤ 120 := by
      rcases lower c z1.2 with h | h <;> norm_num at h <;> omega
    have i2 : Ic F c' ≤ 120 := by
      rcases lower c' z2.2 with h | h <;> norm_num at h <;> omega
    have i3 : 110 ≤ Ic F c'' := by
      rcases lower c'' z3.2 with h | h <;> norm_num at h <;> omega
    have := P.sum_Ic_le_card_T hF (tight (by omega))
    rw [big] at this
    omega
  · exfalso
    have hgap' : (15 : ℤ) * 4 ^ m ≤ 32 * (wt fun x => φ (Rdiff F J x)) := by exact_mod_cast hgap
    have hle' : ((wt fun x => φ (Rdiff F J x) : ℕ) : ℤ) ≤ 2 * ((Ic F c : ℤ) + Ic F c') := by
      exact_mod_cast hle
    have q : (64 : ℤ) ≤ 2 ^ m := by
      have : (2 : ℤ) ^ 6 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h6
      simpa using this
    have sq : (4 : ℤ) ^ m = 2 ^ m * 2 ^ m := by
      rw [← mul_pow]; norm_num
    have : (7 : ℤ) * 4 ^ m ≤ 256 * 2 ^ m := by omega
    rw [sq] at this
    have : (64 : ℤ) * 2 ^ m ≤ 2 ^ m * 2 ^ m :=
      mul_le_mul_of_nonneg_right q (by positivity)
    omega

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
include hF hJ in
/-- The case `m = 4` with a component of weight `120`. -/
lemma not_m4 (hm : m = 4) (h2 : ∀ d, (Td F P.Z d).card ≤ 2)
    (w1 : wt P.g₁ = 96 ∨ wt P.g₁ = 120) (w2 : wt P.g₂ = 96 ∨ wt P.g₂ = 120)
    (w3 : wt (fun x => P.g₁ x + P.g₂ x) = 96 ∨ wt (fun x => P.g₁ x + P.g₂ x) = 120)
    (some120 : wt P.g₁ = 120 ∨ wt P.g₂ = 120 ∨ wt (fun x => P.g₁ x + P.g₂ x) = 120) :
    False := by
  subst hm
  have q1 : IsJQuad J P.g₁ := hF.quad_rdiff hJ P.φ₁
  have q2 : IsJQuad J P.g₂ := hF.quad_rdiff hJ P.φ₂
  set k : V → ZMod 2 := fun x => P.g₁ x + P.g₂ (J (J x)) with hk
  have hkq : IsJQuad J k := by
    have pk : ∀ x y, polar k x y = polar P.g₁ x y + polar P.g₂ (J (J x)) (J (J y)) := by
      intro x y
      simp only [polar, hk, _root_.map_add]
      abel
    refine ⟨fun x y z => ?_, fun x => ?_⟩
    · rw [pk, pk, pk, q1.quad, _root_.map_add J, _root_.map_add J, q2.quad]
      abel
    · have a := q1.line x
      have b := q2.line x
      simp only [hk, hJ.cube]
      have key : ∀ a b c d e f : ZMod 2, a + b + c = 0 → d + e + f = 0 →
          a + f + (b + d) + (c + e) = 0 := by decide
      exact key _ _ _ _ _ _ a b
  have rline : ∀ x : V, ∀ i j : Fin 3,
      Rdiff F J (J^[i.val] x) ≠ 0 → Rdiff F J (J^[j.val] x) ≠ 0 →
      Rdiff F J (J^[i.val] x) = Rdiff F J (J^[j.val] x) := by
    intro x
    by_cases x0 : x = 0
    · intro i j h
      exfalso
      apply h
      subst x0
      rw [iterate_map_zero]
      simp [Rdiff, hF.F_zero]
    set d : W ⧸ P.Z := Submodule.Quotient.mk (F x)
    have m0 : x ∈ Pd F P.Z d :=
      hF.mem_pts.2 ⟨x0, (mem_Td F P.Z d _).2 ⟨hF.map_mem_T x0, rfl⟩⟩
    have m1 := hF.rot_mem_Pd hJ P.Z P.mem m0
    have m2 := hF.rot_mem_Pd hJ P.Z P.mem m1
    have two : F x = F (J x) ∨ F (J x) = F (J (J x)) ∨ F (J (J x)) = F x := by
      by_contra hc
      rw [not_or, not_or] at hc
      have : ({F x, F (J x), F (J (J x))} : Finset W) ⊆ Td F P.Z d := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [(hF.mem_pts.1 m0).2, (hF.mem_pts.1 m1).2, (hF.mem_pts.1 m2).2]
      have := card_le_card this
      rw [card_insert_of_notMem, card_pair hc.2.1] at this
      · exact absurd (le_trans this (h2 d)) (by norm_num)
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hc.1, Ne.symm hc.2.2⟩
    have r0 : Rdiff F J x = F (J x) + F (J (J x)) := rfl
    have r1 : Rdiff F J (J x) = F (J (J x)) + F x := by rw [Rdiff, hJ.cube]
    have r2 : Rdiff F J (J (J x)) = F x + F (J x) := by rw [Rdiff, hJ.cube]
    have key : ∀ a b c : W, a = b ∨ b = c ∨ c = a → ∀ i j : Fin 3,
        ![b + c, c + a, a + b] i ≠ 0 → ![b + c, c + a, a + b] j ≠ 0 →
        ![b + c, c + a, a + b] i = ![b + c, c + a, a + b] j := by
      intro a b c h i j hi hj
      rcases h with rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;>
        simp [add_self, add_comm] at hi hj ⊢
    intro i j
    have e : ∀ i : Fin 3, Rdiff F J (J^[i.val] x)
        = ![F (J x) + F (J (J x)), F (J (J x)) + F x, F x + F (J x)] i := by
      intro i
      fin_cases i
      exacts [r0, r1, r2]
    rw [e, e]
    exact key _ _ _ two i j
  let ind : ZMod 2 → ℕ := fun a => if a ≠ 0 then 1 else 0
  have pointwise : ∀ x,
      (ind (P.g₁ x) + ind (P.g₁ (J x)) + ind (P.g₁ (J (J x))))
      + (ind (P.g₂ x) + ind (P.g₂ (J x)) + ind (P.g₂ (J (J x))))
      + (ind (P.g₁ x + P.g₂ x) + ind (P.g₁ (J x) + P.g₂ (J x))
          + ind (P.g₁ (J (J x)) + P.g₂ (J (J x))))
      = 2 * (ind (k x) + ind (k (J x)) + ind (k (J (J x)))) := by
    intro x
    have eqv : ∀ i j : Fin 3,
        ¬(P.g₁ (J^[i.val] x) = 0 ∧ P.g₂ (J^[i.val] x) = 0) →
        ¬(P.g₁ (J^[j.val] x) = 0 ∧ P.g₂ (J^[j.val] x) = 0) →
        P.g₁ (J^[i.val] x) = P.g₁ (J^[j.val] x) ∧ P.g₂ (J^[i.val] x) = P.g₂ (J^[j.val] x) := by
      intro i j hi hj
      have := rline x i j (mt (P.rdiff_zero_iff _).1 hi) (mt (P.rdiff_zero_iff _).1 hj)
      exact ⟨congrArg P.φ₁ this, congrArg P.φ₂ this⟩
    have e01 := eqv 0 1
    have e02 := eqv 0 2
    have e12 := eqv 1 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Function.iterate_succ_apply,
      Function.iterate_zero_apply] at e01 e02 e12
    have a := q1.line x
    have b := q2.line x
    have key : ∀ a₀ a₁ a₂ b₀ b₁ b₂ : ZMod 2, a₀ + a₁ + a₂ = 0 → b₀ + b₁ + b₂ = 0 →
        (¬(a₀ = 0 ∧ b₀ = 0) → ¬(a₁ = 0 ∧ b₁ = 0) → a₀ = a₁ ∧ b₀ = b₁) →
        (¬(a₀ = 0 ∧ b₀ = 0) → ¬(a₂ = 0 ∧ b₂ = 0) → a₀ = a₂ ∧ b₀ = b₂) →
        (¬(a₁ = 0 ∧ b₁ = 0) → ¬(a₂ = 0 ∧ b₂ = 0) → a₁ = a₂ ∧ b₁ = b₂) →
        (ind a₀ + ind a₁ + ind a₂) + (ind b₀ + ind b₁ + ind b₂)
          + (ind (a₀ + b₀) + ind (a₁ + b₁) + ind (a₂ + b₂))
          = 2 * (ind (a₀ + b₂) + ind (a₁ + b₀) + ind (a₂ + b₁)) := by
      simp only [ind]
      intro a₀ a₁ a₂ b₀ b₁ b₂
      revert a₀ a₁ a₂ b₀ b₁ b₂
      decide +kernel
    have k0 : k x = P.g₁ x + P.g₂ (J (J x)) := rfl
    have k1 : k (J x) = P.g₁ (J x) + P.g₂ x := by simp only [hk, hJ.cube]
    have k2 : k (J (J x)) = P.g₁ (J (J x)) + P.g₂ (J x) := by simp only [hk, hJ.cube]
    rw [k0, k1, k2]
    exact key _ _ _ _ _ _ a b e01 e02 e12
  have hsum : ∀ f : V → ZMod 2, ∑ x, (ind (f x) + ind (f (J x)) + ind (f (J (J x))))
      = 3 * wt f := by
    intro f
    have e : ∀ g : V → ℕ, ∑ x, g (J x) = ∑ x, g x := fun g =>
      Fintype.sum_bijective J ⟨hJ.injective, Finite.injective_iff_surjective.1 hJ.injective⟩ _ _
        (fun _ => rfl)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e (fun x => ind (f (J x))),
      e (fun x => ind (f x))]
    have : wt f = ∑ x, ind (f x) := by rw [wt, Finset.card_filter]
    omega
  have total := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => pointwise x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum P.g₁, hsum P.g₂,
    hsum (fun x => P.g₁ x + P.g₂ x), hsum k] at total
  have rel : wt P.g₁ + wt P.g₂ + wt (fun x => P.g₁ x + P.g₂ x) = 2 * wt k := by omega
  have kne : ∃ x, k x ≠ 0 := by
    by_contra hc
    push Not at hc
    have : wt k = 0 := by simp [wt, hc]
    omega
  have hV := hF.cardV
  have hs := sum_sg_eq_wt k
  rw [hV] at hs
  rcases hkq.sum_cases hJ hV kne with h | ⟨j, hj, hr, -, h⟩
  · rw [h] at hs
    norm_num at hs
    omega
  have hj2 : j ≤ 2 := by
    by_contra hc
    have h16 : 16 ^ 3 ≤ 16 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr0 : (radg k).card ≠ 0 := fun e => by
      rw [e, zero_mul] at hr
      exact absurd hr (by norm_num)
    have h' := Nat.le_mul_of_pos_left (16 ^ j) (Nat.pos_of_ne_zero hr0)
    rw [hr] at h'
    omega
  have : j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl <;> norm_num at h hs <;> omega

include hF hJ in
/-- All three components having minimal weight is impossible. -/
lemma not_all_min (hm : 3 ≤ m) (w1 : 8 * wt P.g₁ = 3 * 4 ^ m) (w2 : 8 * wt P.g₂ = 3 * 4 ^ m)
    (w3 : 8 * wt (fun x => P.g₁ x + P.g₂ x) = 3 * 4 ^ m) : False := by
  have q1 : IsJQuad J P.g₁ := hF.quad_rdiff hJ P.φ₁
  have q2 : IsJQuad J P.g₂ := hF.quad_rdiff hJ P.φ₂
  have q3 : IsJQuad J (fun x => P.g₁ x + P.g₂ x) := hF.quad_rdiff hJ (P.φ₁ + P.φ₂)
  have hV := hF.cardV
  have hQ : 0 < 4 ^ m := by positivity
  obtain ⟨A, B, hA, hB, sAB, f1⟩ := q1.factor hJ hV w1
  obtain ⟨C, D, hC, hD, sCD, f2⟩ := q2.factor hJ hV w2
  have e1 : ∀ x, P.h₁ x = A x * B x := f1
  have e2 : ∀ x, P.h₂ x = C x * D x := f2
  obtain ⟨hrad, hzero⟩ := q3.min_wt hJ hV w3
  set g₃ : V → ZMod 2 := fun x => P.g₁ x + P.g₂ x with hg3
  have h3val : ∀ x, formOf J g₃ x = A x * B x + C x * D x := by
    intro x
    rw [← e1, ← e2]; rfl
  have h3pol : ∀ z y, pol (formOf J g₃) z y
      = (A z * B y + B z * A y) + (C z * D y + D z * C y) := by
    intro z y
    have : formOf J g₃ = fun x => A x * B x + C x * D x := funext h3val
    rw [this, ← pol_mul, ← pol_mul]
    unfold pol; ring
  have inrad : ∀ z, (∀ y, pol (formOf J g₃) z y = 0) → z ∈ radg g₃ := by
    intro z h
    rw [← q3.radM_eq hJ]
    exact mem_filter.2 ⟨mem_univ _, fun y _ => h y⟩
  -- two independent forms in common
  have shared : ∀ (A' B' C' : V →+ F4), IsLin J A' → IsLin J B' → IsLin J C' → Surj2 A' B' →
      Surj2 A' C' → (∀ x, P.h₁ x = A' x * B' x) → (∀ x, P.h₂ x = A' x * C' x) → False := by
    intro A' B' C' hA' hB' hC' s s' f f'
    by_cases hμ : ∃ μ : F4, ∀ x, C' x = μ * B' x
    · obtain ⟨μ, hμ⟩ := hμ
      have prop : ∀ x, P.h₂ x = μ * P.h₁ x := fun x => by rw [f', f, hμ]; ring
      have μ0 : μ ≠ 0 := by
        rintro rfl
        obtain ⟨x, -, hx⟩ := s'.get 0 1
        rw [hμ, zero_mul] at hx
        exact zero_ne_one hx
      have μ1 : μ ≠ 1 := by
        rintro rfl
        have : ∀ x, g₃ x = 0 := by
          intro x
          have h := congrArg F4.im (prop x)
          rw [one_mul] at h
          change P.g₂ x = P.g₁ x at h
          rw [hg3]; dsimp only; rw [h]; exact CharTwo.add_self_eq_zero _
        have : wt g₃ = 0 := by simp [wt, this]
        omega
      exact P.not_proportional hF hJ hm s μ μ0 μ1 f prop
    · by_cases s3 : Surj3 A' B' C'
      · exact P.not_common hF hJ hA' hB' hC' (Or.inl s3) f f'
      obtain ⟨α, β, h⟩ := span2 hA' hB' hC' s s3
      have α0 : α ≠ 0 := fun e => hμ ⟨β, fun x => by rw [h, e, zero_mul, zero_add]⟩
      have β0 : β ≠ 0 := by
        intro e
        obtain ⟨x, hx, hx'⟩ := s'.get 0 1
        rw [h, hx, e, zero_mul, mul_zero, add_zero] at hx'
        exact zero_ne_one hx'
      exact P.not_common hF hJ hA' hB' hC' (Or.inr ⟨s, α, β, α0, β0, h⟩) f f'
  by_cases hprop : ∃ l : F4, l ≠ 0 ∧ ((∀ x, C x = l * A x) ∨ (∀ x, C x = l * B x) ∨
      (∀ x, D x = l * A x) ∨ (∀ x, D x = l * B x))
  · obtain ⟨l, hl, h | h | h | h⟩ := hprop
    · have s : Surj2 A D := Surj2.of_sc_left hl (by
        have : C = sc l A := AddMonoidHom.ext h
        rwa [this] at sCD)
      exact shared A B (sc l D) hA hB (hD.sc l) sAB (s.sc_right hl) e1
        (fun x => by rw [e2, h, sc_apply]; ring)
    · have s : Surj2 B D := Surj2.of_sc_left hl (by
        have : C = sc l B := AddMonoidHom.ext h
        rwa [this] at sCD)
      exact shared B A (sc l D) hB hA (hD.sc l) sAB.swap (s.sc_right hl)
        (fun x => by rw [e1, mul_comm]) (fun x => by rw [e2, h, sc_apply]; ring)
    · have s : Surj2 A C := Surj2.of_sc_left hl (by
        have : D = sc l A := AddMonoidHom.ext h
        rw [this] at sCD
        exact sCD.swap)
      exact shared A B (sc l C) hA hB (hC.sc l) sAB (s.sc_right hl) e1
        (fun x => by rw [e2, h, sc_apply]; ring)
    · have s : Surj2 B C := Surj2.of_sc_left hl (by
        have : D = sc l B := AddMonoidHom.ext h
        rw [this] at sCD
        exact sCD.swap)
      exact shared B A (sc l C) hB hA (hC.sc l) sAB.swap (s.sc_right hl)
        (fun x => by rw [e1, mul_comm]) (fun x => by rw [e2, h, sc_apply]; ring)
  have np : ∀ (l : F4) (X Y : V →+ F4), (X = C ∨ X = D) → (Y = A ∨ Y = B) →
      (∀ x, X x = l * Y x) → l = 0 := by
    intro l X Y hX hY h
    by_contra hl
    apply hprop
    refine ⟨l, hl, ?_⟩
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  have Cne : ∀ x : F4, ∀ X : V →+ F4, (X = C ∨ X = D) → ¬ (∀ y, X y = 0) := by
    intro _ X hX h
    rcases hX with rfl | rfl
    · obtain ⟨y, hy, -⟩ := sCD.get 1 0
      rw [h] at hy
      exact zero_ne_one hy
    · obtain ⟨y, -, hy⟩ := sCD.get 0 1
      rw [h] at hy
      exact zero_ne_one hy
  -- a third independent form among `C`, `D`
  have third : ∀ (C' D' : V →+ F4), ((C' = C ∧ D' = D) ∨ (C' = D ∧ D' = C)) →
      Surj3 A B C' → False := by
    intro C' D' hCD s3
    have hC' : IsLin J C' := by rcases hCD with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    have hD' : IsLin J D' := by rcases hCD with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
    have mC : C' = C ∨ C' = D := hCD.imp And.left And.left
    have mD : D' = C ∨ D' = D := hCD.symm.imp And.right And.right
    have e2' : ∀ x, P.h₂ x = C' x * D' x := by
      rcases hCD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e2
      · exact fun x => by rw [e2, mul_comm]
    have v3 : ∀ x, formOf J g₃ x = A x * B x + C' x * D' x := fun x => by
      rw [← e1, ← e2']; rfl
    have p3 : ∀ z y, pol (formOf J g₃) z y
        = (A z * B y + B z * A y) + (C' z * D' y + D' z * C' y) := by
      intro z y
      rw [h3pol]
      rcases hCD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    by_cases s4 : Surj4 A B C' D'
    · have sub : radg g₃ ⊆ univ.filter fun x => (fun q : F4 × F4 × F4 × F4 => q = 0)
          (A.prod (B.prod (C'.prod D')) x) := by
        intro z hz
        rw [← q3.radM_eq hJ] at hz
        have h := fun y => (mem_filter.1 hz).2 y (mem_univ _)
        simp only [p3] at h
        have zA : A z = 0 := by
          obtain ⟨y, a, b, c, d⟩ := s4.get 0 1 0 0
          simpa [a, b, c, d] using h y
        have zB : B z = 0 := by
          obtain ⟨y, a, b, c, d⟩ := s4.get 1 0 0 0
          simpa [a, b, c, d] using h y
        have zC : C' z = 0 := by
          obtain ⟨y, a, b, c, d⟩ := s4.get 0 0 0 1
          simpa [a, b, c, d] using h y
        have zD : D' z = 0 := by
          obtain ⟨y, a, b, c, d⟩ := s4.get 0 0 1 0
          simpa [a, b, c, d] using h y
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        simp only [AddMonoidHom.prod_apply, zA, zB, zC, zD]
        rfl
      have count := card_preimage' (A.prod (B.prod (C'.prod D'))) s4
        (fun q : F4 × F4 × F4 × F4 => q = 0) (n := 256) (k := 1) hV
        (by simp [Fintype.card_prod, F4.card]) (by
          rw [filter_eq' univ (0 : F4 × F4 × F4 × F4)]; simp)
      have := card_le_card sub
      beta_reduce at count this
      omega
    obtain ⟨a, b, c, h⟩ := span3 hA hB hC' hD' s3 s4
    obtain ⟨z, za, zb, zc⟩ := s3.get b a 1
    have zd : D' z = c := by
      rw [h, za, zb, zc, mul_one, mul_comm b a, F4.add_self, zero_add]
    have zrad : z ∈ radg g₃ := by
      refine inrad z fun y => ?_
      rw [p3, za, zb, zc, zd, h y]
      have : ∀ a b c p q r : F4,
          (b * q + a * p) + (1 * (a * p + b * q + c * r) + c * r) = 0 := by
        intro a b c p q r
        linear_combination (a * p + b * q + c * r) * (CharTwo.two_eq_zero (R := F4))
      exact this _ _ _ _ _ _
    have h30 : formOf J g₃ z = 0 := by
      have r1 : g₃ z = 0 := hzero z zrad
      have r2 : g₃ (J z) = 0 := hzero _ (q3.rot_mem_radg hJ zrad)
      change (⟨g₃ (J z), g₃ z⟩ : F4) = 0
      rw [r1, r2]; rfl
    have cab : c = a * b := by
      rw [v3, za, zb, zc, zd, one_mul, mul_comm b a, add_comm, CharTwo.add_eq_zero] at h30
      exact h30
    have a0 : a ≠ 0 := by
      intro e
      have h' : ∀ x, D' x = b * B x := fun x => by
        rw [h, cab, e, zero_mul, zero_mul, zero_mul, add_zero, zero_add]
      have := np b D' B mD (Or.inr rfl) h'
      exact Cne 0 D' mD (fun y => by rw [h', this, zero_mul])
    have b0 : b ≠ 0 := by
      intro e
      have h' : ∀ x, D' x = a * A x := fun x => by
        rw [h, cab, e, mul_zero, zero_mul, zero_mul, add_zero, add_zero]
      have := np a D' A mD (Or.inl rfl) h'
      exact Cne 0 D' mD (fun y => by rw [h', this, zero_mul])
    set t : F4 := (a * b) * (a * b) with ht
    have sqrt : t * t = a * b := by
      have : ∀ u : F4, u * u * (u * u) = u := by decide
      exact this _
    have t0 : t ≠ 0 := mul_ne_zero (mul_ne_zero a0 b0) (mul_ne_zero a0 b0)
    have at0 : a * t⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero t0)
    have bt0 : b * t⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero t0)
    set A' := sc (a * t⁻¹) A with hA'
    set B' := sc (b * t⁻¹) B with hB'
    set Q' := sc t C' with hQ'
    set L := A' + B' with hL
    have linA : IsLin J A' := hA.sc _
    have linB : IsLin J B' := hB.sc _
    have linQ : IsLin J Q' := hC'.sc _
    have linL : IsLin J L := fun x => by
      simp only [hL, AddMonoidHom.add_apply, linA x, linB x]; ring
    have s3' : Surj3 A' Q' L := by
      refine Surj3.mk fun p q l => ?_
      obtain ⟨x, xa, xb, xc⟩ := s3.get ((a * t⁻¹)⁻¹ * p) ((b * t⁻¹)⁻¹ * (l + p)) (t⁻¹ * q)
      have v1 : A' x = p := by rw [hA', sc_apply, xa, inv_mul_c _ _ at0]
      have v2 : B' x = l + p := by rw [hB', sc_apply, xb, inv_mul_c _ _ bt0]
      refine ⟨x, v1, by rw [hQ', sc_apply, xc, inv_mul_c _ _ t0], ?_⟩
      rw [hL, AddMonoidHom.add_apply, v1, v2, add_comm l, ← add_assoc, F4.add_self, zero_add]
    have prod1 : (a * t⁻¹) * (b * t⁻¹) = 1 := by
      have : (a * t⁻¹) * (b * t⁻¹) = (a * b) * (t * t)⁻¹ := by
        rw [mul_inv]; ring
      rw [this, sqrt, mul_inv_cancel₀ (mul_ne_zero a0 b0)]
    have f1' : ∀ x, P.h₁ x = A' x * (A' x + L x) := by
      intro x
      have : A' x + L x = B' x := by
        rw [hL, AddMonoidHom.add_apply, ← add_assoc, F4.add_self, zero_add]
      rw [this, e1, hA', hB', sc_apply, sc_apply]
      linear_combination (-(A x * B x)) * prod1
    have f2' : ∀ x, P.h₂ x = Q' x * (Q' x + L x) := by
      intro x
      have ht2 : a * b * t⁻¹ = t := by
        rw [← sqrt, mul_assoc, mul_inv_cancel₀ t0, mul_one]
      have ti : t * t⁻¹ = 1 := mul_inv_cancel₀ t0
      rw [e2', hQ', hL, AddMonoidHom.add_apply, hA', hB', sc_apply, sc_apply, sc_apply, h x, cab]
      have : C' x * (a * A x + b * B x + a * b * C' x)
          = (t * C' x) * (a * t⁻¹ * A x + b * t⁻¹ * B x + a * b * t⁻¹ * C' x) := by
        linear_combination (-(C' x * (a * A x + b * B x + a * b * C' x))) * ti
      rw [this, ht2]; ring
    exact P.not_three hF hJ linA linQ linL s3' f1' f2'
  by_cases s3C : Surj3 A B C
  · exact third C D (Or.inl ⟨rfl, rfl⟩) s3C
  by_cases s3D : Surj3 A B D
  · exact third D C (Or.inr ⟨rfl, rfl⟩) s3D
  obtain ⟨c₁, c₂, hc⟩ := span2 hA hB hC sAB s3C
  obtain ⟨d₁, d₂, hd⟩ := span2 hA hB hD sAB s3D
  have nz : ∀ (X : V →+ F4) (u v : F4), (X = C ∨ X = D) → (∀ x, X x = u * A x + v * B x) →
      u ≠ 0 ∧ v ≠ 0 := by
    intro X u v hX h
    constructor
    · intro e
      have h' : ∀ x, X x = v * B x := fun x => by rw [h, e, zero_mul, zero_add]
      have := np v X B hX (Or.inr rfl) h'
      exact Cne 0 X hX (fun y => by rw [h', this, zero_mul])
    · intro e
      have h' : ∀ x, X x = u * A x := fun x => by rw [h, e, zero_mul, add_zero]
      have := np u X A hX (Or.inl rfl) h'
      exact Cne 0 X hX (fun y => by rw [h', this, zero_mul])
  obtain ⟨c10, c20⟩ := nz C _ _ (Or.inl rfl) hc
  obtain ⟨d10, d20⟩ := nz D _ _ (Or.inr rfl) hd
  have det : c₁ * d₂ ≠ c₂ * d₁ := by
    intro e
    obtain ⟨x, x0, x1⟩ := sCD.get 0 1
    have : c₁ * D x = d₁ * C x := by
      rw [hc, hd]
      linear_combination (B x) * e
    rw [x0, x1, mul_one, mul_zero] at this
    exact c10 this
  have count := count2 sAB (fun p q => (p * q + (c₁ * p + c₂ * q) * (d₁ * p + d₂ * q)).im ≠ 0)
    hV rfl
  have hw : (univ.filter fun x => (A x * B x
      + (c₁ * A x + c₂ * B x) * (d₁ * A x + d₂ * B x)).im ≠ 0).card = wt g₃ := by
    unfold wt
    refine congrArg card (filter_congr fun x _ => ?_)
    rw [← hc, ← hd, ← h3val]; exact Iff.rfl
  rw [hw] at count
  have h16 : wt g₃ * 16 = 4 ^ m * 6 := by omega
  exact count_ne_six _ _ _ _ c10 c20 d10 d20 det
    (Nat.eq_of_mul_eq_mul_left hQ (count.symm.trans h16))

end Plane

/-- For `m ≥ 3` the change space is never two-dimensional. -/
theorem card_changeSpace_ne_four {F : V → W} {m : ℕ} (hF : Triplicate F m) {J : V →+ V}
    (hJ : Rot J) (hm : 3 ≤ m) : Nat.card (changeSpace F J) ≠ 4 := by
  intro h4
  obtain ⟨P, hZ⟩ := nonempty_plane hJ h4
  have n12 := P.z₁_ne_z₂
  have n13 := (P.z₃_ne_z₁).symm
  have n23 := (P.z₃_ne_z₂).symm
  have v13 : P.φ₁ (P.z₁ + P.z₂) = 1 := by rw [_root_.map_add, P.h11, P.h12, add_zero]
  have v23 : P.φ₂ (P.z₁ + P.z₂) = 1 := by rw [_root_.map_add, P.h21, P.h22, zero_add]
  have c1 := P.comp_wt hF hJ hm hZ P.φ₁ (c := P.z₁) (c' := P.z₁ + P.z₂) (c'' := P.z₂)
    (by unfold Plane.nz; rw [pair_comm]) n13 n12 (P.z₃_ne_z₂)
    (by rw [P.h11]; exact one_ne_zero) (by rw [v13]; exact one_ne_zero) P.h12
  have c2 := P.comp_wt hF hJ hm hZ P.φ₂ (c := P.z₂) (c' := P.z₁ + P.z₂) (c'' := P.z₁)
    (by
      unfold Plane.nz
      ext x
      simp only [mem_insert, mem_singleton]
      tauto) n23 n12.symm (P.z₃_ne_z₁)
    (by rw [P.h22]; exact one_ne_zero) (by rw [v23]; exact one_ne_zero) P.h21
  have c3 := P.comp_wt hF hJ hm hZ (P.φ₁ + P.φ₂) (c := P.z₁) (c' := P.z₂)
    (c'' := P.z₁ + P.z₂) rfl n12 n13 n23
    (by rw [AddMonoidHom.add_apply, P.h11, P.h21, add_zero]; exact one_ne_zero)
    (by rw [AddMonoidHom.add_apply, P.h12, P.h22, zero_add]; exact one_ne_zero)
    (by rw [AddMonoidHom.add_apply, v13, v23]; rfl)
  change 8 * wt P.g₁ = _ ∨ (_ ∧ wt P.g₁ = 120 ∧ _) at c1
  change 8 * wt P.g₂ = _ ∨ (_ ∧ wt P.g₂ = 120 ∧ _) at c2
  change 8 * wt (fun x => P.g₁ x + P.g₂ x) = _ ∨
    (_ ∧ wt (fun x => P.g₁ x + P.g₂ x) = 120 ∧ _) at c3
  have val : ∀ w : ℕ, m = 4 → 8 * w = 3 * 4 ^ m → w = 96 := by
    intro w e h; subst e; omega
  rcases c1 with w1 | ⟨e, w1, h2⟩
  · rcases c2 with w2 | ⟨e, w2, h2⟩
    · rcases c3 with w3 | ⟨e, w3, h2⟩
      · exact P.not_all_min hF hJ hm w1 w2 w3
      · exact P.not_m4 hF hJ e h2 (Or.inl (val _ e w1)) (Or.inl (val _ e w2)) (Or.inr w3)
          (Or.inr (Or.inr w3))
    · refine P.not_m4 hF hJ e h2 (Or.inl (val _ e w1)) (Or.inr w2) ?_ (Or.inr (Or.inl w2))
      rcases c3 with w3 | ⟨-, w3, -⟩
      exacts [Or.inl (val _ e w3), Or.inr w3]
  · refine P.not_m4 hF hJ e h2 (Or.inr w1) ?_ ?_ (Or.inl w1)
    · rcases c2 with w2 | ⟨-, w2, -⟩
      exacts [Or.inl (val _ e w2), Or.inr w2]
    · rcases c3 with w3 | ⟨-, w3, -⟩
      exacts [Or.inl (val _ e w3), Or.inr w3]

end Conjectures.QuadraticTriplicate
