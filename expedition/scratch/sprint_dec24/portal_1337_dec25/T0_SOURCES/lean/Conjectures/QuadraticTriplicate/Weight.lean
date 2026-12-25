import Conjectures.QuadraticTriplicate.F4

/-!
# Weights of binary quadratics with an order-three symmetry and their factorization
-/

set_option linter.unusedSectionVars false

namespace Conjectures.QuadraticTriplicate

open Finset F4

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- The radical of the polar form of a binary function. -/
def radg (g : V → ZMod 2) : Finset V := univ.filter fun z => ∀ y, polar g z y = 0

/-- The support weight of a binary function. -/
def wt (g : V → ZMod 2) : ℕ := (univ.filter fun x => g x ≠ 0).card

lemma sum_sg_eq_wt (g : V → ZMod 2) :
    ∑ x, sg (g x) = (Fintype.card V : ℤ) - 2 * wt g := by
  have h : ∀ x, sg (g x) = 1 - 2 * (if g x ≠ 0 then 1 else 0) := by
    intro x
    rcases zmod2_cases (g x) with h | h <;> rw [h] <;> decide
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_boole]
  simp [wt]

section Quad

variable {g : V → ZMod 2} (hq : ∀ x y z, polar g (x + y) z = polar g x z + polar g y z)
  (h0 : g 0 = 0)
include hq h0

lemma quad_map_add (x y : V) : g (x + y) = g x + g y + polar g x y := by
  unfold polar
  generalize g (x + y) = a
  generalize g x = b
  generalize g y = c
  revert a b c; decide

lemma quad_polar_add_right (x y z : V) : polar g x (y + z) = polar g x y + polar g x z := by
  rw [polar_comm, hq, polar_comm g y, polar_comm g z]

lemma quad_sq : (∑ x, sg (g x)) ^ 2 = (Fintype.card V : ℤ) * ∑ z ∈ radg g, sg (g z) := by
  let B : V → V →+ ZMod 2 := fun z =>
    AddMonoidHom.mk' (polar g z) (quad_polar_add_right hq h0 z)
  have h1 : (∑ x, sg (g x)) ^ 2 = ∑ x, ∑ z, sg (g x) * sg (g (x + z)) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (Equiv.sum_comp (Equiv.addLeft x) (fun y => sg (g x) * sg (g y))).symm
  have h2 : ∀ x z, sg (g x) * sg (g (x + z)) = sg (g z) * sg (B z x) := by
    intro x z
    rw [← sg_add, ← sg_add, quad_map_add hq h0 x z, polar_comm g x z]
    congr 1
    change _ = g z + polar g z x
    generalize g x = a
    generalize g z = b
    generalize polar g z x = c
    revert a b c; decide
  rw [h1, Finset.sum_comm]
  simp_rw [h2, ← Finset.mul_sum, sum_sg_hom]
  rw [radg, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have : (B z = 0) ↔ ∀ y, polar g z y = 0 := by
    constructor
    · intro h y; exact DFunLike.congr_fun h y
    · intro h; exact AddMonoidHom.ext h
  simp only [this]
  split_ifs <;> ring

lemma quad_sum_rad : (∑ z ∈ radg g, sg (g z)) = 0 ∨
    (∑ z ∈ radg g, sg (g z)) = (radg g).card ∧ ∀ z ∈ radg g, g z = 0 := by
  by_cases h : ∀ z ∈ radg g, g z = 0
  · right
    refine ⟨?_, h⟩
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun z hz => by rw [h z hz, sg_zero])]
    simp
  · left
    push Not at h
    obtain ⟨a, ha, hne⟩ := h
    have ha1 := zmod2_ne_zero hne
    simp only [radg, mem_filter, mem_univ, true_and] at ha
    have hmem : ∀ z, z + a ∈ radg g ↔ z ∈ radg g := by
      intro z
      simp only [radg, mem_filter, mem_univ, true_and]
      constructor <;> intro hz y
      · have := hz y
        rwa [hq, ha y, add_zero] at this
      · rw [hq, ha y, hz y, add_zero]
    have h1 : ∑ z ∈ radg g, sg (g (z + a)) = ∑ z ∈ radg g, sg (g z) :=
      Finset.sum_equiv (Equiv.addRight a) (fun z => by simp [hmem]) (fun z _ => rfl)
    have h2 : ∑ z ∈ radg g, sg (g (z + a)) = -∑ z ∈ radg g, sg (g z) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' : polar g z a = 0 := (mem_filter.1 hz).2 a
      rw [quad_map_add hq h0, hz', add_zero, sg_add, ha1, sg_one]
      ring
    omega

end Quad

/-- A set closed under addition and `J`. -/
structure Closed (J : V →+ V) (M : Finset V) : Prop where
  zero : (0 : V) ∈ M
  add : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M
  rot : ∀ x ∈ M, J x ∈ M

lemma Closed.sm {J : V →+ V} {M : Finset V} (hM : Closed J M) (c : F4) {x : V} (hx : x ∈ M) :
    Conjectures.QuadraticTriplicate.sm J c x ∈ M := by
  unfold Conjectures.QuadraticTriplicate.sm
  apply hM.add
  · split_ifs
    exacts [hx, hM.zero]
  · split_ifs
    exacts [hM.rot _ hx, hM.zero]

/-- The elements of `M` orthogonal to `e` and `f`. -/
def perp (h : V → F4) (M : Finset V) (e f : V) : Finset V :=
  M.filter fun y => pol h e y = 0 ∧ pol h f y = 0

/-- The radical of the polar form on `M`. -/
def radM (h : V → F4) (M : Finset V) : Finset V :=
  M.filter fun z => ∀ y ∈ M, pol h z y = 0

section Split

variable {J : V →+ V} {h : V → F4} (hh : IsQF J h) {M : Finset V} (hM : Closed J M)
  {e f : V} (he : e ∈ M) (hf : f ∈ M) (hef : pol h e f = 1)
include hh hM he hf hef

lemma pol_pair (a b : F4) (r : V) (hr : r ∈ perp h M e f) :
    pol h e (r + Conjectures.QuadraticTriplicate.sm J a e
      + Conjectures.QuadraticTriplicate.sm J b f) = b ∧
    pol h f (r + Conjectures.QuadraticTriplicate.sm J a e
      + Conjectures.QuadraticTriplicate.sm J b f) = a := by
  have hr' := (mem_filter.1 hr).2
  have hfe : pol h f e = 1 := by rw [pol_comm, hef]
  constructor
  · rw [hh.add_right, hh.add_right, hh.pol_sm_right, hh.pol_sm_right, hr'.1, hh.pol_self, hef]
    ring
  · rw [hh.add_right, hh.add_right, hh.pol_sm_right, hh.pol_sm_right, hr'.2, hh.pol_self, hfe]
    ring

omit he hf hef in
lemma closed_perp : Closed J (perp h M e f) := by
  have hz : ∀ u, pol h u 0 = 0 := fun u => hh.pol_zero_right u
  refine ⟨mem_filter.2 ⟨hM.zero, hz _, hz _⟩, fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [perp, mem_filter] at hx hy ⊢
    refine ⟨hM.add _ hx.1 _ hy.1, ?_, ?_⟩
    · rw [hh.add_right, hx.2.1, hy.2.1, add_zero]
    · rw [hh.add_right, hx.2.2, hy.2.2, add_zero]
  · rw [perp, mem_filter] at hx ⊢
    refine ⟨hM.rot _ hx.1, ?_, ?_⟩
    · rw [pol_comm, hh.prot, pol_comm, hx.2.1, mul_zero]
    · rw [pol_comm, hh.prot, pol_comm, hx.2.2, mul_zero]

lemma decomp (y : V) (hy : y ∈ M) :
    y + Conjectures.QuadraticTriplicate.sm J (pol h f y) e
      + Conjectures.QuadraticTriplicate.sm J (pol h e y) f ∈ perp h M e f := by
  have hfe : pol h f e = 1 := by rw [pol_comm, hef]
  refine mem_filter.2 ⟨hM.add _ (hM.add _ hy _ (hM.sm _ he)) _ (hM.sm _ hf), ?_, ?_⟩
  · rw [hh.add_right, hh.add_right, hh.pol_sm_right, hh.pol_sm_right, hh.pol_self, hef,
      mul_zero, add_zero, mul_one, F4.add_self]
  · rw [hh.add_right, hh.add_right, hh.pol_sm_right, hh.pol_sm_right, hh.pol_self, hfe,
      mul_zero, add_zero, mul_one, F4.add_self]

omit hh hM he hf hef in
lemma cancel_pair (y a b : V) : y + a + b + a + b = y := by
  have : y + a + b + a + b = y + (a + a) + (b + b) := by abel
  rw [this, QuadraticTriplicate.add_self, QuadraticTriplicate.add_self, add_zero, add_zero]

/-- Counting through the decomposition `y = r + a e + b f`, with `a = pol h f y`. -/
lemma card_split (Q : F4 → F4 → V → Prop) [∀ a b r, Decidable (Q a b r)] :
    (M.filter fun y => Q (pol h f y) (pol h e y)
        (y + Conjectures.QuadraticTriplicate.sm J (pol h f y) e
          + Conjectures.QuadraticTriplicate.sm J (pol h e y) f)).card
      = ((perp h M e f ×ˢ ((univ : Finset F4) ×ˢ (univ : Finset F4))).filter
          fun p => Q p.2.1 p.2.2 p.1).card := by
  refine Finset.card_bij'
    (fun y _ => (y + Conjectures.QuadraticTriplicate.sm J (pol h f y) e
          + Conjectures.QuadraticTriplicate.sm J (pol h e y) f, pol h f y, pol h e y))
    (fun p _ => p.1 + Conjectures.QuadraticTriplicate.sm J p.2.1 e
          + Conjectures.QuadraticTriplicate.sm J p.2.2 f) ?_ ?_ ?_ ?_
  · intro y hy
    rw [mem_filter] at hy
    exact mem_filter.2 ⟨mem_product.2 ⟨decomp hh hM he hf hef y hy.1,
      mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩, hy.2⟩
  · intro p hp
    rw [mem_filter, mem_product] at hp
    obtain ⟨⟨hr, -⟩, hQ⟩ := hp
    have hrM := (mem_filter.1 hr).1
    obtain ⟨h1, h2⟩ := pol_pair hh hM he hf hef p.2.1 p.2.2 p.1 hr
    refine mem_filter.2 ⟨hM.add _ (hM.add _ hrM _ (hM.sm _ he)) _ (hM.sm _ hf), ?_⟩
    rw [h1, h2, cancel_pair]
    exact hQ
  · intro y _
    exact cancel_pair y _ _
  · intro p hp
    rw [mem_filter, mem_product] at hp
    obtain ⟨⟨hr, -⟩, -⟩ := hp
    obtain ⟨h1, h2⟩ := pol_pair hh hM he hf hef p.2.1 p.2.2 p.1 hr
    simp only [h1, h2, cancel_pair]

lemma card_perp : M.card = 16 * (perp h M e f).card := by
  have := card_split hh hM he hf hef (fun _ _ _ => True)
  simp only [filter_true] at this
  rw [this, card_product, card_product, card_univ, F4.card, mul_comm]

lemma radM_perp : radM h (perp h M e f) = radM h M := by
  ext z
  simp only [radM, mem_filter]
  constructor
  · rintro ⟨hz, hrad⟩
    have hz' := mem_filter.1 hz
    refine ⟨hz'.1, fun y hy => ?_⟩
    have hd := decomp hh hM he hf hef y hy
    have hyd : y = (y + Conjectures.QuadraticTriplicate.sm J (pol h f y) e
          + Conjectures.QuadraticTriplicate.sm J (pol h e y) f)
        + Conjectures.QuadraticTriplicate.sm J (pol h f y) e
        + Conjectures.QuadraticTriplicate.sm J (pol h e y) f := (cancel_pair _ _ _).symm
    rw [hyd, hh.add_right, hh.add_right, hrad _ hd, hh.pol_sm_right, hh.pol_sm_right,
      pol_comm h z e, hz'.2.1, pol_comm h z f, hz'.2.2]
    ring
  · rintro ⟨hz, hrad⟩
    refine ⟨mem_filter.2 ⟨hz, ?_, ?_⟩, fun y hy => hrad y (mem_filter.1 hy).1⟩
    · rw [pol_comm]; exact hrad e he
    · rw [pol_comm]; exact hrad f hf

end Split

lemma exists_pair {J : V →+ V} {h : V → F4} (hh : IsQF J h) {M : Finset V} (hM : Closed J M)
    (hne : radM h M ≠ M) : ∃ e ∈ M, ∃ f ∈ M, pol h e f = 1 := by
  by_contra hc
  apply hne
  refine filter_true_of_mem fun z hz y hy => ?_
  by_contra h0
  refine hc ⟨z, hz, _, hM.sm (pol h z y)⁻¹ hy, ?_⟩
  rw [hh.pol_sm_right, inv_mul_cancel₀ h0]

/-- The radical of an alternating form over `F4` has index a power of sixteen. -/
lemma card_radM {J : V →+ V} {h : V → F4} (hh : IsQF J h) (M : Finset V) (hM : Closed J M) :
    ∃ j, M.card = 16 ^ j * (radM h M).card := by
  induction M using Finset.strongInduction with
  | H M ih =>
    by_cases hr : radM h M = M
    · exact ⟨0, by rw [hr, pow_zero, one_mul]⟩
    obtain ⟨e, he, f, hf, hef⟩ := exists_pair hh hM hr
    have hlt : perp h M e f ⊂ M := by
      refine (Finset.ssubset_iff_of_subset (filter_subset _ _)).2 ⟨e, he, fun hm => ?_⟩
      have := (mem_filter.1 hm).2.2
      rw [pol_comm, hef] at this
      exact one_ne_zero this
    obtain ⟨j, hj⟩ := ih _ hlt (closed_perp hh hM)
    refine ⟨j + 1, ?_⟩
    rw [card_perp hh hM he hf hef, hj, radM_perp hh hM he hf hef, pow_succ]
    ring

lemma closed_univ (J : V →+ V) : Closed J (univ : Finset V) :=
  ⟨mem_univ _, fun _ _ _ _ => mem_univ _, fun _ _ => mem_univ _⟩

namespace IsJQuad

variable {J : V →+ V} {g : V → ZMod 2} (hg : IsJQuad J g) (hJ : Rot J)
include hg hJ

lemma radM_eq : radM (formOf J g) univ = radg g := by
  ext z
  simp only [radM, radg, mem_filter, mem_univ, true_and, forall_true_left]
  have hh := hg.isQF hJ
  constructor
  · intro h y
    have := congrArg F4.im (h y)
    rw [pol_formOf] at this
    exact this
  · intro h y
    have h1 : ∀ y, (pol (formOf J g) z y).im = 0 := by
      intro y; rw [pol_formOf]; exact h y
    have h2 := h1 (J y)
    rw [pol_comm, hh.prot, pol_comm] at h2
    have key : ∀ p : F4, p.im = 0 → (F4.w * p).im = 0 → p = 0 := by decide
    exact key _ (h1 y) h2

lemma rot_mem_radg {z : V} (hz : z ∈ radg g) : J z ∈ radg g := by
  rw [← hg.radM_eq hJ] at hz ⊢
  have hh := hg.isQF hJ
  simp only [radM, mem_filter, mem_univ, true_and, forall_true_left] at hz ⊢
  intro y
  rw [hh.prot, hz y, mul_zero]

lemma card_radg : ∃ j, Fintype.card V = 16 ^ j * (radg g).card := by
  obtain ⟨j, hj⟩ := card_radM (hg.isQF hJ) univ (closed_univ J)
  exact ⟨j, by rwa [card_univ, hg.radM_eq hJ] at hj⟩

/-- The possible character sums of a nonzero quadratic with the symmetry. -/
lemma sum_cases {m : ℕ} (hV : Fintype.card V = 4 ^ m) (hne : ∃ x, g x ≠ 0) :
    (∑ x, sg (g x)) = 0 ∨
      ∃ j, 1 ≤ j ∧ (radg g).card * 16 ^ j = 4 ^ m ∧ (∀ z ∈ radg g, g z = 0) ∧
        ((∑ x, sg (g x)) * 4 ^ j = 4 ^ m ∨ (∑ x, sg (g x)) * 4 ^ j = -4 ^ m) := by
  have h0 := hg.zero
  have hsq := quad_sq hg.quad h0
  rcases quad_sum_rad hg.quad h0 with hr | ⟨hr, hv⟩
  · rw [hr, mul_zero] at hsq
    exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 hsq)
  obtain ⟨j, hj⟩ := hg.card_radg hJ
  rw [hV] at hj
  have hsq' : ((∑ x, sg (g x)) * 4 ^ j) ^ 2 = (4 ^ m) ^ 2 := by
    have : (4 : ℤ) ^ m = 16 ^ j * (radg g).card := by exact_mod_cast hj
    have h16 : ((4 : ℤ) ^ j) ^ 2 = 16 ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, hsq, hr, hV, h16]
    push_cast
    rw [sq ((4 : ℤ) ^ m)]
    linear_combination (-(4 : ℤ) ^ m) * this
  have hpm := sq_eq_sq_iff_eq_or_eq_neg.1 hsq'
  right
  refine ⟨j, ?_, by rw [mul_comm]; exact hj.symm, hv, hpm⟩
  by_contra hj0
  obtain rfl : j = 0 := by omega
  rw [pow_zero, mul_one] at hpm
  rw [sum_sg_eq_wt, hV] at hpm
  push_cast at hpm
  rcases hpm with h | h
  · have : wt g = 0 := by omega
    rw [wt, card_eq_zero, filter_eq_empty_iff] at this
    obtain ⟨x, hx⟩ := hne
    exact this (mem_univ x) hx
  · have : wt g = Fintype.card V := by rw [hV]; exact_mod_cast (by omega : (wt g : ℤ) = 4 ^ m)
    rw [wt, ← card_univ, card_filter_eq_iff] at this
    exact this 0 (mem_univ _) h0

lemma four_sum_le {m : ℕ} (hV : Fintype.card V = 4 ^ m) (hne : ∃ x, g x ≠ 0) :
    4 * (∑ x, sg (g x)) ≤ 4 ^ m := by
  have hQ : (0 : ℤ) < 4 ^ m := by positivity
  rcases hg.sum_cases hJ hV hne with h | ⟨j, hj, -, -, h⟩
  · rw [h]; omega
  have h4 : (4 : ℤ) ≤ 4 ^ j := le_self_pow₀ (by norm_num) (by omega)
  set S := ∑ x, sg (g x)
  rcases le_or_gt S 0 with hS | hS
  · omega
  have : S * 4 ≤ S * 4 ^ j := mul_le_mul_of_nonneg_left h4 hS.le
  rcases h with h | h <;> omega

/-- The minimum weight is `3 Q / 8`. -/
lemma wt_ge {m : ℕ} (hV : Fintype.card V = 4 ^ m) (hne : ∃ x, g x ≠ 0) :
    3 * 4 ^ m ≤ 8 * wt g := by
  have h := hg.four_sum_le hJ hV hne
  rw [sum_sg_eq_wt, hV] at h
  push_cast at h
  exact_mod_cast (by omega : (3 : ℤ) * 4 ^ m ≤ 8 * wt g)

/-- The next weight is at least `15 Q / 32`. -/
lemma wt_gap {m : ℕ} (hV : Fintype.card V = 4 ^ m) (hne : ∃ x, g x ≠ 0)
    (h38 : 8 * wt g ≠ 3 * 4 ^ m) : 15 * 4 ^ m ≤ 32 * wt g := by
  have hQ : (0 : ℤ) < 4 ^ m := by positivity
  have h38' : (8 : ℤ) * wt g ≠ 3 * 4 ^ m := by exact_mod_cast h38
  have key : 16 * (∑ x, sg (g x)) ≤ 4 ^ m := by
    rcases hg.sum_cases hJ hV hne with h | ⟨j, hj, -, -, h⟩
    · rw [h]; omega
    have hS4 : 4 * (∑ x, sg (g x)) ≠ 4 ^ m := by
      rw [sum_sg_eq_wt, hV]; push_cast; omega
    set S := ∑ x, sg (g x)
    rcases le_or_gt S 0 with hS | hS
    · omega
    have h' : S * 4 ^ j = 4 ^ m := by
      rcases h with h | h
      · exact h
      · have : 0 < S * 4 ^ j := by positivity
        omega
    have hj2 : j ≠ 1 := by
      rintro rfl; apply hS4; rw [← h']; ring
    have h16 : (16 : ℤ) ≤ 4 ^ j := by
      have : (4 : ℤ) ^ 2 ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have : S * 16 ≤ S * 4 ^ j := mul_le_mul_of_nonneg_left h16 hS.le
    omega
  rw [sum_sg_eq_wt, hV] at key
  push_cast at key
  exact_mod_cast (by omega : (15 : ℤ) * 4 ^ m ≤ 32 * wt g)

/-- A form of minimum weight has a radical of index sixteen and vanishes on it. -/
lemma min_wt {m : ℕ} (hV : Fintype.card V = 4 ^ m) (h38 : 8 * wt g = 3 * 4 ^ m) :
    (radg g).card * 16 = 4 ^ m ∧ ∀ z ∈ radg g, g z = 0 := by
  have hQ : (0 : ℤ) < 4 ^ m := by positivity
  have h38' : (8 : ℤ) * wt g = 3 * 4 ^ m := by exact_mod_cast h38
  have hne : ∃ x, g x ≠ 0 := by
    by_contra hc
    push Not at hc
    have : wt g = 0 := by simp [wt, hc]
    have h1 : 0 < 4 ^ m := by positivity
    omega
  have hS : 4 * (∑ x, sg (g x)) = 4 ^ m := by
    rw [sum_sg_eq_wt, hV]; push_cast; omega
  rcases hg.sum_cases hJ hV hne with h | ⟨j, hj, hr, hv, h⟩
  · omega
  have h4 : (4 : ℤ) ^ j = 4 := by
    set S := ∑ x, sg (g x)
    have hS0 : 0 < S := by omega
    rcases h with h | h
    · rw [← hS, mul_comm 4 S] at h
      exact mul_left_cancel₀ hS0.ne' h
    · have : 0 < S * 4 ^ j := by positivity
      omega
  have : j = 1 := by
    have h4' : (4 : ℕ) ^ j = 4 ^ 1 := by rw [pow_one]; exact_mod_cast h4
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 4) h4'
  subst this
  exact ⟨by simpa using hr, hv⟩

end IsJQuad

/-- Two linear forms that are jointly surjective. -/
def Surj2 (A B : V →+ F4) : Prop := Function.Surjective (A.prod B)

private lemma exists_root : ∀ α β : F4, α ≠ 0 →
    ((univ : Finset (F4 × F4)).filter
      fun p => (α * p.1 * p.1 + β * p.2 * p.2 + p.1 * p.2).im ≠ 0).card = 6 →
    ∃ t : F4, α * t * t + t + β = 0 := by decide

private lemma split_form (α β : F4)
    (h6 : ((univ : Finset (F4 × F4)).filter
      fun p => (α * p.1 * p.1 + β * p.2 * p.2 + p.1 * p.2).im ≠ 0).card = 6) :
    ∃ a₁ a₂ b₁ b₂ : F4,
      (∀ a b : F4, α * a * a + β * b * b + a * b = (a₁ * a + a₂ * b) * (b₁ * a + b₂ * b)) ∧
      ∀ u v : F4, ∃ a b : F4, a₁ * a + a₂ * b = u ∧ b₁ * a + b₂ * b = v := by
  have two : (2 : F4) = 0 := CharTwo.two_eq_zero
  by_cases hα : α = 0
  · subst hα
    refine ⟨0, 1, 1, β, fun a b => by ring, fun u v => ⟨v + β * u, u, by ring, ?_⟩⟩
    linear_combination (β * u) * two
  obtain ⟨t, ht⟩ := exists_root α β hα h6
  have hβ : β = α * t * t + t := by
    linear_combination ht - (α * t * t + t) * two
  have hi : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
  refine ⟨1, t, α, α * t + 1, fun a b => ?_, fun u v => ?_⟩
  · rw [hβ]; linear_combination (-(α * a * t * b)) * two
  · refine ⟨u + t * (v + α * u), v + α * u, ?_, ?_⟩
    · linear_combination (t * v + t * α * u) * two
    · linear_combination (α * u + α * t * v + α * t * α * u) * two

/-- A quadratic of minimum weight is a product of two independent linear forms. -/
theorem IsJQuad.factor {J : V →+ V} {g : V → ZMod 2} (hg : IsJQuad J g) (hJ : Rot J) {m : ℕ}
    (hV : Fintype.card V = 4 ^ m) (h38 : 8 * wt g = 3 * 4 ^ m) :
    ∃ A B : V →+ F4, IsLin J A ∧ IsLin J B ∧ Surj2 A B ∧ ∀ y, formOf J g y = A y * B y := by
  have hh := hg.isQF hJ
  set h := formOf J g with hhdef
  obtain ⟨hr, hv⟩ := hg.min_wt hJ hV h38
  have hrad : radM h univ = radg g := hg.radM_eq hJ
  have hQ : 0 < 4 ^ m := by positivity
  have hne : radM h univ ≠ univ := by
    intro e
    rw [hrad] at e
    rw [e, card_univ, hV] at hr
    omega
  obtain ⟨e, -, f, -, hef⟩ := exists_pair hh (closed_univ J) hne
  have hcard := card_perp hh (closed_univ J) (mem_univ e) (mem_univ f) hef
  have hperp : radg g = perp h univ e f := by
    refine eq_of_subset_of_card_le ?_ ?_
    · rw [← hrad, ← radM_perp hh (closed_univ J) (mem_univ e) (mem_univ f) hef]
      exact filter_subset _ _
    · rw [card_univ, hV] at hcard; omega
  have hzero : ∀ r ∈ perp h univ e f, h r = 0 := by
    intro r hr'
    rw [← hperp] at hr'
    have h1 := hv r hr'
    have h2 := hv _ (hg.rot_mem_radg hJ hr')
    simp only [hhdef, formOf, h1, h2]; rfl
  have hval : ∀ (a b : F4), ∀ r ∈ perp h univ e f,
      h (r + sm J a e + sm J b f) = h e * a * a + h f * b * b + a * b := by
    intro a b r hr'
    have hr'' := (mem_filter.1 hr').2
    have hpair : pol h (sm J a e) (sm J b f) = a * b := by
      rw [hh.pol_sm_left, hh.pol_sm_right, hef, mul_one]
    have hre : pol h r (sm J a e) = 0 := by
      rw [hh.pol_sm_right, pol_comm, hr''.1, mul_zero]
    have hrf : pol h r (sm J b f) = 0 := by
      rw [hh.pol_sm_right, pol_comm, hr''.2, mul_zero]
    rw [hh.map_add, hh.map_add r, hzero r hr', hh.sm, hh.sm, hre, hh.add_left, hrf, hpair]
    ring
  have hy : ∀ y, h y = h e * pol h f y * pol h f y + h f * pol h e y * pol h e y
      + pol h f y * pol h e y := by
    intro y
    have hd := decomp hh (closed_univ J) (mem_univ e) (mem_univ f) hef y (mem_univ _)
    have := hval (pol h f y) (pol h e y) _ hd
    rwa [cancel_pair] at this
  have h6 : ((univ : Finset (F4 × F4)).filter
      fun p => (h e * p.1 * p.1 + h f * p.2 * p.2 + p.1 * p.2).im ≠ 0).card = 6 := by
    have hsplit := card_split hh (closed_univ J) (mem_univ e) (mem_univ f) hef
      (fun a b _ => (h e * a * a + h f * b * b + a * b).im ≠ 0)
    have hwt : (univ.filter fun y => (h e * pol h f y * pol h f y
        + h f * pol h e y * pol h e y + pol h f y * pol h e y).im ≠ 0).card = wt g := by
      unfold wt
      refine congrArg card (filter_congr fun y _ => ?_)
      rw [← hy y]; exact Iff.rfl
    rw [hwt] at hsplit
    have hprod : ((perp h univ e f ×ˢ ((univ : Finset F4) ×ˢ (univ : Finset F4))).filter
        fun p => (h e * p.2.1 * p.2.1 + h f * p.2.2 * p.2.2 + p.2.1 * p.2.2).im ≠ 0)
        = perp h univ e f ×ˢ ((univ : Finset (F4 × F4)).filter
          fun p => (h e * p.1 * p.1 + h f * p.2 * p.2 + p.1 * p.2).im ≠ 0) := by
      ext p
      simp only [mem_filter, mem_product, mem_univ, and_self, and_true, true_and]
    rw [hprod, card_product, ← hperp] at hsplit
    have h1 : (radg g).card * 6 = (radg g).card *
        ((univ : Finset (F4 × F4)).filter
          fun p => (h e * p.1 * p.1 + h f * p.2 * p.2 + p.1 * p.2).im ≠ 0).card := by
      omega
    have hpos : 0 < (radg g).card := by omega
    exact (Nat.eq_of_mul_eq_mul_left hpos h1).symm
  obtain ⟨a₁, a₂, b₁, b₂, hfac, hsurj⟩ := split_form _ _ h6
  have polr : ∀ u x y, pol h u (x + y) = pol h u x + pol h u y := fun u => hh.add_right u
  let Pe : V →+ F4 := AddMonoidHom.mk' (pol h e) (polr e)
  let Pf : V →+ F4 := AddMonoidHom.mk' (pol h f) (polr f)
  let A : V →+ F4 := (AddMonoidHom.mulLeft a₁).comp Pf + (AddMonoidHom.mulLeft a₂).comp Pe
  let B : V →+ F4 := (AddMonoidHom.mulLeft b₁).comp Pf + (AddMonoidHom.mulLeft b₂).comp Pe
  have hA : ∀ y, A y = a₁ * pol h f y + a₂ * pol h e y := fun y => rfl
  have hB : ∀ y, B y = b₁ * pol h f y + b₂ * pol h e y := fun y => rfl
  have hrot : ∀ u x, pol h u (J x) = w * pol h u x := by
    intro u x; rw [pol_comm, hh.prot, pol_comm]
  refine ⟨A, B, fun x => ?_, fun x => ?_, ?_, fun y => ?_⟩
  · rw [hA, hA, hrot, hrot]; ring
  · rw [hB, hB, hrot, hrot]; ring
  · rintro ⟨u, v⟩
    obtain ⟨a, b, ha, hb⟩ := hsurj u v
    obtain ⟨h1, h2⟩ := pol_pair hh (closed_univ J) (mem_univ e) (mem_univ f) hef a b 0
      (closed_perp hh (closed_univ J)).zero
    refine ⟨0 + sm J a e + sm J b f, Prod.ext ?_ ?_⟩
    · change A _ = u
      rw [hA, h1, h2, ha]
    · change B _ = v
      rw [hB, h1, h2, hb]
  · rw [hy y, hfac, hA, hB]

end Conjectures.QuadraticTriplicate
