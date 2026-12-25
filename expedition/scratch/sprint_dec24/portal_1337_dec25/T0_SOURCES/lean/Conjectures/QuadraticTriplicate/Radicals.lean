import Conjectures.QuadraticTriplicate.Local

/-!
# The radical test

Formalization of `results/quadratic-triplicate-functions/RADICALS.md`: the scalar quadratics
`aF(x) + bF(y) + cB(x,y)` on two copies of the input space.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Conjectures.QuadraticTriplicate

open Finset

section free

/-- A finite set stable under a map of order three without fixed points has size divisible
by three. -/
lemma three_dvd_card_of_free {X : Type*} [Fintype X] [DecidableEq X] (σ : X → X)
    (h3 : ∀ x, σ (σ (σ x)) = x) (s : Finset X) (hs : ∀ x ∈ s, σ x ∈ s)
    (hfree : ∀ x ∈ s, σ x ≠ x) : 3 ∣ s.card := by
  classical
  let τ : Equiv.Perm s :=
    { toFun := fun x => ⟨σ x, hs x x.2⟩
      invFun := fun x => ⟨σ (σ x), hs _ (hs _ x.2)⟩
      left_inv := fun x => Subtype.ext (h3 x)
      right_inv := fun x => Subtype.ext (by simp only; rw [h3]) }
  have hτ : τ ^ 3 ^ 1 = 1 := by
    ext x
    simp only [pow_one, pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.coe_one,
      id_eq]
    exact congrArg Subtype.val (Subtype.ext (h3 x))
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hm := Equiv.Perm.card_compl_support_modEq hτ
  have hsupp : τ.supportᶜ = ∅ := by
    ext x
    simp only [Finset.mem_compl, Equiv.Perm.mem_support, not_not, Finset.notMem_empty,
      iff_false]
    intro h
    exact hfree x x.2 (congrArg Subtype.val h)
  rw [hsupp, Finset.card_empty] at hm
  simp only [Fintype.card_coe] at hm
  exact (Nat.modEq_zero_iff_dvd.1 hm.symm)

end free


section defs

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- The scalar quadratic `a F(x) + b F(y) + c B(x,y)` on two copies of the input space. -/
def Hq (F : V → W) (a b c : W →+ ZMod 2) (p : V × V) : ZMod 2 :=
  a (F p.1) + b (F p.2) + c (polar F p.1 p.2)

/-- Its sign sum. -/
def Sq (F : V → W) (a b c : W →+ ZMod 2) : ℤ := ∑ p : V × V, sg (Hq F a b c p)

/-- A pair fails if it lies in the radical of some `Hq` where that quadratic equals one. -/
def Fail (F : V → W) (x y : V) : Prop :=
  ∃ a b c : W →+ ZMod 2, (x, y) ∈ radg (Hq F a b c) ∧ Hq F a b c (x, y) ≠ 0

open Classical in
/-- The number of partners `y` for which `(x, y)` fails. -/
noncomputable def Ex (F : V → W) (x : V) : ℕ := (univ.filter fun y => Fail F x y).card

namespace Triplicate

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

lemma polar_add_both (x x' y y' : V) :
    polar F (x + x') (y + y') = polar F x y + polar F x y' + polar F x' y + polar F x' y' := by
  rw [hF.polar_add, hF.polar_add_right, hF.polar_add_right]; abel

lemma polar_Hq (a b c : W →+ ZMod 2) (p q : V × V) :
    polar (Hq F a b c) p q
      = a (polar F p.1 q.1) + b (polar F p.2 q.2) + c (polar F p.1 q.2 + polar F q.1 p.2) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  have e : polar (Hq F a b c) (x, y) (x', y')
      = Hq F a b c (x + x', y + y') + Hq F a b c (x, y) + Hq F a b c (x', y') := rfl
  rw [e]
  simp only [Hq]
  rw [hF.polar_add_both]
  simp only [polar, _root_.map_add]
  ring_nf
  have h2 : ∀ z : ZMod 2, z * 2 = 0 := by decide
  have h3 : ∀ z : ZMod 2, z * 3 = z := by decide
  simp only [h2, h3, add_zero]

lemma Hq_zero (a b c : W →+ ZMod 2) : Hq F a b c 0 = 0 := by
  simp [Hq, hF.F_zero, hF.polar_zero_right]

lemma Hq_quad (a b c : W →+ ZMod 2) (p q r : V × V) :
    polar (Hq F a b c) (p + q) r = polar (Hq F a b c) p r + polar (Hq F a b c) q r := by
  rw [hF.polar_Hq, hF.polar_Hq, hF.polar_Hq]
  simp only [Prod.fst_add, Prod.snd_add, hF.polar_add, hF.polar_add_right, _root_.map_add]
  abel

lemma Sq_zero_iff (a b c : W →+ ZMod 2) :
    Sq F a b c = 0 ↔ ∃ z ∈ radg (Hq F a b c), Hq F a b c z ≠ 0 := by
  have hsq := quad_sq (hF.Hq_quad a b c) (hF.Hq_zero a b c)
  have hcard : (Fintype.card (V × V) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h0 : (0 : V × V) ∈ radg (Hq F a b c) := by
    simp only [radg, mem_filter, mem_univ, true_and]
    intro y
    simp only [polar, add_zero, hF.Hq_zero, zero_add]
    exact ZModModule.add_self _
  rcases quad_sum_rad (hF.Hq_quad a b c) (hF.Hq_zero a b c) with h | ⟨h1, h2⟩
  · rw [h, mul_zero] at hsq
    have : Sq F a b c = 0 := by unfold Sq; exact pow_eq_zero_iff (two_ne_zero) |>.1 hsq
    refine ⟨fun _ => ?_, fun _ => this⟩
    by_contra hcon
    push Not at hcon
    have hs : ∑ z ∈ radg (Hq F a b c), sg (Hq F a b c z) = (radg (Hq F a b c)).card := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun z hz => by rw [hcon z hz, sg_zero])]
      simp
    have hpos : 0 < (radg (Hq F a b c)).card := Finset.card_pos.2 ⟨0, h0⟩
    omega
  · constructor
    · intro hS
      exfalso
      have : (∑ x, sg (Hq F a b c x)) ^ 2 = 0 := by
        have : Sq F a b c = 0 := hS
        unfold Sq at this; rw [this]; norm_num
      rw [hsq, h1] at this
      have hpos : 0 < (radg (Hq F a b c)).card := Finset.card_pos.2 ⟨0, h0⟩
      have : (Fintype.card (V × V) : ℤ) * (radg (Hq F a b c)).card = 0 := this
      have h' : (0:ℤ) < (Fintype.card (V × V) : ℤ) * (radg (Hq F a b c)).card := by positivity
      omega
    · rintro ⟨z, hz, hne⟩
      exact absurd (h2 z hz) hne

lemma no_fail_iff :
    (∀ a b c, Sq F a b c ≠ 0) ↔ ∀ x y, ¬ Fail F x y := by
  constructor
  · intro h x y ⟨a, b, c, hr, hne⟩
    exact h a b c ((hF.Sq_zero_iff a b c).2 ⟨(x, y), hr, hne⟩)
  · intro h a b c hS
    obtain ⟨⟨x, y⟩, hr, hne⟩ := (hF.Sq_zero_iff a b c).1 hS
    exact h x y ⟨a, b, c, hr, hne⟩

lemma exists_ne_zero (hm : 1 ≤ m) : ∃ x : V, x ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : Fintype.card V ≤ 1 :=
    Fintype.card_le_one_iff.2 fun a b => (h a).trans (h b).symm
  have h2 := hF.cardV
  have : 4 ≤ 4 ^ m := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

lemma Sq_ne_zero_of_symm {J : V →+ V} (hJ : Rot J) (hFJ : ∀ x, F (J x) = F x)
    (a b c : W →+ ZMod 2) : Sq F a b c ≠ 0 := by
  classical
  have hpol : ∀ x y, polar F (J x) (J y) = polar F x y := by
    intro x y; unfold polar; rw [← _root_.map_add, hFJ, hFJ, hFJ]
  let σ : V × V → V × V := fun p => (J p.1, J p.2)
  have hinv : ∀ p, Hq F a b c (σ p) = Hq F a b c p := by
    intro p; simp only [Hq, σ, hFJ, hpol]
  have hdvd : 3 ∣ wt (Hq F a b c) := by
    unfold wt
    refine three_dvd_card_of_free σ (fun p => ?_) _ (fun p hp => ?_) (fun p hp => ?_)
    · simp only [σ, hJ.cube]
    · rw [Finset.mem_filter] at hp ⊢
      exact ⟨mem_univ _, by rw [hinv]; exact hp.2⟩
    · intro h
      rw [Finset.mem_filter] at hp
      apply hp.2
      have h1 : J p.1 = p.1 := congrArg Prod.fst h
      have h2 : J p.2 = p.2 := congrArg Prod.snd h
      have e1 : p.1 = 0 := by by_contra hne; exact hJ.ne_self hne h1
      have e2 : p.2 = 0 := by by_contra hne; exact hJ.ne_self hne h2
      have : p = 0 := Prod.ext e1 e2
      rw [this]; exact hF.Hq_zero a b c
  intro hS
  have h1 : Sq F a b c = (Fintype.card (V × V) : ℤ) - 2 * wt (Hq F a b c) :=
    sum_sg_eq_wt (Hq F a b c)
  obtain ⟨k, hk⟩ := hdvd
  rw [Fintype.card_prod, hF.cardV, hk] at h1
  have h4 : 4 ^ m % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h5 : (4 ^ m * 4 ^ m) % 3 = 1 := by
    rw [Nat.mul_mod, h4]
  have h6 : ((4 ^ m * 4 ^ m : ℕ) : ℤ) = 2 * (3 * k : ℕ) := by
    push_cast at h1 ⊢
    linarith
  have h7 : 4 ^ m * 4 ^ m = 2 * (3 * k) := by exact_mod_cast h6
  omega

lemma exists_isFibre {t : W} (ht : t ∈ T F) : ∃ x, IsFibre F x ∧ F (x 0) = t := by
  classical
  set S := (univ.erase (0 : V)).filter fun x => F x = t with hS
  have hc : Fintype.card (ZMod 3) = Fintype.card S := by
    rw [ZMod.card, Fintype.card_coe, hS, hF.card_fiber ht]
  let e := Fintype.equivOfCardEq hc
  have hmem : ∀ i, (e i : V) ≠ 0 ∧ F (e i) = t := by
    intro i
    have : (e i : V) ∈ (univ.erase (0 : V)).filter (fun x => F x = t) := (e i).2
    rw [Finset.mem_filter, Finset.mem_erase] at this
    exact ⟨this.1.1, this.2⟩
  refine ⟨fun i => (e i : V), ⟨?_, fun i => (hmem i).1, fun i j => ?_⟩, (hmem 0).2⟩
  · intro i j h
    exact e.injective (Subtype.ext h)
  · rw [(hmem i).2, (hmem j).2]

end Triplicate

end defs


section reindex

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

lemma perm3_affine : ∀ π : ZMod 3 → ZMod 3, Function.Injective π →
    ∃ ε k : ZMod 3, ε * ε = 1 ∧ ∀ i, π i = ε * i + k := by decide

/-- Compatibility does not depend on the cyclic order chosen for the first fibre. -/
lemma compat_reindex {F : V → W} {u u' x' : ZMod 3 → V}
    (hu' : IsFibre F u') (hx' : IsFibre F x')
    (hrange : ∀ y, (∃ i, y = u' i) ↔ ∃ i, y = u i) (hc : Compat F u' x') :
    ∃ x'', IsFibre F x'' ∧ Compat F u x'' ∧ ∀ y, (∃ i, y = x'' i) ↔ ∃ i, y = x' i := by
  have hex : ∀ i, ∃ j, u' i = u j := fun i => by
    obtain ⟨j, hj⟩ := (hrange (u' i)).1 ⟨i, rfl⟩
    exact ⟨j, hj⟩
  choose π hπ using hex
  have hπinj : Function.Injective π := fun i j h => hu'.1 (by rw [hπ, hπ, h])
  obtain ⟨ε, k, hε, hπe⟩ := perm3_affine π hπinj
  set ρ : ZMod 3 → ZMod 3 := fun s => ε * (s - k) with hρ
  have hπρ : ∀ s, π (ρ s) = s := by
    intro s; rw [hπe, hρ]; simp only; rw [← mul_assoc, hε]; ring
  have hρπ : ∀ i, ρ (π i) = i := by
    intro i; rw [hπe, hρ]; simp only; rw [add_sub_cancel_right, ← mul_assoc, hε, one_mul]
  have hρinj : Function.Injective ρ := fun a b h => by rw [← hπρ a, ← hπρ b, h]
  refine ⟨fun s => x' (ρ s), ⟨fun a b h => hρinj (hx'.1 h), fun s => hx'.2.1 _,
    fun a b => hx'.2.2 _ _⟩, ?_, ?_⟩
  · intro j'
    have hg := hc (ε * j')
    have hfg : ∀ i, u (π i) + x' (ρ (π i + j')) = u' i + x' (i + ε * j') := by
      intro i
      rw [← hπ]
      congr 2
      rw [hπe, hρ]; simp only
      have : ε * (ε * i + k + j' - k) = i + ε * j' := by
        have e : ε * (ε * i + k + j' - k) = ε * ε * i + ε * j' := by ring
        rw [e, hε, one_mul]
      exact this
    have hfg' : ∀ s, u s + x' (ρ (s + j')) = (u' (ρ s) + x' (ρ s + ε * j')) := by
      intro s
      have := hfg (ρ s)
      rwa [hπρ] at this
    refine ⟨?_, fun s => ?_, fun s t => ?_⟩
    · intro a b h
      have h' : u' (ρ a) + x' (ρ a + ε * j') = u' (ρ b) + x' (ρ b + ε * j') := by
        rw [← hfg', ← hfg']; exact h
      exact hρinj (hg.1 h')
    · rw [hfg']; exact hg.2.1 _
    · rw [hfg', hfg']; exact hg.2.2 _ _
  · intro y
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨π i, by show x' i = x' (ρ (π i)); rw [hρπ]⟩

end reindex


section cond

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- Condition 1: any two distinct fibres are compatible (Conjecture 2 of the source). -/
def Cond1 (F : V → W) : Prop :=
  ∀ A B : Finset V, IsFibreSet F A → IsFibreSet F B → A ≠ B → FibresCompat F A B

/-- Condition 2: an order-three linear symmetry. -/
def Cond2 (F : V → W) : Prop := ∃ J : V →+ V, Rot J ∧ ∀ x, F (J x) = F x

/-- Condition 3: no balanced form `a F(x) + b F(y) + c B(x,y)`. -/
def Cond3 (F : V → W) : Prop := ∀ a b c : W →+ ZMod 2, Sq F a b c ≠ 0

/-- Condition 4: some nonzero `x` has fewer than `Q / 4` failing partners. -/
def Cond4 (m : ℕ) (F : V → W) : Prop := ∃ x : V, x ≠ 0 ∧ 4 * Ex F x < 4 ^ m

namespace Triplicate

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

lemma isFibreSet_image {u : ZMod 3 → V} (hu : IsFibre F u) :
    IsFibreSet F (univ.image u) :=
  ⟨u, hu, fun y => by simp [eq_comm]⟩

theorem cond1_imp_cond2 (hm : 3 ≤ m) (h1 : Cond1 F) : Cond2 F := by
  classical
  obtain ⟨a, ha⟩ := hF.exists_ne_zero (by omega)
  obtain ⟨u, hu, -⟩ := hF.exists_isFibre (hF.map_mem_T ha)
  have hnb : nbrs F u = (T F).erase (F (u 0)) := by
    ext t
    unfold nbrs
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨ht, hne, -⟩; exact ⟨hne, ht⟩
    · rintro ⟨hne, ht⟩
      refine ⟨ht, hne, ?_⟩
      obtain ⟨x, hx, hxt⟩ := hF.exists_isFibre ht
      have hAB : univ.image u ≠ univ.image x := by
        intro h
        have : u 0 ∈ univ.image x := by rw [← h]; exact Finset.mem_image_of_mem _ (mem_univ _)
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
        apply hne
        rw [← hi, hx.2.2 i 0, hxt]
      obtain ⟨u', x', hu', hx', hc, hA, hB⟩ :=
        h1 _ _ (hF.isFibreSet_image hu) (hF.isFibreSet_image hx) hAB
      have hrange : ∀ y, (∃ i, y = u' i) ↔ ∃ i, y = u i := by
        intro y
        rw [← hA]
        simp [eq_comm]
      obtain ⟨x'', hx'', hc'', hr⟩ := compat_reindex hu' hx' hrange hc
      refine ⟨x'', hx'', ?_, hc''⟩
      have : ∃ i, x'' 0 = x' i := (hr _).1 ⟨0, rfl⟩
      obtain ⟨i, hi⟩ := this
      have hmem : x'' 0 ∈ univ.image x := by
        rw [← Finset.mem_coe] at *
        have : x'' 0 ∈ (univ.image x : Finset V) := by
          rw [hB]; exact ⟨i, hi⟩
        exact this
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
      rw [← hj, hx.2.2 j 0, hxt]
  have hcard : (nbrs F u).card + 1 = (T F).card := by
    rw [hnb, Finset.card_erase_of_mem (hF.map_mem_T (hu.2.1 0))]
    have : 0 < (T F).card := Finset.card_pos.2 ⟨_, hF.map_mem_T (hu.2.1 0)⟩
    omega
  have hT := hF.card_T
  have h64 : 4 ^ 3 ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  obtain ⟨J, hJ, hFJ⟩ := hF.local_criterion hm hu (by omega)
  exact ⟨J, hJ, hFJ⟩

theorem cond2_imp_cond1 (h : Cond2 F) : Cond1 F := by
  obtain ⟨J, hJ, hFJ⟩ := h
  exact fun A B hA hB hne => hF.fibresCompat_of_symm hJ hFJ hA hB hne

theorem cond2_imp_cond3 (h : Cond2 F) : Cond3 F := by
  obtain ⟨J, hJ, hFJ⟩ := h
  exact fun a b c => hF.Sq_ne_zero_of_symm hJ hFJ a b c

theorem cond3_imp_cond4 (hm : 1 ≤ m) (h : Cond3 F) : Cond4 m F := by
  classical
  obtain ⟨x, hx⟩ := hF.exists_ne_zero hm
  refine ⟨x, hx, ?_⟩
  have h0 : Ex F x = 0 := by
    unfold Ex
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _
    exact (hF.no_fail_iff.1 h) x y
  rw [h0]
  positivity

/-- Every nonzero `x` is the sum of a unique pair of distinct points with equal image, so that
`B (x, u) = F x` for some `u`. -/
theorem exists_u {x : V} (hx : x ≠ 0) : ∃ u, polar F x u = F x := by
  classical
  obtain ⟨P, hmemP⟩ : ∃ P : Finset (V × V), ∀ q, q ∈ P ↔
      (q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2 ∧ F q.1 = F q.2) :=
    ⟨univ.filter fun q => q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2 ∧ F q.1 = F q.2, fun q => by simp⟩
  have hQ := hF.cardV
  have hQ1 : (univ.erase (0 : V)).card = 4 ^ m - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), card_univ, hQ]
  have hQpos : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
  -- the number of ordered pairs
  have hP : P.card = 2 * (4 ^ m - 1) := by
    have : P.card = ∑ p ∈ univ.erase (0 : V), (P.filter fun q => q.1 = p).card := by
      refine Finset.card_eq_sum_card_fiberwise (f := Prod.fst) ?_
      intro q hq
      exact Finset.mem_erase.2 ⟨((hmemP q).1 hq).1, mem_univ _⟩
    rw [this, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, hQ1, smul_eq_mul, mul_comm]
    intro p hp
    have hp0 : p ≠ 0 := Finset.ne_of_mem_erase hp
    have h3 := hF.three p hp0
    have : (P.filter fun q => q.1 = p).card
        = ((univ.filter fun y => F y = F p).erase p).card := by
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter, hmemP] at hq
        obtain ⟨⟨k1, k2, k3, k4⟩, rfl⟩ := hq
        simp only [Finset.mem_erase, Finset.mem_filter, mem_univ, true_and]
        exact ⟨fun h => k3 h.symm, k4.symm⟩
      · intro q hq q' hq' h
        rw [Finset.mem_filter] at hq hq'
        exact Prod.ext (hq.2.trans hq'.2.symm) h
      · intro y hy
        simp only [Finset.mem_erase, Finset.mem_filter, mem_univ, true_and] at hy
        have hy0 : y ≠ 0 := fun h => by
          rw [h, hF.F_zero] at hy
          exact hp0 ((hF.zero_iff p).1 hy.2.symm)
        refine ⟨(p, y), ?_, rfl⟩
        rw [Finset.mem_filter, hmemP]
        exact ⟨⟨hp0, hy0, fun h => hy.1 h.symm, hy.2.symm⟩, rfl⟩
    rw [this, Finset.card_erase_of_mem (by simp), h3]
  -- each sum has at most two preimages
  have key : ∀ (s : V) (r : V × V), r ∈ P → r.1 + r.2 = s → polar F s r.1 = F s := by
    intro s r hr hrs
    obtain ⟨-, -, -, r4⟩ := (hmemP r).1 hr
    unfold polar
    have : s + r.1 = r.2 := by
      rw [← hrs, add_comm r.1 r.2, add_assoc, add_self, add_zero]
    rw [this, r4, add_comm (F r.2) (F s), add_assoc, add_self, add_zero]
  have hfib : ∀ s : V, (P.filter fun q => q.1 + q.2 = s).card ≤ 2 := by
    intro s
    by_cases hs : s = 0
    · subst hs
      have : (P.filter fun q => q.1 + q.2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq h
        exact ((hmemP q).1 hq).2.2.1 (add_eq_zero_iff_eq'.1 h)
      rw [this]; simp
    · by_cases hex : ∃ q ∈ P, q.1 + q.2 = s
      · obtain ⟨q0, hq0, hq0s⟩ := hex
        have hsub : (P.filter fun q => q.1 + q.2 = s) ⊆ {q0, (q0.2, q0.1)} := by
          intro q hq
          rw [Finset.mem_filter] at hq
          obtain ⟨h1, h2, h3, h4⟩ := (hmemP q).1 hq.1
          obtain ⟨g1, g2, g3, g4⟩ := (hmemP q0).1 hq0
          have k1 := key s q hq.1 hq.2
          have k2 := key s q0 hq0 hq0s
          have hz : polar F s (q.1 + q0.1) = 0 := by
            rw [hF.polar_add_right, k1, k2, add_self]
          have hq0' : q0.2 = q0.1 + s := by
            rw [← hq0s, ← add_assoc, add_self, zero_add]
          have hq' : q.2 = s + q.1 := by
            rw [← hq.2, add_comm q.1 q.2, add_add_self_right]
          rcases hF.apn hs hz with h | h
          · have : q.1 = q0.1 := add_eq_zero_iff_eq'.1 h
            have h2 : q.2 = q0.2 := by
              rw [hq', hq0', this, add_comm]
            exact Finset.mem_insert.2 (Or.inl (Prod.ext this h2))
          · have : q.1 = q0.2 := by
              rw [hq0']
              have h' := congrArg (· + q0.1) h
              simp only [add_add_self_right] at h'
              rw [h']; exact add_comm _ _
            have h2 : q.2 = q0.1 := by
              rw [hq', this, hq0', add_comm q0.1 s, ← add_assoc, add_self, zero_add]
            exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Prod.ext this h2)))
        refine (Finset.card_le_card hsub).trans ?_
        exact Finset.card_le_two
      · push Not at hex
        have : (P.filter fun q => q.1 + q.2 = s) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun q hq => hex q hq
        rw [this]; simp
  by_contra hno
  push Not at hno
  have hx_empty : (P.filter fun q => q.1 + q.2 = x).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq h
    exact hno q.1 (key x q hq h)
  have hsum : P.card = ∑ s ∈ univ.erase (0 : V), (P.filter fun q => q.1 + q.2 = s).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun q : V × V => q.1 + q.2) ?_
    intro q hq
    refine Finset.mem_erase.2 ⟨fun h => ((hmemP q).1 hq).2.2.1 (add_eq_zero_iff_eq'.1 h),
      mem_univ _⟩
  have hxe : x ∈ univ.erase (0 : V) := Finset.mem_erase.2 ⟨hx, mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hxe, hx_empty, zero_add] at hsum
  have hle : ∑ s ∈ (univ.erase (0 : V)).erase x, (P.filter fun q => q.1 + q.2 = s).card
      ≤ ∑ s ∈ (univ.erase (0 : V)).erase x, 2 :=
    Finset.sum_le_sum fun s _ => hfib s
  rw [Finset.sum_const, Finset.card_erase_of_mem hxe, hQ1, smul_eq_mul] at hle
  have hpos : 1 ≤ (univ.erase (0 : V)).card := Finset.card_pos.2 ⟨x, hxe⟩
  omega

end Triplicate

end cond

end Conjectures.QuadraticTriplicate
