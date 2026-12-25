import Conjectures.QuadraticTriplicate.Weight
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The change space of an order-three map and counting over its cosets
-/

set_option linter.unusedSectionVars false

namespace Conjectures.QuadraticTriplicate

open Finset

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- The difference of `F` under `J`, read at the point `J x`. -/
def Rdiff (F : V → W) (J : V →+ V) (x : V) : W := F (J x) + F (J (J x))

/-- The change space: the span of all `F x + F (J x)`. -/
def changeSpace (F : V → W) (J : V →+ V) : Submodule (ZMod 2) W :=
  Submodule.span (ZMod 2) (Set.range fun x => F x + F (J x))

lemma changeSpace_eq {F : V → W} {J : V →+ V} (hJ : Rot J) :
    changeSpace F J = Submodule.span (ZMod 2) (Set.range (Rdiff F J)) := by
  refine le_antisymm ?_ ?_ <;> rw [changeSpace, Submodule.span_le] <;> rintro _ ⟨x, rfl⟩
  · refine Submodule.subset_span ⟨J (J x), ?_⟩
    simp only [Rdiff, hJ.cube]
  · exact Submodule.subset_span ⟨J x, rfl⟩

lemma Rdiff_mem {F : V → W} {J : V →+ V} (hJ : Rot J) (x : V) :
    Rdiff F J x ∈ changeSpace F J := by
  rw [changeSpace_eq hJ]; exact Submodule.subset_span ⟨x, rfl⟩

/-- The nonzero points whose value is in `t`. -/
noncomputable def pts (F : V → W) (S : Finset W) : Finset V :=
  (univ.erase 0).filter fun x => F x ∈ S

/-- The values in the coset `d` of `Z`. -/
noncomputable def Td (F : V → W) (Z : Submodule (ZMod 2) W) (d : W ⧸ Z) : Finset W :=
  haveI := Classical.decEq (W ⧸ Z)
  (T F).filter fun t => Submodule.Quotient.mk t = d

/-- The nonzero points whose value lies in the coset `d`. -/
noncomputable def Pd (F : V → W) (Z : Submodule (ZMod 2) W) (d : W ⧸ Z) : Finset V :=
  pts F (Td F Z d)

noncomputable instance (Z : Submodule (ZMod 2) W) : Fintype (W ⧸ Z) :=
  haveI : Finite (W ⧸ Z) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective Z)
  Fintype.ofFinite _

noncomputable instance (Z : Submodule (ZMod 2) W) : DecidableEq (W ⧸ Z) := Classical.decEq _

lemma mk_eq_mk_iff (Z : Submodule (ZMod 2) W) (a b : W) :
    (Submodule.Quotient.mk a : W ⧸ Z) = Submodule.Quotient.mk b ↔ a + b ∈ Z := by
  rw [Submodule.Quotient.eq, ZModModule.sub_eq_add]

lemma mem_Td (F : V → W) (Z : Submodule (ZMod 2) W) (d : W ⧸ Z) (t : W) :
    t ∈ Td F Z d ↔ t ∈ T F ∧ Submodule.Quotient.mk t = d := by
  unfold Td; rw [mem_filter]

namespace Triplicate

variable {F : V → W} {m : ℕ} (hF : Triplicate F m) {J : V →+ V} (hJ : Rot J)
include hF

lemma mem_pts {S : Finset W} {x : V} : x ∈ pts F S ↔ x ≠ 0 ∧ F x ∈ S := by
  simp [pts]

lemma card_pts {S : Finset W} (hS : S ⊆ T F) : (pts F S).card = 3 * S.card := by
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const,
    Finset.card_eq_sum_card_fiberwise (f := F) (t := S)
      (fun x hx => by simpa using (hF.mem_pts.1 hx).2)]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← hF.card_fiber (hS ht)]
  congr 1
  ext x
  simp only [mem_filter, hF.mem_pts, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨⟨h, -⟩, e⟩; exact ⟨h, e⟩
  · rintro ⟨h, e⟩; exact ⟨⟨h, e ▸ ht⟩, e⟩

lemma card_Pd (Z : Submodule (ZMod 2) W) (d : W ⧸ Z) :
    (Pd F Z d).card = 3 * (Td F Z d).card :=
  hF.card_pts fun t ht => ((mem_Td F Z d t).1 ht).1

include hJ

omit hF in
lemma rdiff_line (x : V) : Rdiff F J x + Rdiff F J (J x) + Rdiff F J (J (J x)) = 0 := by
  have key : ∀ a b c : W, b + c + (c + a) + (a + b) = 0 := by
    intro a b c
    have : b + c + (c + a) + (a + b) = (a + a) + (b + b) + (c + c) := by abel
    simp [this, add_self]
  simp only [Rdiff, hJ.cube]
  exact key _ _ _

/-- The sum of `F` over an orbit of a nonzero point is nonzero. -/
lemma orbit_sum_ne {x : V} (hx : x ≠ 0) : F x + F (J x) + F (J (J x)) ≠ 0 := by
  intro h
  have hs : x + J x = J (J x) := (hJ.sq x).symm
  have : polar F x (J x) = 0 := by
    unfold polar; rw [hs, ← h]; abel
  rcases hF.apn hx this with h1 | h1
  · exact hx ((hJ.eq_zero_iff x).1 h1)
  · exact hJ.ne_self hx h1

lemma quad_rdiff (φ : W →+ ZMod 2) : IsJQuad J fun x => φ (Rdiff F J x) := by
  have hpol : ∀ x y, polar (fun x => φ (Rdiff F J x)) x y
      = φ (polar F (J x) (J y) + polar F (J (J x)) (J (J y))) := by
    intro x y
    simp only [polar, Rdiff, ← _root_.map_add]
    exact congrArg φ (by abel)
  refine ⟨fun x y z => ?_, fun x => ?_⟩
  · rw [hpol, hpol, hpol, ← _root_.map_add]
    refine congrArg φ ?_
    simp only [_root_.map_add, hF.polar_add]
    abel
  · rw [← _root_.map_add, ← _root_.map_add, rdiff_line hJ, _root_.map_zero]

lemma mk_F_rot (Z : Submodule (ZMod 2) W) (hZ : ∀ x, Rdiff F J x ∈ Z) (x : V) :
    (Submodule.Quotient.mk (F (J x)) : W ⧸ Z) = Submodule.Quotient.mk (F x) := by
  rw [mk_eq_mk_iff]
  have := hZ (J (J x))
  simpa [Rdiff, hJ.cube, add_comm] using this

variable (Z : Submodule (ZMod 2) W) (hZ : ∀ x, Rdiff F J x ∈ Z)
include hZ

lemma rot_mem_Pd {d : W ⧸ Z} {x : V} (hx : x ∈ Pd F Z d) : J x ∈ Pd F Z d := by
  rw [Pd, hF.mem_pts, mem_Td] at hx ⊢
  have h0 : J x ≠ 0 := mt (hJ.eq_zero_iff x).1 hx.1
  exact ⟨h0, hF.map_mem_T h0, by rw [hF.mk_F_rot hJ Z hZ]; exact hx.2.2⟩

/-- Sums over a coset are invariant under `J`. -/
lemma sum_Pd_rot (d : W ⧸ Z) (f : V → ℕ) :
    ∑ x ∈ Pd F Z d, f (J x) = ∑ x ∈ Pd F Z d, f x := by
  refine Finset.sum_bij' (fun x _ => J x) (fun x _ => J (J x))
    (fun x hx => hF.rot_mem_Pd hJ Z hZ hx)
    (fun x hx => hF.rot_mem_Pd hJ Z hZ (hF.rot_mem_Pd hJ Z hZ hx))
    (fun x _ => hJ.cube x) (fun x _ => hJ.cube x) (fun x _ => rfl)

omit hZ hJ in
/-- Points of the space, sorted by cosets. -/
lemma sum_cosets (f : V → ℕ) (hf : f 0 = 0) :
    ∑ x, f x = ∑ d : W ⧸ Z, ∑ x ∈ Pd F Z d, f x := by
  rw [← Finset.sum_erase _ hf, ← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (W ⧸ Z)))
    (g := fun x => Submodule.Quotient.mk (F x)) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  rw [mem_filter, Pd, hF.mem_pts, mem_erase, mem_Td]
  simp only [mem_univ, and_true]
  constructor
  · rintro ⟨h, e⟩; exact ⟨h, hF.map_mem_T h, e⟩
  · rintro ⟨h, -, e⟩; exact ⟨h, e⟩

omit hZ hJ in
/-- The pair counts, sorted by cosets. -/
lemma sum_Ic (S : Finset W) (hS : ∀ c ∈ S, c ∈ Z) (q : W → W → Prop) [DecidableRel q]
    (hq : ∀ t t', t + t' ∈ Z → (t + t' ∈ S ↔ q t t')) :
    ∑ c ∈ S, Ic F c
      = ∑ d : W ⧸ Z, ((Td F Z d ×ˢ Td F Z d).filter fun p => q p.1 p.2).card := by
  have h1 : ∑ c ∈ S, Ic F c = ((T F ×ˢ T F).filter fun p => p.1 + p.2 ∈ S).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.1 + p.2) (t := S)
      (fun p hp => by simpa using (mem_filter.1 hp).2)]
    refine Finset.sum_congr rfl fun c hc => ?_
    have e : ∀ a b : W, a + (a + b) = b := fun a b => by
      rw [← add_assoc, add_self, zero_add]
    refine Finset.card_bij' (fun t _ => (t, t + c)) (fun p _ => p.1) ?_ ?_ (fun _ _ => rfl) ?_
    · intro t ht
      rw [mem_filter] at ht
      simp only [mem_filter, mem_product, e]
      exact ⟨⟨⟨ht.1, ht.2⟩, hc⟩, trivial⟩
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter, mem_product] at hp ⊢
      obtain ⟨⟨⟨ha, hb⟩, -⟩, hsum⟩ := hp
      subst hsum
      rw [e]; exact ⟨ha, hb⟩
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter] at hp
      rw [← hp.2, e]
  rw [h1, Finset.card_eq_sum_card_fiberwise (t := (univ : Finset (W ⧸ Z)))
    (f := fun p => Submodule.Quotient.mk p.1) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun d _ => congrArg card ?_
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product, mem_Td]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, hs⟩, hd⟩
    have hz := hS _ hs
    refine ⟨⟨⟨ha, hd⟩, hb, ?_⟩, (hq _ _ hz).1 hs⟩
    rw [← hd, mk_eq_mk_iff, add_comm]; exact hz
  · rintro ⟨⟨⟨ha, hd⟩, hb, hd'⟩, hq'⟩
    have hz : a + b ∈ Z := by rw [← mk_eq_mk_iff, hd, hd']
    exact ⟨⟨⟨ha, hb⟩, (hq _ _ hz).2 hq'⟩, hd⟩

/-- In one coset, the support of a component is at most twice the number of values. -/
lemma coset_wt_le (φ : W →+ ZMod 2) (d : W ⧸ Z) :
    ((Pd F Z d).filter fun x => φ (Rdiff F J x) ≠ 0).card ≤ 2 * (Td F Z d).card := by
  let f : V → ℕ := fun x => if φ (Rdiff F J x) ≠ 0 then 1 else 0
  have hq := hF.quad_rdiff hJ φ
  have h3 : ∀ x, f x + f (J x) + f (J (J x)) ≤ 2 := by
    intro x
    have := hq.line x
    simp only [f]
    change φ (Rdiff F J x) + φ (Rdiff F J (J x)) + φ (Rdiff F J (J (J x))) = 0 at this
    revert this
    generalize φ (Rdiff F J x) = a
    generalize φ (Rdiff F J (J x)) = b
    generalize φ (Rdiff F J (J (J x))) = c
    revert a b c; decide
  have hs := Finset.sum_le_sum (s := Pd F Z d) (fun x _ => h3 x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    hF.sum_Pd_rot hJ Z hZ d (fun x => f (J x)), hF.sum_Pd_rot hJ Z hZ d f, Finset.sum_const,
    smul_eq_mul, hF.card_Pd] at hs
  have : ((Pd F Z d).filter fun x => φ (Rdiff F J x) ≠ 0).card = ∑ x ∈ Pd F Z d, f x := by
    rw [Finset.card_filter]
  omega

/-- The number of ordered pairs in the coset `d` separated by `φ`. -/
noncomputable abbrev sep (F : V → W) (Z : Submodule (ZMod 2) W) (φ : W →+ ZMod 2)
    (d : W ⧸ Z) : ℕ :=
  ((Td F Z d ×ˢ Td F Z d).filter fun p => φ p.1 ≠ φ p.2).card

omit hJ hZ hF in
lemma sep_eq (φ : W →+ ZMod 2) (d : W ⧸ Z) :
    sep F Z φ d = 2 * ((Td F Z d).filter fun t => φ t = 0).card
      * ((Td F Z d).filter fun t => φ t ≠ 0).card := by
  set A := (Td F Z d).filter fun t => φ t = 0 with hA
  set B := (Td F Z d).filter fun t => φ t ≠ 0 with hB
  have key : ((Td F Z d ×ˢ Td F Z d).filter fun p => φ p.1 ≠ φ p.2)
      = (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext ⟨a, b⟩
    simp only [hA, hB, mem_filter, mem_product, mem_union]
    have h : ∀ u v : ZMod 2, u ≠ v ↔ (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0) := by decide
    rw [h]
    tauto
  have hdis : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [hA, hB, mem_filter, mem_product] at h1 h2
    exact h2.1.2 h1.1.2
  rw [sep, key, card_union_of_disjoint hdis, card_product, card_product]; ring

lemma coset_wt_sep (φ : W →+ ZMod 2) (d : W ⧸ Z) :
    ((Pd F Z d).filter fun x => φ (Rdiff F J x) ≠ 0).card ≤ 2 * sep F Z φ d := by
  rcases eq_empty_or_nonempty ((Pd F Z d).filter fun x => φ (Rdiff F J x) ≠ 0) with h | ⟨x, hx⟩
  · rw [h]; simp
  have hle := hF.coset_wt_le hJ Z hZ φ d
  rw [mem_filter] at hx
  obtain ⟨hx, hg⟩ := hx
  have h1 := hF.rot_mem_Pd hJ Z hZ hx
  have h2 := hF.rot_mem_Pd hJ Z hZ h1
  have m1 := (hF.mem_pts.1 h1).2
  have m2 := (hF.mem_pts.1 h2).2
  have hne : φ (F (J x)) ≠ φ (F (J (J x))) := by
    intro e
    apply hg
    rw [Rdiff, _root_.map_add, e]
    exact CharTwo.add_self_eq_zero _
  have hpos : ∀ t ∈ Td F Z d, ∀ t' ∈ Td F Z d, φ t ≠ φ t' →
      0 < ((Td F Z d).filter fun t => φ t = 0).card ∧
        0 < ((Td F Z d).filter fun t => φ t ≠ 0).card := by
    intro t ht t' ht' hn
    have key : ∀ u v : ZMod 2, u ≠ v → (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0) := by decide
    rcases key _ _ hn with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨card_pos.2 ⟨t, mem_filter.2 ⟨ht, a⟩⟩, card_pos.2 ⟨t', mem_filter.2 ⟨ht', b⟩⟩⟩
    · exact ⟨card_pos.2 ⟨t', mem_filter.2 ⟨ht', b⟩⟩, card_pos.2 ⟨t, mem_filter.2 ⟨ht, a⟩⟩⟩
  obtain ⟨ha, hb⟩ := hpos _ m1 _ m2 hne
  have hsum := Finset.card_filter_add_card_filter_not (s := Td F Z d) (fun t => φ t = 0)
  rw [sep_eq Z φ d]
  set a := ((Td F Z d).filter fun t => φ t = 0).card
  set b := ((Td F Z d).filter fun t => φ t ≠ 0).card
  have : a + b = (Td F Z d).card := hsum
  have hab : a + b ≤ 2 * a * b := by
    obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_lt ha
    obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_lt hb
    rw [ha', hb']; ring_nf; omega
  omega

lemma wt_eq_sum_cosets (φ : W →+ ZMod 2) :
    wt (fun x => φ (Rdiff F J x))
      = ∑ d : W ⧸ Z, ((Pd F Z d).filter fun x => φ (Rdiff F J x) ≠ 0).card := by
  unfold wt
  rw [Finset.card_filter, hF.sum_cosets Z]
  · exact Finset.sum_congr rfl fun d _ => (Finset.card_filter _ _).symm
  · rw [ite_eq_right]
    simp [Rdiff, hF.F_zero]

omit hZ hJ in
lemma sum_Ic_sep (φ : W →+ ZMod 2) (S : Finset W) (hS : ∀ c, c ∈ S ↔ c ∈ Z ∧ φ c ≠ 0) :
    ∑ c ∈ S, Ic F c = ∑ d : W ⧸ Z, sep F Z φ d := by
  refine hF.sum_Ic Z S (fun c hc => ((hS c).1 hc).1) (fun t t' => φ t ≠ φ t') fun t t' h => ?_
  rw [hS, _root_.map_add]
  have key : ∀ u v : ZMod 2, u + v ≠ 0 ↔ u ≠ v := by decide
  rw [key]
  exact and_iff_right h

/-- The weight of a component is bounded by the image parameters. -/
theorem wt_le (φ : W →+ ZMod 2) (S : Finset W) (hS : ∀ c, c ∈ S ↔ c ∈ Z ∧ φ c ≠ 0) :
    wt (fun x => φ (Rdiff F J x)) ≤ 2 * ∑ c ∈ S, Ic F c := by
  rw [hF.sum_Ic_sep Z φ S hS, Finset.mul_sum, hF.wt_eq_sum_cosets hJ Z hZ]
  exact Finset.sum_le_sum fun d _ => hF.coset_wt_sep hJ Z hZ φ d

end Triplicate

/-- The change space is never a line. -/
theorem card_changeSpace_ne_two {F : V → W} {m : ℕ} (hF : Triplicate F m) {J : V →+ V}
    (hJ : Rot J) : Nat.card (changeSpace F J) ≠ 2 := by
  intro h2
  set Z := changeSpace F J with hZdef
  have hZ : ∀ x, Rdiff F J x ∈ Z := Rdiff_mem hJ
  obtain ⟨x, hx⟩ : ∃ x, Rdiff F J x ≠ 0 := by
    by_contra hc
    push Not at hc
    have : Z = ⊥ := by
      rw [hZdef, changeSpace_eq hJ, Submodule.span_eq_bot]
      rintro _ ⟨x, rfl⟩; exact hc x
    rw [this] at h2
    simp at h2
  obtain ⟨φ, hφ⟩ := exists_fn hx
  have huniq : ∀ c ∈ Z, c ≠ 0 → c = Rdiff F J x := by
    intro c hc hc0
    obtain ⟨a, -, ha⟩ := Nat.card_eq_two_iff' (0 : Z) |>.1 h2
    have e1 := ha ⟨c, hc⟩ (fun h => hc0 (congrArg Subtype.val h))
    have e2 := ha ⟨_, hZ x⟩ (fun h => hx (congrArg Subtype.val h))
    exact congrArg Subtype.val (e1.trans e2.symm)
  have hS : ∀ c, c ∈ ({Rdiff F J x} : Finset W) ↔ c ∈ Z ∧ φ c ≠ 0 := by
    intro c
    rw [mem_singleton]
    constructor
    · rintro rfl; exact ⟨hZ x, by rw [hφ]; exact one_ne_zero⟩
    · rintro ⟨hc, h⟩
      exact huniq c hc (fun e => h (by rw [e, _root_.map_zero]))
  have h1 := hF.wt_le hJ Z hZ φ _ hS
  rw [sum_singleton] at h1
  have h3 := (hF.quad_rdiff hJ φ).wt_ge hJ hF.cardV ⟨x, by rw [hφ]; exact one_ne_zero⟩
  have h4 := hF.eight_Ic_le hx
  have : 0 < 4 ^ m := by positivity
  omega

end Conjectures.QuadraticTriplicate
