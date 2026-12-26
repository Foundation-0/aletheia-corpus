import Conjectures.QuadraticTriplicate.Main
import Conjectures.QuadraticTriplicate.Compat
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The local criterion

A fibre with many compatible neighbours forces a linear order-three symmetry
(`results/quadratic-triplicate-functions/PROOF.md`, last section).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Conjectures.QuadraticTriplicate

open Finset

section even

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E]

lemma even_of_two_pow_mod_three {k : ℕ} (h : 2 ^ k % 3 = 1) : Even k := by
  rcases Nat.even_or_odd k with he | ⟨j, rfl⟩
  · exact he
  · exfalso
    have : 2 ^ (2 * j + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    rw [this] at h; exact absurd h (by norm_num)

/-- A submodule stable under a fixed-point-free (on it) map of order three has even dimension. -/
lemma even_finrank_of_cube (S : Submodule (ZMod 2) E) (T : E →+ E)
    (h3 : ∀ x, T (T (T x)) = x) (hS : ∀ x ∈ S, T x ∈ S)
    (hfix : ∀ x ∈ S, T x = x → x = 0) : Even (Module.finrank (ZMod 2) S) := by
  classical
  have := Fintype.ofFinite E
  have : Fintype S := Fintype.ofFinite S
  let σ : Equiv.Perm S :=
    { toFun := fun x => ⟨T x, hS x x.2⟩
      invFun := fun x => ⟨T (T x), hS _ (hS _ x.2)⟩
      left_inv := fun x => Subtype.ext (h3 x)
      right_inv := fun x => Subtype.ext (by simp only; rw [h3]) }
  have hσ : σ ^ 3 ^ 1 = 1 := by
    ext x
    simp only [pow_one, pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.coe_one,
      id_eq]
    exact h3 x
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hm := Equiv.Perm.card_compl_support_modEq hσ
  have hsupp : σ.supportᶜ = {0} := by
    ext x
    simp only [Finset.mem_compl, Equiv.Perm.mem_support, not_not, Finset.mem_singleton]
    constructor
    · intro h
      have : T x = x := congrArg Subtype.val h
      exact Subtype.ext (hfix x x.2 this)
    · rintro rfl
      exact Subtype.ext (map_zero T)
  rw [hsupp, Finset.card_singleton] at hm
  have hc : Fintype.card S = 2 ^ Module.finrank (ZMod 2) S := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rw [hc] at hm
  apply even_of_two_pow_mod_three
  exact hm.symm

end even


section shift

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- The cyclic shift of a triple, `(C v) i = v (i - 1)`. -/
def shiftC : (ZMod 3 → W) →+ (ZMod 3 → W) where
  toFun v i := v (i - 1)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma shiftC_apply (v : ZMod 3 → W) (i : ZMod 3) : shiftC v i = v (i - 1) := rfl

lemma shiftC_cube (v : ZMod 3 → W) : shiftC (shiftC (shiftC v)) = v := by
  funext i
  have : ∀ i : ZMod 3, i - 1 - 1 - 1 = i := by decide
  simp only [shiftC_apply, this]

lemma sum_three (v : ZMod 3 → W) : ∑ i, v i = v 0 + v 1 + v 2 := by
  exact Fin.sum_univ_three v

lemma shiftC_rot (v : ZMod 3 → W) (hv : ∑ i, v i = 0) :
    shiftC (shiftC v) + shiftC v + v = 0 := by
  rw [sum_three] at hv
  funext i
  have key : ∀ i : ZMod 3, v (i - 1 - 1) + v (i - 1) + v i = v 0 + v 1 + v 2 := by
    intro i
    fin_cases i
    · have a : (0 : ZMod 3) - 1 - 1 = 1 := by decide
      have b : (0 : ZMod 3) - 1 = 2 := by decide
      show v ((0 : ZMod 3) - 1 - 1) + v ((0 : ZMod 3) - 1) + v 0 = _
      rw [a, b]; abel
    · have a : (1 : ZMod 3) - 1 - 1 = 2 := by decide
      have b : (1 : ZMod 3) - 1 = 0 := by decide
      show v ((1 : ZMod 3) - 1 - 1) + v ((1 : ZMod 3) - 1) + v 1 = _
      rw [a, b]; abel
    · have a : (2 : ZMod 3) - 1 - 1 = 0 := by decide
      have b : (2 : ZMod 3) - 1 = 1 := by decide
      show v ((2 : ZMod 3) - 1 - 1) + v ((2 : ZMod 3) - 1) + v 2 = _
      rw [a, b]
  simp only [Pi.add_apply, shiftC_apply, Pi.zero_apply]
  rw [key, hv]

lemma shiftC_fix (v : ZMod 3 → W) (hv : ∑ i, v i = 0) (h : shiftC v = v) : v = 0 := by
  have h2 := shiftC_rot v hv
  rw [h, h] at h2
  funext i
  have := congrFun h2 i
  simp only [Pi.add_apply, Pi.zero_apply] at this
  have e : v i + v i + v i = v i := by
    have : v i + v i = 0 := ZModModule.add_self _
    rw [this, zero_add]
  rwa [e] at this

end shift


section setup

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- `Mmap u x = (B (u i, x))_i`. -/
def Mmap {F : V → W} {m : ℕ} (hF : Triplicate F m) (u : ZMod 3 → V) : V →+ (ZMod 3 → W) :=
  AddMonoidHom.mk' (fun x i => polar F (u i) x)
    (fun x y => funext fun i => hF.polar_add_right (u i) x y)

lemma Mmap_apply {F : V → W} {m : ℕ} (hF : Triplicate F m) (u : ZMod 3 → V) (x : V)
    (i : ZMod 3) : Mmap hF u x i = polar F (u i) x := rfl

namespace Triplicate

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

lemma Mmap_injective {u : ZMod 3 → V} (hu : IsFibre F u) : Function.Injective (Mmap hF u) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : polar F (u 0) x = 0 := congrFun hx 0
  have h1 : polar F (u 1) x = 0 := congrFun hx 1
  rcases hF.apn (hu.2.1 0) h0 with h | h
  · exact h
  rcases hF.apn (hu.2.1 1) h1 with h' | h'
  · exact h'
  exact absurd (hu.1 (h.symm.trans h')) (by decide)

lemma Mmap_sum {u : ZMod 3 → V} (hu0 : ∑ i, u i = 0) (x : V) : ∑ i, Mmap hF u x i = 0 := by
  have : ∑ i, polar F x (u i) = polar F x (∑ i, u i) := by
    have := map_sum (hF.B x) u univ
    exact this.symm
  simp only [Mmap_apply]
  simp_rw [polar_comm F (u _) x]
  rw [this, hu0]
  exact hF.polar_zero_right x

lemma Mmap_nbr {u x : ZMod 3 → V} (hu : IsFibre F u) (hx : IsFibre F x) (h : Compat F u x)
    (k : ZMod 3) : shiftC (Mmap hF u (x k)) = Mmap hF u (x (k + 1)) := by
  have e : ∀ a b : ZMod 3, polar F (u a) (x b) = polar F (u 0) (x (b - a)) := by
    intro a b
    have := hF.compat_polar hu hx h (b - a) a 0
    simpa using this
  funext i
  rw [shiftC_apply, Mmap_apply, Mmap_apply, e (i - 1) k, e i (k + 1)]
  congr 2
  ring

lemma polar_fibre {u : ZMod 3 → V} (hu : IsFibre F u) (hu0 : ∑ i, u i = 0) (a b : ZMod 3) :
    polar F (u a) (u b) = if a = b then 0 else F (u 0) := by
  have s : u 0 + u 1 + u 2 = 0 := by rw [← hu0, sum_three]
  have h01 : u 0 + u 1 = u 2 := add_eq_zero_iff_eq'.1 s
  have h12 : u 1 + u 2 = u 0 := by
    have : u 1 + u 2 + u 0 = 0 := by rw [← s]; abel
    exact add_eq_zero_iff_eq'.1 this
  have h02 : u 0 + u 2 = u 1 := by
    have : u 0 + u 2 + u 1 = 0 := by rw [← s]; abel
    exact add_eq_zero_iff_eq'.1 this
  have h10 : u 1 + u 0 = u 2 := by rw [add_comm]; exact h01
  have h21 : u 2 + u 1 = u 0 := by rw [add_comm]; exact h12
  have h20 : u 2 + u 0 = u 1 := by rw [add_comm]; exact h02
  have f1 : F (u 1) = F (u 0) := hu.2.2 1 0
  have f2 : F (u 2) = F (u 0) := hu.2.2 2 0
  have t3 : ∀ t : W, t + t + t = t := fun t => by rw [ZModModule.add_self, zero_add]
  have c3 : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases c3 a with rfl | rfl | rfl <;> rcases c3 b with rfl | rfl | rfl
  · simp [hF.polar_self]
  · simp +decide [polar, h01, f1, f2, t3]
  · simp +decide [polar, h02, f1, f2, t3]
  · simp +decide [polar, h10, f1, f2, t3]
  · simp [hF.polar_self]
  · simp +decide [polar, h12, f1, f2, t3]
  · simp +decide [polar, h20, f1, f2, t3]
  · simp +decide [polar, h21, f1, f2, t3]
  · simp [hF.polar_self]

lemma Mmap_self {u : ZMod 3 → V} (hu : IsFibre F u) (hu0 : ∑ i, u i = 0) (k : ZMod 3) :
    shiftC (Mmap hF u (u k)) = Mmap hF u (u (k + 1)) := by
  funext i
  rw [shiftC_apply, Mmap_apply, Mmap_apply, hF.polar_fibre hu hu0, hF.polar_fibre hu hu0]
  have : i - 1 = k ↔ i = k + 1 := sub_eq_iff_eq_add
  simp only [this]

end Triplicate

end setup


section conj

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- If many points `y` have `M y` in `D ∩ C D`, the shift lifts to a linear map of `V`. -/
lemma exists_shift_conj {m : ℕ} (hV : Fintype.card V = 4 ^ m)
    (M : V →+ (ZMod 3 → W)) (hinj : Function.Injective M) (hzs : ∀ x, ∑ i, M x i = 0)
    (P : Finset V)
    (hP : ∀ y ∈ P, (∃ a ∈ P, shiftC (M y) = M a) ∧ (∃ b ∈ P, shiftC (M b) = M y))
    (hbig : 4 ^ m < 4 * P.card) :
    ∃ J : V →+ V, ∀ x, M (J x) = shiftC (M x) := by
  classical
  let Ml : V →ₗ[ZMod 2] (ZMod 3 → W) := M.toZModLinearMap 2
  let Cl : (ZMod 3 → W) →ₗ[ZMod 2] (ZMod 3 → W) := (shiftC (W := W)).toZModLinearMap 2
  let D : Submodule (ZMod 2) (ZMod 3 → W) := LinearMap.range Ml
  let S : Submodule (ZMod 2) (ZMod 3 → W) := D ⊓ D.map Cl
  have hDmem : ∀ x, M x ∈ D := fun x => ⟨x, rfl⟩
  have hCD : ∀ v ∈ D, ∑ i, v i = 0 := by
    rintro v ⟨x, rfl⟩; exact hzs x
  have hCl : ∀ v, Cl v = shiftC v := fun v => rfl
  have hSmem : ∀ y ∈ P, M y ∈ S := by
    intro y hy
    obtain ⟨b, -, hb⟩ := (hP y hy).2
    exact ⟨hDmem y, ⟨M b, hDmem b, by rw [hCl, hb]⟩⟩
  have hstab : ∀ v ∈ S, shiftC v ∈ S := by
    rintro v ⟨hvD, ⟨d, hd, rfl⟩⟩
    refine ⟨?_, ⟨_, hvD, rfl⟩⟩
    have h := shiftC_rot d (hCD d hd)
    have : shiftC (shiftC d) = d + shiftC d := by
      have h2 : shiftC (shiftC d) + (shiftC d + d) = 0 := by rw [← add_assoc]; exact h
      rw [add_eq_zero_iff_eq'] at h2
      rw [h2, add_comm]
    rw [hCl] at hvD
    show shiftC (shiftC d) ∈ D
    rw [this]
    exact D.add_mem hd hvD
  have heven : Even (Module.finrank (ZMod 2) S) :=
    even_finrank_of_cube S shiftC (fun x => shiftC_cube x) hstab
      (fun v hv h => shiftC_fix v (hCD v hv.1) h)
  have hfV : Module.finrank (ZMod 2) V = 2 * m := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
    rw [ZMod.card, hV] at h1
    have h2 : (2 : ℕ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
    exact Nat.pow_right_injective (le_refl 2) (h1.symm.trans h2.symm)
  have hfD : Module.finrank (ZMod 2) D = 2 * m := by
    rw [LinearMap.finrank_range_of_inj (f := Ml) hinj, hfV]
  have hPS : P.card ≤ Nat.card S := by
    have h1 : (P.image M).card = P.card := Finset.card_image_of_injective _ hinj
    have h2 : Nat.card S = (univ.filter (· ∈ S)).card := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype _
    rw [h2, ← h1]
    refine Finset.card_le_card ?_
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    simpa using hSmem y hy
  have hSD : S = D := by
    by_contra hne
    have hlt : S < D := lt_of_le_of_ne (inf_le_left : D ⊓ D.map Cl ≤ D) hne
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hfD] at h1
    obtain ⟨j, hj⟩ := heven
    have h2 : Nat.card S = 2 ^ Module.finrank (ZMod 2) S := natCard_pow S
    have h3 : (4 : ℕ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
    have h4 : 2 ^ (Module.finrank (ZMod 2) S + 2) ≤ 2 ^ (2 * m) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add, ← h2] at h4
    omega
  have hDle : D ≤ D.map Cl := by
    have h : S ≤ D.map Cl := inf_le_right
    rwa [hSD] at h
  have hDeq : D.map Cl = D := by
    symm
    refine Submodule.eq_of_le_of_finrank_le hDle ?_
    exact Submodule.finrank_map_le _ _
  have hex : ∀ x, ∃ y, M y = shiftC (M x) := by
    intro x
    have : shiftC (M x) ∈ D.map Cl := ⟨M x, hDmem x, rfl⟩
    rw [hDeq] at this
    exact this
  choose J hJ using hex
  exact ⟨AddMonoidHom.mk' J (fun x y => hinj (by simp only [map_add, hJ])), hJ⟩

end conj


section loc

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

open Classical

/-- The values of the fibres, other than that of `u`, which are compatible with `u`. -/
noncomputable def nbrs (F : V → W) (u : ZMod 3 → V) : Finset W :=
  (T F).filter fun t => t ≠ F (u 0) ∧ ∃ x, IsFibre F x ∧ F (x 0) = t ∧ Compat F u x

/-- The points of the fibre of `u`, of its compatible neighbours, and zero. -/
noncomputable def Ppts (F : V → W) (u : ZMod 3 → V) : Finset V :=
  insert 0 (pts F (insert (F (u 0)) (nbrs F u)))

namespace Triplicate

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

lemma exists_of_isFibre {x : ZMod 3 → V} (hx : IsFibre F x) {y : V} (hy : F y = F (x 0)) :
    ∃ k, y = x k := by
  have hx0 := hx.2.1 0
  have hcard := hF.three (x 0) hx0
  have hsub : univ.image x ⊆ univ.filter (fun y => F y = F (x 0)) := by
    intro z hz
    simp only [mem_image, mem_univ, true_and] at hz
    obtain ⟨k, rfl⟩ := hz
    simp only [mem_filter, mem_univ, true_and]
    exact hx.2.2 k 0
  have hc : (univ.image x).card = 3 := by
    rw [Finset.card_image_of_injective _ hx.1]; simp
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, hcard])
  have hy' : y ∈ univ.filter (fun y => F y = F (x 0)) := by simp [hy]
  rw [← heq] at hy'
  simp only [mem_image, mem_univ, true_and] at hy'
  obtain ⟨k, hk⟩ := hy'
  exact ⟨k, hk.symm⟩

lemma insert_subset_T {u : ZMod 3 → V} (hu : IsFibre F u) :
    insert (F (u 0)) (nbrs F u) ⊆ T F := by
  intro t ht
  rcases Finset.mem_insert.1 ht with rfl | h
  · exact hF.map_mem_T (hu.2.1 0)
  · exact (Finset.mem_filter.1 h).1

lemma card_Ppts {u : ZMod 3 → V} (hu : IsFibre F u) :
    (Ppts F u).card = 3 * (nbrs F u).card + 4 := by
  unfold Ppts
  rw [Finset.card_insert_of_notMem, hF.card_pts (hF.insert_subset_T hu),
    Finset.card_insert_of_notMem]
  · ring
  · intro h
    exact (Finset.mem_filter.1 h).2.1 rfl
  · rw [hF.mem_pts]; simp

lemma orbit_Ppts {u : ZMod 3 → V} (hu : IsFibre F u) (hu0 : ∑ i, u i = 0) {y : V}
    (hy : y ∈ Ppts F u) :
    ∃ a b, a ∈ Ppts F u ∧ b ∈ Ppts F u ∧ shiftC (Mmap hF u y) = Mmap hF u a ∧
      shiftC (Mmap hF u b) = Mmap hF u y ∧ F a = F y ∧ F b = F y := by
  have memP : ∀ z : V, z ≠ 0 → F z ∈ insert (F (u 0)) (nbrs F u) → z ∈ Ppts F u := by
    intro z hz hFz
    exact Finset.mem_insert_of_mem (hF.mem_pts.2 ⟨hz, hFz⟩)
  unfold Ppts at hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · refine ⟨0, 0, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, ?_, ?_, rfl, rfl⟩ <;>
      simp
  obtain ⟨hy0, hyF⟩ := hF.mem_pts.1 hy
  rcases Finset.mem_insert.1 hyF with h | h
  · obtain ⟨k, rfl⟩ := hF.exists_of_isFibre hu h
    refine ⟨u (k + 1), u (k - 1), memP _ (hu.2.1 _) ?_, memP _ (hu.2.1 _) ?_,
      hF.Mmap_self hu hu0 k, ?_, hu.2.2 _ _, hu.2.2 _ _⟩
    · exact Finset.mem_insert.2 (Or.inl (hu.2.2 _ 0))
    · exact Finset.mem_insert.2 (Or.inl (hu.2.2 _ 0))
    · have := hF.Mmap_self hu hu0 (k - 1)
      rwa [sub_add_cancel] at this
  · obtain ⟨-, -, x, hx, hx0, hc⟩ := Finset.mem_filter.1 h
    have hn : F (x 0) ∈ nbrs F u := by rw [hx0]; exact h
    obtain ⟨k, rfl⟩ := hF.exists_of_isFibre hx hx0.symm
    have hFx : ∀ j, F (x j) ∈ insert (F (u 0)) (nbrs F u) := by
      intro j
      refine Finset.mem_insert_of_mem ?_
      rw [hx.2.2 j 0]
      exact hn
    refine ⟨x (k + 1), x (k - 1), memP _ (hx.2.1 _) (hFx _), memP _ (hx.2.1 _) (hFx _),
      hF.Mmap_nbr hu hx hc k, ?_, hx.2.2 _ _, hx.2.2 _ _⟩
    have := hF.Mmap_nbr hu hx hc (k - 1)
    rwa [sub_add_cancel] at this

theorem exists_rot_of_many {u : ZMod 3 → V} (hu : IsFibre F u) (hu0 : ∑ i, u i = 0)
    (hbig : 4 ^ m < 4 * (Ppts F u).card) :
    ∃ J : V →+ V, Rot J ∧ ∀ y ∈ Ppts F u, J y ∈ Ppts F u ∧ F (J y) = F y := by
  obtain ⟨J, hJ⟩ := exists_shift_conj hF.cardV (Mmap hF u) (hF.Mmap_injective hu)
    (hF.Mmap_sum hu0) (Ppts F u)
    (fun y hy => by
      obtain ⟨a, b, ha, hb, h1, h2, -, -⟩ := hF.orbit_Ppts hu hu0 hy
      exact ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩) hbig
  refine ⟨J, fun x => ?_, fun y hy => ?_⟩
  · apply hF.Mmap_injective hu
    rw [_root_.map_add, _root_.map_add, hJ, hJ, _root_.map_zero]
    exact shiftC_rot _ (hF.Mmap_sum hu0 x)
  · obtain ⟨a, b, ha, hb, h1, h2, h3, h4⟩ := hF.orbit_Ppts hu hu0 hy
    have : J y = a := hF.Mmap_injective hu (by rw [hJ, h1])
    rw [this]
    exact ⟨ha, h3⟩

end Triplicate

end loc

section weights

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

lemma IsJQuad.add' {J : V →+ V} {g h : V → ZMod 2} (hg : IsJQuad J g) (hh : IsJQuad J h) :
    IsJQuad J (fun x => g x + h x) := by
  have e : ∀ a b, polar (fun x => g x + h x) a b = polar g a b + polar h a b := by
    intro a b; simp only [polar]; abel
  refine ⟨fun x y z => ?_, fun x => ?_⟩
  · simp only [e]; rw [hg.quad, hh.quad]; abel
  · have e2 : (g x + h x) + (g (J x) + h (J x)) + (g (J (J x)) + h (J (J x)))
        = (g x + g (J x) + g (J (J x))) + (h x + h (J x) + h (J (J x))) := by abel
    rw [e2, hg.line, hh.line, add_zero]

lemma IsJQuad.compJ {J : V →+ V} {g : V → ZMod 2} (hg : IsJQuad J g) :
    IsJQuad J (fun x => g (J x)) := by
  have e : ∀ a b, polar (fun x => g (J x)) a b = polar g (J a) (J b) := by
    intro a b; simp only [polar, _root_.map_add]
  refine ⟨fun x y z => ?_, fun x => hg.line (J x)⟩
  rw [e, e, e, _root_.map_add, hg.quad]

/-- The pair of change values of `F` at `x` and `J x`. -/
def Phi (F : V → W) (J : V →+ V) (x : V) : W × W := (Rdiff F J x, Rdiff F J (J x))

private lemma w_e1 (a b : W) : b + (a + b) = a := by
  rw [add_comm a b, ← add_assoc, add_self, zero_add]

private lemma w_e2 (a b : W) : a + b + a = b := by
  rw [add_comm a b, add_assoc, add_self, add_zero]

/-- The map `(a, b) ↦ (b, a + b)`. -/
def Tmap (W : Type*) [AddCommGroup W] : (W × W) →+ (W × W) where
  toFun p := (p.2, p.1 + p.2)
  map_zero' := by simp
  map_add' p q := by ext <;> simp; abel

lemma Tmap_cube (p : W × W) : Tmap W (Tmap W (Tmap W p)) = p := by
  obtain ⟨a, b⟩ := p
  refine Prod.ext (w_e1 a b) ?_
  show a + b + (b + (a + b)) = b
  rw [w_e1]

lemma Tmap_fix (p : W × W) (h : Tmap W p = p) : p = 0 := by
  obtain ⟨a, b⟩ := p
  have h1 : b = a := congrArg Prod.fst h
  have h2 : a + b = b := congrArg Prod.snd h
  subst h1
  have : b = 0 := by
    have := h2; rw [add_self] at this; exact this.symm
  subst this
  rfl

namespace Triplicate

variable {F : V → W} {m : ℕ} (hF : Triplicate F m) {J : V →+ V} (hJ : Rot J)
include hF hJ

lemma Phi_J (x : V) : Tmap W (Phi F J x) = Phi F J (J x) := by
  have h : Rdiff F J x + Rdiff F J (J x) + Rdiff F J (J (J x)) = 0 :=
    Triplicate.rdiff_line hJ x
  exact Prod.ext rfl (add_eq_zero_iff_eq'.1 h)

lemma finrank_Phi (hm : 3 ≤ m) (hnot : ¬ ∀ x, F (J x) = F x) :
    4 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (Phi F J))) := by
  classical
  set Y : Submodule (ZMod 2) (W × W) := Submodule.span (ZMod 2) (Set.range (Phi F J)) with hY
  have hPhiY : ∀ x, Phi F J x ∈ Y := fun x => Submodule.subset_span ⟨x, rfl⟩
  have hTY : ∀ v ∈ Y, Tmap W v ∈ Y := by
    have : Y.map ((Tmap W).toZModLinearMap 2) ≤ Y := by
      rw [hY, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      show Tmap W (Phi F J x) ∈ Y
      rw [hF.Phi_J hJ]; exact hPhiY _
    intro v hv; exact this ⟨v, hv, rfl⟩
  have hev := even_finrank_of_cube Y (Tmap W) Tmap_cube hTY (fun v _ h => Tmap_fix v h)
  have hZ : changeSpace F J ≤ Y.map (LinearMap.fst (ZMod 2) W W) := by
    rw [changeSpace_eq hJ, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨Phi F J x, hPhiY x, rfl⟩
  have hZ3 : 3 ≤ Module.finrank (ZMod 2) (changeSpace F J) := by
    rcases finrank_changeSpace hF hJ hm with h0 | h3
    · exact absurd ((changeSpace_eq_bot_iff F J).1 (Submodule.finrank_eq_zero.1 h0)) hnot
    · exact h3
  have h3 : 3 ≤ Module.finrank (ZMod 2) Y :=
    le_trans (le_trans hZ3 (Submodule.finrank_mono hZ)) (Submodule.finrank_map_le _ _)
  obtain ⟨j, hj⟩ := hev
  omega

theorem weight_count (hm : 3 ≤ m) (hnot : ¬ ∀ x, F (J x) = F x) :
    45 * 4 ^ m ≤ 64 * (univ.filter fun x => Phi F J x ≠ 0).card := by
  classical
  have hdim := hF.finrank_Phi hJ hm hnot
  set Y : Submodule (ZMod 2) (W × W) := Submodule.span (ZMod 2) (Set.range (Phi F J)) with hY
  have hPhiY : ∀ x, Phi F J x ∈ Y := fun x => Submodule.subset_span ⟨x, rfl⟩
  have hFin : Fintype Y := Fintype.ofFinite Y
  have hL : 16 ≤ Fintype.card (Y →+ ZMod 2) := by
    rw [card_fn, Module.card_eq_pow_finrank (K := ZMod 2) (V := Y), ZMod.card]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hdim
  -- extension of functionals
  have hex : ∀ lam : Y →+ ZMod 2, ∃ ℓ : (W × W) →ₗ[ZMod 2] ZMod 2, ∀ y : Y, ℓ y = lam y := by
    intro lam
    obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend (lam.toZModLinearMap 2)
    exact ⟨ℓ, fun y => by have := congrArg (fun f => f y) hℓ; simpa using this⟩
  let gl : (Y →+ ZMod 2) → V → ZMod 2 := fun lam x => lam ⟨Phi F J x, hPhiY x⟩
  have hquad : ∀ lam, IsJQuad J (gl lam) := by
    intro lam
    obtain ⟨ℓ, hℓ⟩ := hex lam
    let φ1 : W →+ ZMod 2 := (ℓ.comp (LinearMap.inl (ZMod 2) W W)).toAddMonoidHom
    let φ2 : W →+ ZMod 2 := (ℓ.comp (LinearMap.inr (ZMod 2) W W)).toAddMonoidHom
    have hq := (hF.quad_rdiff hJ φ1).add' (hF.quad_rdiff hJ φ2).compJ
    have : gl lam = fun x => φ1 (Rdiff F J x) + φ2 (Rdiff F J (J x)) := by
      funext x
      have e : Phi F J x = (Rdiff F J x, 0) + (0, Rdiff F J (J x)) := by
        simp [Phi]
      show lam ⟨Phi F J x, hPhiY x⟩ = _
      rw [← hℓ ⟨Phi F J x, hPhiY x⟩]
      show ℓ (Phi F J x) = _
      rw [e, _root_.map_add]
      rfl
    rw [this]; exact hq
  have hne : ∀ lam : Y →+ ZMod 2, lam ≠ 0 → ∃ x, gl lam x ≠ 0 := by
    intro lam hlam
    by_contra hcon
    push Not at hcon
    obtain ⟨ℓ, hℓ⟩ := hex lam
    have hker : Y ≤ LinearMap.ker ℓ := by
      rw [hY, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have := hℓ ⟨Phi F J x, hPhiY x⟩
      rw [← hcon x]
      exact this
    apply hlam
    ext y
    have := hℓ y
    rw [← this]
    exact LinearMap.mem_ker.1 (hker y.2)
  -- the counting
  let ind : ZMod 2 → ℤ := fun a => if a ≠ 0 then 1 else 0
  have hsg : ∀ a, sg a = 1 - 2 * ind a := by
    intro a; rcases zmod2_cases a with h | h <;> rw [h] <;> decide
  set L : ℕ := Fintype.card (Y →+ ZMod 2) with hLdef
  have hA : ∀ y : Y, 2 * ∑ lam : Y →+ ZMod 2, ind (lam y) = if y = 0 then 0 else (L : ℤ) := by
    intro y
    have h1 := sum_sg_fn y
    simp only [hsg, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, card_univ,
      nsmul_eq_mul, mul_one] at h1
    split_ifs at h1 ⊢ <;> linarith
  have hB : 2 * ∑ lam : Y →+ ZMod 2, ∑ x, ind (gl lam x)
      = (L : ℤ) * (univ.filter fun x => Phi F J x ≠ 0).card := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have : ∀ x, 2 * ∑ lam : Y →+ ZMod 2, ind (gl lam x)
        = if Phi F J x = 0 then 0 else (L : ℤ) := by
      intro x
      rw [hA]
      simp only [Submodule.mk_eq_zero]
    simp only [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    simp [mul_comm]
  have hC : ∀ lam : Y →+ ZMod 2, lam ≠ 0 → 3 * 4 ^ m ≤ 8 * ∑ x, ind (gl lam x) := by
    intro lam hlam
    obtain ⟨x, hx⟩ := hne lam hlam
    have := (hquad lam).wt_ge hJ hF.cardV ⟨x, hx⟩
    have hw : (∑ x, ind (gl lam x)) = (wt (gl lam) : ℤ) := by
      unfold wt
      rw [Finset.natCast_card_filter]
    rw [hw]
    exact_mod_cast this
  have hind : ∀ a, 0 ≤ ind a := fun a => by simp only [ind]; split_ifs <;> norm_num
  have hD : ((L : ℤ) - 1) * (3 * 4 ^ m)
      ≤ 8 * ∑ lam : Y →+ ZMod 2, ∑ x, ind (gl lam x) := by
    have h1 : ∀ lam : Y →+ ZMod 2,
        (if lam = 0 then (0 : ℤ) else 3 * 4 ^ m) ≤ 8 * ∑ x, ind (gl lam x) := by
      intro lam
      split_ifs with h
      · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => hind _)
      · exact_mod_cast hC lam h
    have h2 : ∑ lam : Y →+ ZMod 2, (if lam = 0 then (0 : ℤ) else 3 * 4 ^ m)
        = ((L : ℤ) - 1) * (3 * 4 ^ m) := by
      have : ∀ lam : Y →+ ZMod 2, (if lam = 0 then (0 : ℤ) else 3 * 4 ^ m)
          = 3 * 4 ^ m - if lam = 0 then 3 * 4 ^ m else 0 := by
        intro lam; split_ifs <;> ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_const, card_univ, nsmul_eq_mul,
        Finset.sum_ite_eq', mem_univ, ite_true]
      rw [← hLdef]; ring
    rw [← h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun lam _ => h1 lam
  set n := (univ.filter fun x => Phi F J x ≠ 0).card with hn
  have hQ : (0 : ℤ) < 4 ^ m := by positivity
  have hL16 : (16 : ℤ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℤ) ≤ L := by linarith
  have hA' : ((L : ℤ) - 1) * (3 * 4 ^ m) ≤ 4 * L * n := by linarith
  by_contra hcon
  have h' : 64 * (n : ℤ) + 1 ≤ 45 * 4 ^ m := by
    have : 64 * n < 45 * 4 ^ m := not_le.1 hcon
    exact_mod_cast this
  nlinarith [mul_le_mul_of_nonneg_left h' hL0, mul_nonneg (sub_nonneg.2 hL16) hQ.le]

end Triplicate

end weights



section main

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

open Classical

namespace Triplicate

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

lemma sum_eq_zero_of_nbrs {u : ZMod 3 → V} (hu : IsFibre F u)
    (hbig : 19 * 4 ^ m < 192 * ((nbrs F u).card + 1)) (hm : 3 ≤ m) : ∑ i, u i = 0 := by
  have hpos : (nbrs F u).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h] at hbig
    have : 4 ^ 3 ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    simp at hbig
    omega
  obtain ⟨t, ht⟩ := hpos
  obtain ⟨-, -, x, hx, -, hc⟩ := Finset.mem_filter.1 ht
  exact hF.compat_sum_left hu hx hc

/-- **Local criterion.** A fibre with more than `19 Q / 192 - 1` compatible neighbouring fibres
forces a linear order-three symmetry `J` of `F`. -/
theorem local_criterion (hm : 3 ≤ m) {u : ZMod 3 → V} (hu : IsFibre F u)
    (hbig : 19 * 4 ^ m < 192 * ((nbrs F u).card + 1)) :
    ∃ J : V →+ V, Rot J ∧ ∀ x, F (J x) = F x := by
  have hu0 := hF.sum_eq_zero_of_nbrs hu hbig hm
  have hcard := hF.card_Ppts hu
  obtain ⟨J, hJ, hJP⟩ := hF.exists_rot_of_many hu hu0 (by omega)
  refine ⟨J, hJ, ?_⟩
  by_contra hnot
  have hw := hF.weight_count hJ hm hnot
  have hzero : ∀ y ∈ Ppts F u, Phi F J y = 0 := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hJP y hy
    obtain ⟨hy3, hy4⟩ := hJP (J y) hy1
    have e1 : Rdiff F J y = 0 := by
      show F (J y) + F (J (J y)) = 0
      rw [hy4, hy2, add_self]
    have e2 : Rdiff F J (J y) = 0 := by
      show F (J (J y)) + F (J (J (J y))) = 0
      rw [hJ.cube, hy4, hy2, add_self]
    exact Prod.ext e1 e2
  have hdisj : Disjoint (univ.filter fun x => Phi F J x ≠ 0) (Ppts F u) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    exact (Finset.mem_filter.1 hy).2 (hzero y hy')
  have hle := Finset.card_le_univ ((univ.filter fun x => Phi F J x ≠ 0) ∪ Ppts F u)
  rw [Finset.card_union_of_disjoint hdisj, Fintype.card_eq_nat_card] at hle
  have h4 : Nat.card V = 4 ^ m := by rw [Nat.card_eq_fintype_card]; exact hF.cardV
  omega

end Triplicate

end main


section symm

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- The orbit of `a` under `J`, indexed by `ZMod 3`. -/
def orb (J : V →+ V) (a : V) (i : ZMod 3) : V := J^[i.val] a

/-- A finite set that is the support of an enumerated fibre. -/
def IsFibreSet (F : V → W) (A : Finset V) : Prop :=
  ∃ u, IsFibre F u ∧ ∀ y, y ∈ A ↔ ∃ i, y = u i

private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide

namespace Rot

variable {J : V →+ V} (hJ : Rot J)
include hJ

lemma orb_succ (a : V) (i : ZMod 3) : orb J a (i + 1) = J (orb J a i) := by
  rcases zmod3_cases i with rfl | rfl | rfl
  · rfl
  · rfl
  · have : (2 : ZMod 3) + 1 = 0 := by decide
    rw [this]
    show a = J (J (J a))
    exact (hJ.cube a).symm

lemma orb_inj {a : V} (ha : a ≠ 0) : Function.Injective (orb J a) := by
  have h1 : J a ≠ a := hJ.ne_self ha
  have h2 : J (J a) ≠ a := by
    rw [hJ.sq a]
    intro h
    have : J a = 0 := by
      have := congrArg (· + a) h
      simpa [add_add_self_right] using this
    exact ha ((hJ.eq_zero_iff a).1 this)
  have h3 : J (J a) ≠ J a := fun h => h1 (hJ.injective h)
  intro i j hij
  rcases zmod3_cases i with rfl | rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl
  all_goals first | rfl | (exfalso; revert hij; first
    | exact fun h => h1 h.symm | exact fun h => h1 h | exact fun h => h2 h.symm
    | exact fun h => h2 h | exact fun h => h3 h | exact fun h => h3 h.symm)

lemma orb_ne_zero {a : V} (ha : a ≠ 0) (i : ZMod 3) : orb J a i ≠ 0 := by
  rcases zmod3_cases i with rfl | rfl | rfl
  · exact ha
  · exact fun h => ha ((hJ.eq_zero_iff a).1 h)
  · exact fun h => ha ((hJ.eq_zero_iff a).1 ((hJ.eq_zero_iff _).1 h))

lemma orb_fibre {F : V → W} (hFJ : ∀ x, F (J x) = F x) {a : V} (ha : a ≠ 0) :
    IsFibre F (orb J a) := by
  refine ⟨hJ.orb_inj ha, hJ.orb_ne_zero ha, ?_⟩
  have : ∀ i, F (orb J a i) = F a := by
    intro i
    rcases zmod3_cases i with rfl | rfl | rfl
    · rfl
    · exact hFJ a
    · exact (hFJ _).trans (hFJ a)
  intro i j; rw [this, this]

lemma orb_sum (a : V) : ∑ i, orb J a i = 0 := by
  rw [sum_three]
  show a + J a + J (J a) = 0
  have := hJ a
  rw [← this]; abel

end Rot

namespace Triplicate

variable {F : V → W} {m : ℕ} (hF : Triplicate F m) {J : V →+ V} (hJ : Rot J)
  (hFJ : ∀ x, F (J x) = F x)
include hF hJ hFJ

lemma isFibre_iff_mem {u : ZMod 3 → V} (hu : IsFibre F u) (y : V) :
    F y = F (u 0) ↔ ∃ i, y = u i :=
  ⟨fun h => hF.exists_of_isFibre hu h, fun ⟨i, hi⟩ => by rw [hi]; exact hu.2.2 i 0⟩

lemma fibre_sum_zero_of_symm {u : ZMod 3 → V} (hu : IsFibre F u) : ∑ i, u i = 0 := by
  have hv := hJ.orb_fibre hFJ (hu.2.1 0)
  have hsub : univ.image (orb J (u 0)) ⊆ univ.image u := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨k, hk⟩ := hF.exists_of_isFibre hu (y := orb J (u 0) j) (by
      rw [hv.2.2 j 0]; rfl)
    exact Finset.mem_image.2 ⟨k, mem_univ _, hk.symm⟩
  have hc : ∀ {x : ZMod 3 → V}, Function.Injective x → (univ.image x).card = 3 := by
    intro x hx; rw [Finset.card_image_of_injective _ hx]; simp
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc hu.1, hc hv.1])
  have e1 : ∑ i, u i = ∑ y ∈ univ.image u, y := by
    rw [Finset.sum_image (fun a _ b _ h => hu.1 h)]
  have e2 : ∑ i, orb J (u 0) i = ∑ y ∈ univ.image (orb J (u 0)), y := by
    rw [Finset.sum_image (fun a _ b _ h => hv.1 h)]
  rw [e1, ← heq, ← e2]
  exact hJ.orb_sum _

lemma fibresCompat_of_symm {A B : Finset V} (hA : IsFibreSet F A) (hB : IsFibreSet F B)
    (hne : A ≠ B) : FibresCompat F A B := by
  obtain ⟨u, hu, hAu⟩ := hA
  obtain ⟨x, hx, hBx⟩ := hB
  set a := u 0 with ha
  set b := x 0 with hb
  have ha0 : a ≠ 0 := hu.2.1 0
  have hb0 : b ≠ 0 := hx.2.1 0
  have hFab : F a ≠ F b := by
    intro h
    apply hne
    ext y
    rw [hAu, hBx, ← hF.isFibre_iff_mem hJ hFJ hu, ← hF.isFibre_iff_mem hJ hFJ hx, h]
  have hv := hJ.orb_fibre hFJ ha0
  have hw := hJ.orb_fibre hFJ hb0
  refine ⟨orb J a, orb J b, hv, hw, ?_, ?_, ?_⟩
  · intro j
    -- the sums are orbits of `a + w j`
    have hz : ∀ i, orb J a i + orb J b (i + j) = orb J (a + orb J b j) i := by
      intro i
      rcases zmod3_cases i with rfl | rfl | rfl
      · rw [zero_add]; rfl
      · have : (1 : ZMod 3) + j = j + 1 := add_comm _ _
        rw [this, hJ.orb_succ b j]
        show J a + J (orb J b j) = J (a + orb J b j)
        rw [_root_.map_add]
      · have : (2 : ZMod 3) + j = j + 1 + 1 := by ring
        rw [this, hJ.orb_succ b (j + 1), hJ.orb_succ b j]
        show J (J a) + J (J (orb J b j)) = J (J (a + orb J b j))
        rw [_root_.map_add, _root_.map_add]
    have hz0 : a + orb J b j ≠ 0 := by
      intro h
      have : a = orb J b j := add_eq_zero_iff_eq'.1 h
      apply hFab
      rw [this]
      have := (hv.2.2 0 0)
      have h2 : F (orb J b j) = F b := by
        have := hw.2.2 j 0; exact this
      rw [h2]
    have hf := hJ.orb_fibre hFJ hz0
    have : (fun i => orb J a i + orb J b (i + j)) = orb J (a + orb J b j) := funext hz
    refine ⟨?_, fun i => ?_, fun i k => ?_⟩
    · rw [this]; exact hf.1
    · rw [hz]; exact hf.2.1 i
    · rw [hz, hz]; exact hf.2.2 i k
  · intro y
    rw [hAu, ← hF.isFibre_iff_mem hJ hFJ hu y]
    exact hF.isFibre_iff_mem hJ hFJ hv y
  · intro y
    rw [hBx, ← hF.isFibre_iff_mem hJ hFJ hx y]
    exact hF.isFibre_iff_mem hJ hFJ hw y

/-- Both conjectured properties of the source: every nonzero fibre sums to zero and any two
distinct fibres are compatible. -/
def BothProperties (F : V → W) : Prop :=
  (∀ v, IsFibre F v → ∑ i, v i = 0) ∧
    ∀ A B : Finset V, IsFibreSet F A → IsFibreSet F B → A ≠ B → FibresCompat F A B

lemma bothProperties_of_symm : BothProperties F :=
  ⟨fun _ hv => hF.fibre_sum_zero_of_symm hJ hFJ hv,
    fun _ _ hA hB hne => hF.fibresCompat_of_symm hJ hFJ hA hB hne⟩

end Triplicate

/-- **Local criterion, full form.** If one fibre `u` has more than `19 Q / 192 - 1` compatible
neighbours (`192 (N + 1) > 19 * 4 ^ m`), there is a linear map `J` with `J^2 + J + I = 0` and
`F ∘ J = F`, and both conjectured properties hold. -/
theorem local_criterion_full {F : V → W} {m : ℕ} (hF : Triplicate F m) (hm : 3 ≤ m)
    {u : ZMod 3 → V} (hu : IsFibre F u) (hbig : 19 * 4 ^ m < 192 * ((nbrs F u).card + 1)) :
    ∃ J : V →+ V, Rot J ∧ (∀ x, F (J x) = F x) ∧ Triplicate.BothProperties F := by
  obtain ⟨J, hJ, hFJ⟩ := hF.local_criterion hm hu hbig
  exact ⟨J, hJ, hFJ, hF.bothProperties_of_symm hJ hFJ⟩

/-- **Density bound.** If one of the two properties fails, every fibre has at most
`19 Q / 192 - 1` compatible neighbours. -/
theorem neighbour_bound {F : V → W} {m : ℕ} (hF : Triplicate F m) (hm : 3 ≤ m)
    (hbad : ¬ Triplicate.BothProperties F) {u : ZMod 3 → V} (hu : IsFibre F u) :
    192 * ((nbrs F u).card + 1) ≤ 19 * 4 ^ m := by
  by_contra h
  obtain ⟨-, -, -, hboth⟩ := local_criterion_full hF hm hu (not_le.1 h)
  exact hbad hboth

end symm

end Conjectures.QuadraticTriplicate
