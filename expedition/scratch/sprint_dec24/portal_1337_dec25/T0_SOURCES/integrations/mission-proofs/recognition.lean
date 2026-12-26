-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeMatrixRingRecognition.Proof_recognition.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeMatrixRingRecognition

open Prove2MeMatrixRingRecognition

namespace Prove2MeMatrixRingRecognition.Proof_recognition

lemma mem_center_iff' {R : Type*} [Ring R] (x : R) :
    x ∈ Subring.center R ↔ ¬ ∃ y : R, x * y ≠ y * x := by
  rw [Subring.mem_center_iff]
  push Not
  exact ⟨fun h y => (h y).symm, fun h y => (h y).symm⟩

lemma comm_transfer {R S : Type*} [Ring R] [Ring S] (f : Vertex R ≃ Vertex S)
    (hf : ∀ x y, adjacent x y ↔ adjacent (f x) (f y)) (x y : Vertex R) :
    x.val * y.val = y.val * x.val ↔ (f x).val * (f y).val = (f y).val * (f x).val := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have h1 := hf x y
    have h2 : f x ≠ f y := fun h => hxy (f.injective h)
    simp only [adjacent, ne_eq, hxy, h2, not_false_eq_true, true_and] at h1
    exact h1

lemma finite_of_vertex {R : Type*} [Ring R] [Finite (Vertex R)] (a : Vertex R) : Finite R := by
  have hZ : Finite (Subring.center R) := by
    refine Finite.of_injective (β := Vertex R) (fun z => ⟨a.val + z.val, ?_⟩) ?_
    · obtain ⟨y, hy⟩ := a.2
      refine ⟨y, fun h => hy ?_⟩
      have := Subring.mem_center_iff.1 z.2 y
      rw [add_mul, mul_add, this] at h
      exact add_right_cancel h
    · intro z w h
      have := congrArg Subtype.val h
      exact Subtype.ext (add_left_cancel this)
  have : (Set.univ : Set R) = (Subring.center R : Set R) ∪ {x | ∃ y, x * y ≠ y * x} := by
    ext x
    by_cases h : ∃ y, x * y ≠ y * x
    · simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, h, or_true]
    · simp only [Set.mem_univ, Set.mem_union, SetLike.mem_coe, (mem_center_iff' x).2 h, true_or]
  rw [← Set.finite_univ_iff, this]
  have h2 : Finite ({x : R | ∃ y, x * y ≠ y * x} : Set R) := inferInstanceAs (Finite (Vertex R))
  exact Set.Finite.union (Set.toFinite _) (Set.toFinite _)

lemma card_ring_eq (R : Type*) [Ring R] [Finite R] :
    Nat.card R = Nat.card (Vertex R) + Nat.card (Subring.center R) := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl (fun x : R => ∃ y, x * y ≠ y * x)), Nat.card_sum]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (mem_center_iff' x).symm)

lemma card_centralizer_eq {R : Type*} [Ring R] [Finite R] (x : Vertex R) :
    Nat.card (Subring.centralizer ({x.val} : Set R)) =
      Nat.card {y : Vertex R // x.val * y.val = y.val * x.val} + Nat.card (Subring.center R) := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl
    (fun c : Subring.centralizer ({x.val} : Set R) => ∃ y, c.val * y ≠ y * c.val)), Nat.card_sum]
  congr 1
  · refine Nat.card_congr ⟨fun c => ⟨⟨c.1.1, c.2⟩, ?_⟩, fun y => ⟨⟨y.1.1, ?_⟩, y.1.2⟩, ?_, ?_⟩
    · exact Subring.mem_centralizer_iff.1 c.1.2 _ rfl
    · rw [Subring.mem_centralizer_iff]; rintro _ rfl; exact y.2
    · intro c; rfl
    · intro c; rfl
  · refine Nat.card_congr ⟨fun c => ⟨c.1.1, (mem_center_iff' _).2 c.2⟩,
      fun y => ⟨⟨y.1, ?_⟩, (mem_center_iff' _).1 y.2⟩, ?_, ?_⟩
    · rw [Subring.mem_centralizer_iff]; rintro _ rfl; exact Subring.mem_center_iff.1 y.2 _
    · intro c; rfl
    · intro c; rfl

lemma card_centralizer_transfer {R S : Type*} [Ring R] [Ring S] [Finite R] [Finite S]
    (f : Vertex R ≃ Vertex S)
    (hf : ∀ x y, adjacent x y ↔ adjacent (f x) (f y)) (x : Vertex R) :
    Nat.card (Subring.centralizer ({x.val} : Set R)) + Nat.card (Subring.center S) =
      Nat.card (Subring.centralizer ({(f x).val} : Set S)) + Nat.card (Subring.center R) := by
  rw [card_centralizer_eq, card_centralizer_eq]
  have : Nat.card {y : Vertex R // x.val * y.val = y.val * x.val} =
      Nat.card {y : Vertex S // (f x).val * y.val = y.val * (f x).val} :=
    Nat.card_congr (f.subtypeEquiv fun y => comm_transfer f hf x y)
  omega

lemma exists_vertex_matrix (F : Type*) [Field F] (m : ℕ) (hm : 2 ≤ m) :
    ∃ y : Matrix (Fin m) (Fin m) F,
      Matrix.single (⟨0, by omega⟩ : Fin m) (⟨1, by omega⟩ : Fin m) (1 : F) * y ≠
        y * Matrix.single (⟨0, by omega⟩ : Fin m) (⟨1, by omega⟩ : Fin m) (1 : F) := by
  refine ⟨Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1, fun h => ?_⟩
  have := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
  simp [Matrix.single_mul_single_same, Matrix.single_apply] at this

lemma card_center_matrix (F : Type*) [Field F] [Finite F] (m : ℕ) (hm : 2 ≤ m) :
    Nat.card (Subring.center (Matrix (Fin m) (Fin m) F)) = Nat.card F := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective
    (fun a : F => (⟨Matrix.scalar (Fin m) a, ?_⟩ : Subring.center (Matrix (Fin m) (Fin m) F)))
    ⟨?_, ?_⟩)).symm
  · rw [Subring.mem_center_iff]
    intro g
    exact ((Matrix.scalar_commute a (fun r => Commute.all _ _) g).eq).symm
  · intro a b h
    exact Matrix.scalar_inj.1 (congrArg Subtype.val h)
  · rintro ⟨M, hM⟩
    have : M ∈ Set.center (Matrix (Fin m) (Fin m) F) := hM
    rw [Matrix.center_eq_range] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, Subtype.ext ha⟩

lemma mat_test {F : Type*} [Field F] {m : ℕ} (x : Matrix (Fin m) (Fin m) F)
    (hx : ∃ y, x * y ≠ y * x) : ∃ v φ : Fin m → F, φ ⬝ᵥ v = 0 ∧ φ ⬝ᵥ (x.mulVec v) = 1 := by
  classical
  by_cases hd : ∃ i j, i ≠ j ∧ x i j ≠ 0
  · obtain ⟨i, j, hij, h⟩ := hd
    refine ⟨Pi.single j 1, Pi.single i (x i j)⁻¹, ?_, ?_⟩
    · simp [hij]
    · simp [h]
  · push Not at hd
    by_cases he : ∃ i j, x i i ≠ x j j
    · obtain ⟨i, j, h⟩ := he
      have hij : i ≠ j := by rintro rfl; exact h rfl
      have h' : x i i - x j j ≠ 0 := sub_ne_zero.2 h
      refine ⟨Pi.single i 1 + Pi.single j 1,
        (x i i - x j j)⁻¹ • (Pi.single i 1 - Pi.single j 1), ?_, ?_⟩
      · simp [hij, hij.symm]
      · simp [Matrix.mulVec_add, sub_dotProduct, hd i j hij, hd j i hij.symm]
        field_simp
        ring
    · push Not at he
      exfalso
      obtain ⟨y, hy⟩ := hx
      apply hy
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i, Finset.sum_eq_single j,
        he i j, mul_comm]
      · intro b _ hb; rw [hd b j hb, mul_zero]
      · simp
      · intro b _ hb; rw [hd i b hb.symm, zero_mul]
      · simp

lemma mat_centralizer_card {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : 2 ≤ m)
    (x : Matrix (Fin m) (Fin m) F)
    (hx : ∃ y, x * y ≠ y * x) :
    Nat.card (Subring.centralizer ({x} : Set (Matrix (Fin m) (Fin m) F))) *
      Nat.card F ^ (2 * m - 2) ≤ Nat.card F ^ (m ^ 2) := by
  classical
  obtain ⟨v, φ, h0, h1⟩ := mat_test x hx
  let L : (Fin m → F) →+ (F × F) :=
    { toFun := fun ψ => (ψ ⬝ᵥ v, ψ ⬝ᵥ (x.mulVec v))
      map_zero' := by simp
      map_add' := by intro a b; simp [add_dotProduct] }
  have hK : Nat.card F ^ (m - 2) ≤ Nat.card L.ker := by
    have h2 := AddSubgroup.card_mul_index L.ker
    rw [AddSubgroup.index_ker] at h2
    have h3 : Nat.card L.range ≤ Nat.card F ^ 2 := by
      calc _ ≤ Nat.card (F × F) := Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = _ := by rw [Nat.card_prod, sq]
    have h4 : Nat.card (Fin m → F) = Nat.card F ^ m := by simp [Nat.card_pi]
    rw [h4] at h2
    have h5 : 0 < Nat.card F := Nat.card_pos
    have h6 : Nat.card F ^ (m-2) * Nat.card F ^ 2 ≤ Nat.card L.ker * Nat.card F ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hm, ← h2]
      exact Nat.mul_le_mul_left _ h3
    exact Nat.le_of_mul_le_mul_right h6 (by positivity)
  have hv : ∀ (c : Subring.centralizer ({x} : Set (Matrix (Fin m) (Fin m) F))), x * c.1 = c.1 * x :=
    fun c => Subring.mem_centralizer_iff.1 c.2 _ rfl
  let g : (Subring.centralizer ({x} : Set (Matrix (Fin m) (Fin m) F))) × ((Fin m → F) × L.ker) →
    Matrix (Fin m) (Fin m) F := fun p => p.1.1 + (Matrix.vecMulVec p.2.1 φ + Matrix.vecMulVec v p.2.2.1)
  have key : ∀ (a ψ : Fin m → F), ψ ⬝ᵥ v = 0 → ψ ⬝ᵥ (x.mulVec v) = 0 →
      x * (Matrix.vecMulVec a φ + Matrix.vecMulVec v ψ) = (Matrix.vecMulVec a φ + Matrix.vecMulVec v ψ) * x →
      a = 0 ∧ ψ = 0 := by
    intro a ψ p1 p2 hc
    have e1 := congrArg (fun M => Matrix.mulVec M v) hc
    simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, h0, h1, p1, p2] at e1
    have ha : a = 0 := by simpa using e1.symm
    subst ha
    have e2 := congrArg (fun M => Matrix.vecMul φ M) hc
    simp only [Matrix.zero_vecMulVec, zero_add, Matrix.mul_vecMulVec, Matrix.vecMul_vecMulVec, ← Matrix.vecMul_vecMul, h0, h1] at e2
    refine ⟨rfl, by simpa using e2⟩
  have hg : Function.Injective g := by
    rintro ⟨c, a, ψ⟩ ⟨c', a', ψ'⟩ h
    simp only [g] at h
    have e : (Matrix.vecMulVec (a - a') φ + Matrix.vecMulVec v (ψ.1 - ψ'.1)) = c'.1 - c.1 := by
      rw [Matrix.sub_vecMulVec, Matrix.vecMulVec_sub]
      rw [← sub_eq_zero] at h ⊢
      rw [← h]; abel
    have q1 := ψ.2
    have q2 := ψ'.2
    have q3 := (AddMonoidHom.mem_ker.1 (sub_mem q1 q2))
    have := key (a - a') (ψ.1 - ψ'.1) (congrArg Prod.fst q3) (congrArg Prod.snd q3) (by
      rw [e, mul_sub, sub_mul, hv, hv])
    have r1 := sub_eq_zero.1 this.1
    have r2 := Subtype.ext (sub_eq_zero.1 this.2)
    subst r1; subst r2
    have := add_right_cancel h
    rw [Subtype.ext this]
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod, Nat.card_prod] at this
  have h4 : Nat.card (Fin m → F) = Nat.card F ^ m := by simp [Nat.card_pi]
  have h5 : Nat.card (Matrix (Fin m) (Fin m) F) = Nat.card F ^ (m^2) := by
    simp [Matrix, Nat.card_pi, ← pow_mul, sq]
  rw [h4, h5] at this
  refine le_trans (Nat.mul_le_mul_left _ ?_) this
  have : 2 * m - 2 = m + (m - 2) := by omega
  rw [this, pow_add]
  exact Nat.mul_le_mul_left _ hK

lemma mat_shift {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : 2 ≤ m) :
    ∃ y : Matrix (Fin m) (Fin m) F, (∃ w, y * w ≠ w * y) ∧
      Nat.card (Subring.centralizer ({y} : Set (Matrix (Fin m) (Fin m) F))) ≤ Nat.card F ^ m := by
  classical
  let y : Matrix (Fin m) (Fin m) F := fun i j => if i.val = j.val + 1 then 1 else 0
  have h4 : Nat.card (Fin m → F) = Nat.card F ^ m := by simp [Nat.card_pi]
  have hinj : Nat.card (Subring.centralizer ({y} : Set (Matrix (Fin m) (Fin m) F))) ≤ Nat.card F ^ m := by
    rw [← h4]
    refine Nat.card_le_card_of_injective (fun c => fun i => c.1 i ⟨0, by omega⟩) ?_
    intro c c' h
    have step : ∀ (c : Subring.centralizer ({y} : Set (Matrix (Fin m) (Fin m) F))) (i : Fin m) (j : ℕ) (hj : j + 1 < m),
        c.1 i ⟨j+1, hj⟩ = ∑ k, y i k * c.1 k ⟨j, by omega⟩ := by
      intro c i j hj
      have := congrFun (congrFun (Subring.mem_centralizer_iff.1 c.2 _ rfl) i) ⟨j, by omega⟩
      rw [Matrix.mul_apply, Matrix.mul_apply] at this
      rw [this, Finset.sum_eq_single ⟨j+1, hj⟩]
      · simp [y]
      · intro b _ hb
        have : b.val ≠ j + 1 := fun h => hb (Fin.ext h)
        simp [y, this]
      · simp
    have all : ∀ (j : ℕ) (hj : j < m) (i : Fin m), c.1 i ⟨j, hj⟩ = c'.1 i ⟨j, hj⟩ := by
      intro j
      induction j with
      | zero => intro hj i; exact congrFun h i
      | succ j ih =>
        intro hj i
        rw [step, step]
        exact Finset.sum_congr rfl fun k _ => by rw [ih]
    apply Subtype.ext
    ext i j
    exact all j.1 j.2 i
  refine ⟨y, ?_, hinj⟩
  refine ⟨Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1, fun h => ?_⟩
  have := congrFun (congrFun h ⟨1, by omega⟩) ⟨0, by omega⟩
  rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne _ _ _ _ _ (by simp)] at this
  simp [y] at this

/-- counting: a map whose values are determined by `ψ` up to `W` -/
lemma count_range {R T : Type*} [AddCommGroup R] [Finite R] [Finite T] (φ : R →+ R) (ψ : R → T)
    (W : AddSubgroup R) (h : ∀ r r', ψ r = ψ r' → φ r - φ r' ∈ W) :
    Nat.card φ.range ≤ Nat.card T * Nat.card W := by
  classical
  let rep : T → R := fun t => if h : ∃ r, ψ r = t then h.choose else 0
  have hrep : ∀ r, ψ (rep (ψ r)) = ψ r := by
    intro r
    have hr : ∃ r', ψ r' = ψ r := ⟨r, rfl⟩
    simp only [rep, dif_pos hr]
    exact hr.choose_spec
  let pre : φ.range → R := fun y => y.2.choose
  have hpre : ∀ y, φ (pre y) = y.1 := fun y => y.2.choose_spec
  let g : φ.range → T × W := fun y => (ψ (pre y), ⟨φ (pre y) - φ (rep (ψ (pre y))), h _ _ (hrep _).symm⟩)
  have hg : Function.Injective g := by
    intro y y' e
    simp only [g, Prod.mk.injEq, Subtype.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [e1] at e2
    have := sub_left_injective e2
    exact Subtype.ext (by rw [← hpre y, ← hpre y', this])
  have := Nat.card_le_card_of_injective g hg
  rwa [Nat.card_prod] at this

def adHom {R : Type*} [Ring R] (x : R) : R →+ R where
  toFun r := r * x - x * r
  map_zero' := by simp
  map_add' a b := by rw [add_mul, mul_add]; abel

lemma card_adHom {R : Type*} [Ring R] [Finite R] (x : R) :
    Nat.card (Subring.centralizer ({x} : Set R)) * Nat.card (adHom x).range = Nat.card R := by
  have h2 := AddSubgroup.card_mul_index (adHom x).ker
  rw [AddSubgroup.index_ker] at h2
  rw [← h2]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
  rw [Subring.mem_centralizer_iff, AddMonoidHom.mem_ker]
  change _ ↔ r * x - x * r = 0
  rw [sub_eq_zero]
  simp [eq_comm]

lemma card_centralizer_quot {R S : Type*} [Ring R] [Finite R] [Ring S] [Finite S] (π : R →+* S)
    (hπ : Function.Surjective π) (y : R) :
    Nat.card (Subring.centralizer ({π y} : Set S)) ≤ Nat.card (Subring.centralizer ({y} : Set R)) := by
  have h1 := card_adHom y
  have h2 := card_adHom (π y)
  have h3 := AddSubgroup.card_mul_index π.toAddMonoidHom.ker
  rw [AddSubgroup.index_ker] at h3
  have h4 : Nat.card π.toAddMonoidHom.range = Nat.card S := by
    rw [AddMonoidHom.range_eq_top.2 hπ]; exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  rw [h4] at h3
  have h5 : Nat.card (adHom y).range ≤ Nat.card (adHom (π y)).range * Nat.card π.toAddMonoidHom.ker := by
    refine count_range (adHom y) (fun r => (⟨π (adHom y r), π r, by simp [adHom]⟩ : (adHom (π y)).range)) _ ?_
    intro r r' h
    have := congrArg Subtype.val h
    rw [AddMonoidHom.mem_ker, map_sub]
    exact sub_eq_zero.2 this
  have p1 : 0 < Nat.card (adHom y).range := Nat.card_pos
  have p2 : 0 < Nat.card (adHom (π y)).range := Nat.card_pos
  have p3 : 0 < Nat.card π.toAddMonoidHom.ker := Nat.card_pos
  by_contra hc
  push Not at hc
  have : Nat.card (Subring.centralizer ({y} : Set R)) * Nat.card (adHom y).range <
      Nat.card (Subring.centralizer ({π y} : Set S)) *
        (Nat.card (adHom (π y)).range * Nat.card π.toAddMonoidHom.ker) :=
    Nat.mul_lt_mul_of_lt_of_le hc h5 (by positivity)
  rw [h1, ← mul_assoc, h2, ← h3, mul_comm] at this
  exact lt_irrefl _ this

lemma num_final {q A m n : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h1 : q ^ (2 * m - 2) ≤ A ^ (2 * n - 2)) (h2 : A ^ n ≤ q ^ m) (h3 : A ^ (n ^ 2) ≤ q ^ (m ^ 2)) :
    n = m ∧ A = q := by
  have h1' : q ^ (m - 1) ≤ A ^ (n - 1) := by
    have e1 : 2 * m - 2 = (m - 1) * 2 := by omega
    have e2 : 2 * n - 2 = (n - 1) * 2 := by omega
    rw [e1, e2, pow_mul, pow_mul] at h1
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
  have hAq : A ≤ q := by
    have : A * q ^ (m - 1) ≤ q * q ^ (m - 1) := by
      calc A * q ^ (m-1) ≤ A * A ^ (n-1) := Nat.mul_le_mul_left _ h1'
        _ = A ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        _ ≤ q ^ m := h2
        _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have hnm : m ≤ n := by
    have : q ^ (m-1) ≤ q ^ (n-1) := h1'.trans (Nat.pow_le_pow_left hAq _)
    have := (Nat.pow_le_pow_iff_right (by omega)).1 this
    omega
  have hmn : n ≤ m := by
    have a1 : q ^ ((m-1) * n^2) ≤ q ^ (m^2 * (n-1)) := by
      calc _ = (q ^ (m-1)) ^ (n^2) := pow_mul _ _ _
        _ ≤ (A ^ (n-1)) ^ (n^2) := Nat.pow_le_pow_left h1' _
        _ = (A ^ (n^2)) ^ (n-1) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (q ^ (m^2)) ^ (n-1) := Nat.pow_le_pow_left h3 _
        _ = _ := by rw [← pow_mul]
    have a2 := (Nat.pow_le_pow_iff_right (by omega)).1 a1
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 2 := ⟨m-2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = b + (a+2) := ⟨n-(a+2), by omega⟩
    have e1 : a + 2 - 1 = a + 1 := by omega
    have e2 : b + (a + 2) - 1 = b + a + 1 := by omega
    rw [e1, e2] at a2
    by_contra hc
    have hb : 1 ≤ b := by omega
    have e : (a+1)*(b+(a+2))^2 + b = (a+2)^2*(b+a+1) + b*((a+1)*(b+a+1)) := by ring
    have e' : b*2 ≤ b*((a+1)*(b+a+1)) := Nat.mul_le_mul_left _ (by nlinarith)
    linarith
  have : n = m := le_antisymm hmn hnm
  subst this
  exact ⟨rfl, le_antisymm hAq ((Nat.pow_le_pow_iff_left (by omega)).1 h1')⟩

def pe {v : ℕ} {d : Fin v → ℕ} {E : Fin v → Type*} [∀ i, Field (E i)] (i : Fin v) (a b : Fin (d i)) :
    ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i) := Pi.single i (Matrix.single a b 1)

lemma pe_mul_same {v : ℕ} {d : Fin v → ℕ} {E : Fin v → Type*} [∀ i, Field (E i)] (i : Fin v) (a b c : Fin (d i)) :
    (pe i a b : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i)) * pe i b c = pe i a c := by
  rw [pe, pe, ← Pi.single_mul]; simp [pe]

lemma pe_complete {v : ℕ} {d : Fin v → ℕ} {E : Fin v → Type*} [∀ i, Field (E i)] :
    CompleteOrthogonalIdempotents
      (fun α : (Σ i, Fin (d i)) => (pe α.1 α.2 α.2 : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i))) := by
  classical
  refine ⟨⟨fun α => pe_mul_same _ _ _ _, ?_⟩, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    funext k
    change (pe i a a : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i)) k * (pe j b b : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i)) k = 0
    by_cases h1 : k = i
    · subst h1
      by_cases h2 : k = j
      · subst h2
        have : a ≠ b := by rintro rfl; exact h rfl
        simp [pe, this]
      · simp [pe, h2]
    · simp [pe, h1]
  · rw [Fintype.sum_sigma]
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · rw [Finset.sum_apply]
      simp only [pe, Pi.single_eq_same]
      ext s t
      rw [Matrix.sum_apply]
      by_cases hst : s = t
      · subst hst; simp [Matrix.single_apply]
      · simp only [Pi.one_apply, Matrix.one_apply_ne hst]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Matrix.single_apply, if_neg]; rintro ⟨rfl, h⟩; exact hst h
    · intro j _ hj
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [pe, hj.symm]
    · simp

lemma mul_pe_zero {v : ℕ} {d : Fin v → ℕ} {E : Fin v → Type*} [∀ i, Field (E i)] (i : Fin v) (a : Fin (d i))
   (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i)) (h : ∀ t, M i t a = 0) : M * pe i a a = 0 := by
  funext k
  by_cases hk : k = i
  · subst hk
    ext s t
    simp only [Pi.mul_apply, pe, Pi.single_eq_same, Pi.zero_apply, Matrix.zero_apply]
    by_cases ht : t = a
    · subst ht; simp [h]
    · simp [Matrix.mul_single_apply_of_ne, ht]
  · simp [pe, hk]

lemma pe_mul_zero {v : ℕ} {d : Fin v → ℕ} {E : Fin v → Type*} [∀ i, Field (E i)] (i : Fin v) (a : Fin (d i))
   (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i)) (h : ∀ t, M i a t = 0) : pe i a a * M = 0 := by
  funext k
  by_cases hk : k = i
  · subst hk
    ext s t
    simp only [Pi.mul_apply, pe, Pi.single_eq_same, Pi.zero_apply, Matrix.zero_apply]
    by_cases ht : s = a
    · subst ht; simp [h]
    · simp [Matrix.single_mul_apply_of_ne, ht]
  · simp [pe, hk]

lemma eigen_exists {E V : Type*} [Field E] [Finite E] [AddCommGroup V] [Nontrivial V]
    (ρ : E →+* AddMonoid.End V) (l : AddMonoid.End V) (hc : ∀ a, Commute (ρ a) l)
    (hl : l ^ (Nat.card E) = l) : ∃ ζ : E, ∃ x : V, x ≠ 0 ∧ l x = ρ ζ x := by
  classical
  haveI := Fintype.ofFinite E
  by_contra hcon
  push Not at hcon
  let Ψ := Polynomial.eval₂RingHom' ρ l hc
  have hX : Ψ Polynomial.X = l := by simp [Ψ, Polynomial.eval₂RingHom']
  have hC : ∀ a, Ψ (Polynomial.C a) = ρ a := by intro a; simp [Ψ, Polynomial.eval₂RingHom']
  have hs : ∀ s : Finset E, ∀ x : V, Ψ (∏ ζ ∈ s, (Polynomial.X - Polynomial.C ζ)) x = 0 → x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x hx; simpa using hx
    | insert a s ha ih =>
      intro x hx
      rw [Finset.prod_insert ha, map_mul, map_sub, hX, hC] at hx
      apply ih
      by_contra h0
      apply hcon a _ h0
      exact sub_eq_zero.1 hx
  have hP : (∏ ζ : E, (Polynomial.X - Polynomial.C ζ)) = Polynomial.X ^ Fintype.card E - Polynomial.X := by
    have hmon : (Polynomial.X ^ Fintype.card E - Polynomial.X : Polynomial E).Monic :=
      Polynomial.monic_X_pow_sub (by simpa using Fintype.one_lt_card)
    have h2 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by
      rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]; rfl)
    rw [FiniteField.roots_X_pow_card_sub_X] at h2
    exact h2
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  apply hx
  apply hs Finset.univ
  rw [hP, map_sub, map_pow, hX, ← Nat.card_eq_fintype_card, hl, sub_self]
  rfl

/-- Transport unit: moving from block index `a` to `b` loses nothing. -/
lemma unit_lift {R : Type*} [Ring R] {v : ℕ} {d : Fin v → ℕ} {E : Fin v → Type*} [∀ i, Field (E i)]
    (π : R →+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i)) (hπ : Function.Surjective π)
    (hnil : ∀ j, π j = 0 → IsNilpotent j)
    (e : (Σ i, Fin (d i)) → R) (he : CompleteOrthogonalIdempotents e)
    (hpe : ∀ α, π (e α) = pe α.1 α.2 α.2) (i : Fin v) (a b : Fin (d i)) :
    ∃ T : R, e ⟨i, a⟩ * T = T ∧ T * e ⟨i, b⟩ = T ∧
      ∀ w, w * e ⟨i, a⟩ = w → w * T = 0 → w = 0 := by
  obtain ⟨T0, hT0⟩ := hπ (pe i a b)
  obtain ⟨T1, hT1⟩ := hπ (pe i b a)
  have ha : e ⟨i, a⟩ * e ⟨i, a⟩ = e ⟨i, a⟩ := he.idem _
  have hb : e ⟨i, b⟩ * e ⟨i, b⟩ = e ⟨i, b⟩ := he.idem _
  refine ⟨e ⟨i, a⟩ * T0 * e ⟨i, b⟩, by simp only [← mul_assoc, ha], by simp only [mul_assoc, hb], ?_⟩
  intro w hw h0
  set j := e ⟨i, a⟩ * T0 * e ⟨i, b⟩ * T1 - e ⟨i, a⟩ with hj
  have hjn : IsNilpotent j := by
    apply hnil
    rw [hj, map_sub, map_mul, map_mul, map_mul, hpe, hpe, hT0, hT1]
    simp only [pe_mul_same, sub_self]
  have h1 : w * (1 + j) = 0 := by
    have : w * (1 + j) = (w * (e ⟨i, a⟩ * T0 * e ⟨i, b⟩)) * T1 + (w - w * e ⟨i, a⟩) := by
      rw [hj]; noncomm_ring
    rw [this, h0, hw]; simp
  exact (hjn.isUnit_one_add.mul_left_eq_zero).1 h1

lemma core_same {R : Type*} [Ring R] [Finite R] {v : ℕ} {d : Fin v → ℕ} {E : Fin v → Type*}
    [∀ i, Field (E i)] [∀ i, Finite (E i)]
    (π : R →+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i)) (hπ : Function.Surjective π)
    (e : (Σ i, Fin (d i)) → R) (he : CompleteOrthogonalIdempotents e)
    (hpe : ∀ α, π (e α) = pe α.1 α.2 α.2) (i : Fin v) (a b : Fin (d i)) (hab : a ≠ b)
    (V : AddSubgroup R) (hV0 : ∃ x ∈ V, x ≠ 0) (hVl : ∀ r x, x ∈ V → r * e ⟨i, a⟩ = e ⟨i, a⟩ * r → r * x ∈ V)
    (hVr : ∀ r x, x ∈ V → r * e ⟨i, b⟩ = e ⟨i, b⟩ * r → x * r ∈ V)
    (hVe : ∀ x ∈ V, e ⟨i, a⟩ * x = x ∧ x * e ⟨i, b⟩ = x)
    (hJl : ∀ j x, π j = 0 → x ∈ V → j * x = 0) (hJr : ∀ j x, π j = 0 → x ∈ V → x * j = 0) :
    ∃ x ∈ V, x ≠ 0 ∧ Nat.card (adHom x).range ≤ Nat.card (E i) ^ (2 * d i - 2) := by
  classical
  haveI : ∀ i, Fintype (E i) := fun i => Fintype.ofFinite _
  -- congruence
  have cl : ∀ r r' x, π r = π r' → x ∈ V → r * x = r' * x := by
    intro r r' x h hx
    have := hJl (r - r') x (by rw [map_sub, h, sub_self]) hx
    rw [sub_mul] at this; exact sub_eq_zero.1 this
  have cr : ∀ r r' x, π r = π r' → x ∈ V → x * r = x * r' := by
    intro r r' x h hx
    have := hJr (r - r') x (by rw [map_sub, h, sub_self]) hx
    rw [mul_sub] at this; exact sub_eq_zero.1 this
  let sc : E i → ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i) := fun c => Pi.single i (Matrix.scalar (Fin (d i)) c)
  have sc_mul : ∀ c c', sc (c * c') = sc c * sc c' := by
    intro c c'; simp only [sc]; rw [← Pi.single_mul, map_mul]
  have sc_add : ∀ c c', sc (c + c') = sc c + sc c' := by
    intro c c'; simp only [sc]; rw [← Pi.single_add, map_add]
  have sc_pe : ∀ c (a : Fin (d i)), sc c * pe i a a = pe i a a * sc c := by
    intro c a; simp only [sc, pe]; rw [← Pi.single_mul, ← Pi.single_mul]
    congr 1
    exact (Matrix.scalar_commute c (fun r => Commute.all _ _) _).eq
  have sc_one : ∀ (a : Fin (d i)), sc 1 * pe i a a = pe i a a := by
    intro a; simp only [sc, pe]; rw [← Pi.single_mul, map_one, one_mul]
  have sc_zero : sc 0 = 0 := by simp [sc]
  choose t ht using fun c => hπ (sc c)
  have memL : ∀ c x, x ∈ V → t c * x ∈ V := by
    intro c x hx
    have h1 : t c * x = (e ⟨i,a⟩ * t c * e ⟨i,a⟩) * x := by
      rw [mul_assoc, (hVe x hx).1]
      conv_lhs => rw [← (hVe x hx).1, ← mul_assoc]
      apply cl _ _ _ _ hx
      rw [map_mul, map_mul, hpe, ht, sc_pe]
    rw [h1]
    apply hVl _ _ hx
    have ha : e ⟨i, a⟩ * e ⟨i, a⟩ = e ⟨i, a⟩ := he.idem _
    simp only [mul_assoc, ha]; simp only [← mul_assoc, ha]
  have memR : ∀ c x, x ∈ V → x * t c ∈ V := by
    intro c x hx
    have h1 : x * t c = x * (e ⟨i,b⟩ * t c * e ⟨i,b⟩) := by
      rw [mul_assoc, ← mul_assoc x, (hVe x hx).2]
      conv_lhs => rw [← (hVe x hx).2, mul_assoc]
      apply cr _ _ _ _ hx
      rw [map_mul, map_mul, hpe, ht, sc_pe]
    rw [h1]
    apply hVr _ _ hx
    have ha : e ⟨i, b⟩ * e ⟨i, b⟩ = e ⟨i, b⟩ := he.idem _
    simp only [mul_assoc, ha]; simp only [← mul_assoc, ha]
  have rone : ∀ x ∈ V, x * t 1 = x := by
    intro x hx
    conv_lhs => rw [← (hVe x hx).2, mul_assoc]
    conv_rhs => rw [← (hVe x hx).2]
    apply cr _ _ _ _ hx
    rw [map_mul, hpe, ht, ← sc_pe, sc_one]
  have lone : ∀ x ∈ V, t 1 * x = x := by
    intro x hx
    conv_lhs => rw [← (hVe x hx).1, ← mul_assoc]
    conv_rhs => rw [← (hVe x hx).1]
    apply cl _ _ _ _ hx
    rw [map_mul, hpe, ht, sc_one]
  let ρ : E i →+* AddMonoid.End V :=
    { toFun := fun c => { toFun := fun x => ⟨x.1 * t c, memR c _ x.2⟩
                          map_zero' := by ext; simp
                          map_add' := by intro x y; ext; simp [add_mul] }
      map_one' := by ext x; exact rone _ x.2
      map_zero' := by
        ext x
        change x.1 * t 0 = 0
        exact hJr _ _ (by rw [ht, sc_zero]) x.2
      map_mul' := by
        intro c c'
        ext x
        change x.1 * t (c * c') = x.1 * t c' * t c
        rw [mul_assoc]
        exact cr _ _ _ (by rw [map_mul, ht, ht, ht, mul_comm, sc_mul]) x.2
      map_add' := by
        intro c c'
        ext x
        change x.1 * t (c + c') = x.1 * t c + x.1 * t c'
        rw [← mul_add]
        exact cr _ _ _ (by rw [map_add, ht, ht, ht, sc_add]) x.2 }
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := (E i)ˣ)
  let l : AddMonoid.End V := { toFun := fun x => ⟨t θ * x.1, memL _ _ x.2⟩
                               map_zero' := by ext; simp
                               map_add' := by intro x y; ext; simp [mul_add] }
  have tpow : ∀ (c : E i) (n : ℕ), 1 ≤ n → π (t c ^ n) = sc (c ^ n) := by
    intro c n hn
    induction n, hn using Nat.le_induction with
    | base => rw [pow_one, pow_one, ht]
    | succ n _ ih => rw [pow_succ, pow_succ, map_mul, ih, ht, sc_mul]
  have lpow : ∀ (n : ℕ) (x : V), ((l ^ n) x).1 = t θ ^ n * x.1 := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, pow_succ, mul_assoc]
      exact ih (l x)
  haveI : Nontrivial V := by
    obtain ⟨x, hx, h0⟩ := hV0
    exact ⟨⟨⟨x, hx⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨ζ, x, hx0, hx⟩ := eigen_exists ρ l
    (by intro c; ext x; change (t θ * x.1) * t c = t θ * (x.1 * t c); rw [mul_assoc])
    (by
      ext x
      rw [lpow]
      change _ = t θ * x.1
      apply cl _ _ _ _ x.2
      rw [tpow _ _ Nat.card_pos, ht, Nat.card_eq_fintype_card, FiniteField.pow_card])
  have hx' : t θ * x.1 = x.1 * t ζ := congrArg Subtype.val hx
  have hσ : ∀ c, ∃ c', t c * x.1 = x.1 * t c' := by
    intro c
    by_cases hc : c = 0
    · subst hc
      exact ⟨0, by rw [hJl _ _ (by rw [ht, sc_zero]) x.2, hJr _ _ (by rw [ht, sc_zero]) x.2]⟩
    · obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.2 (hθ (Units.mk0 c hc)))
      have hn' : (θ : E i) ^ n = c := by
        have := congrArg Units.val hn
        simpa using this
      have key : ∀ n : ℕ, t θ ^ n * x.1 = x.1 * t ζ ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, mul_assoc, hx', ← mul_assoc, ih, mul_assoc, ← pow_succ]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        have : c = 1 := by rw [← hn', pow_zero]
        subst this
        exact ⟨1, by rw [rone _ x.2, lone _ x.2]⟩
      · refine ⟨ζ ^ n, ?_⟩
        rw [cl (t c) (t θ ^ n) _ (by rw [tpow _ _ h0, ht, hn']) x.2, key,
          cr (t ζ ^ n) (t (ζ ^ n)) _ (by rw [tpow _ _ h0, ht]) x.2]
  choose σ hσ using hσ
  refine ⟨x.1, x.2, fun h => hx0 (Subtype.ext h), ?_⟩
  let ψ : R → ({s : Fin (d i) // s ≠ a} → E i) × ({s : Fin (d i) // s ≠ a ∧ s ≠ b} → E i) × E i :=
    fun r => (fun s => π r i s.1 a, fun s => π r i b s.1, π r i b b - σ (π r i a a))
  have hcount := count_range (adHom x.1) ψ ⊥ (by
    intro r r' h
    simp only [ψ, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [AddSubgroup.mem_bot, ← map_sub]
    change (r - r') * x.1 - x.1 * (r - r') = 0
    have hπsub : ∀ s t, π (r - r') i s t = π r i s t - π r' i s t := by intro s t; rw [map_sub]; rfl
    have k1 : (r - r') * x.1 = t (π r i a a - π r' i a a) * x.1 := by
      conv_lhs => rw [← (hVe _ x.2).1, ← mul_assoc]
      conv_rhs => rw [← (hVe _ x.2).1, ← mul_assoc]
      apply cl _ _ _ _ x.2
      rw [map_mul, map_mul, hpe, ht, ← sub_eq_zero, ← sub_mul]
      apply mul_pe_zero
      intro s
      change π (r - r') i s a - sc _ i s a = 0
      by_cases hs : s = a
      · rw [hs, hπsub]; simp [sc]
      · have := congrFun h1 ⟨s, hs⟩
        simp only at this
        rw [hπsub, this]; simp [sc, hs]
    have k2 : x.1 * (r - r') = x.1 * t (π r i b b - π r' i b b) := by
      conv_lhs => rw [← (hVe _ x.2).2, mul_assoc]
      conv_rhs => rw [← (hVe _ x.2).2, mul_assoc]
      apply cr _ _ _ _ x.2
      rw [map_mul, map_mul, hpe, ht, ← sub_eq_zero, ← mul_sub]
      apply pe_mul_zero
      intro s
      change π (r - r') i b s - sc _ i b s = 0
      by_cases hs : s = b
      · rw [hs, hπsub]; simp [sc]
      · by_cases hs' : s = a
        · subst hs'
          have := congrFun h1 ⟨b, hab.symm⟩
          simp only at this
          rw [hπsub, this]; simp [sc, hab.symm]
        · have := congrFun h2 ⟨s, hs', hs⟩
          simp only at this
          rw [hπsub, this]; simp [sc, Ne.symm hs]
    have k3 : t (π r i a a - π r' i a a) * x.1 = x.1 * t (π r i b b - π r' i b b) := by
      have e1 : t (π r i a a - π r' i a a) * x.1 = t (π r i a a) * x.1 - t (π r' i a a) * x.1 := by
        rw [← sub_mul]; apply cl _ _ _ _ x.2
        rw [map_sub, ht, ht, ht, eq_sub_iff_add_eq, ← sc_add, sub_add_cancel]
      have e2 : ∀ c c', x.1 * t c - x.1 * t c' = x.1 * t (c - c') := by
        intro c c'
        rw [← mul_sub]; apply cr _ _ _ _ x.2
        rw [map_sub, ht, ht, ht, eq_comm, eq_sub_iff_add_eq, ← sc_add, sub_add_cancel]
      rw [e1, hσ, hσ, e2]
      congr 2
      linear_combination (-1 : E i) * h3
    rw [k1, k2, k3, sub_self])
  refine hcount.trans (le_of_eq ?_)
  have c1 : Nat.card {s : Fin (d i) // s ≠ a} = d i - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]; simp
  have c2 : Nat.card {s : Fin (d i) // s ≠ a ∧ s ≠ b} = d i - 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : (Finset.univ.filter fun s : Fin (d i) => s ≠ a ∧ s ≠ b) = (Finset.univ.erase a).erase b := by
      ext s; simp [and_comm]
    rw [this, Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (by simp)]
    simp; omega
  have hd : 2 ≤ d i := by
    have := a.2; have := b.2
    have : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    omega
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, c1, c2, AddSubgroup.card_bot, mul_one,
    ← pow_succ, ← pow_add]
  congr 1; omega

lemma core_exists {R : Type*} [Ring R] [Finite R] {v : ℕ} {d : Fin v → ℕ} {E : Fin v → Type*}
    [∀ i, Field (E i)] [∀ i, Finite (E i)]
    (π : R →+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i)) (hπ : Function.Surjective π)
    (hnil : ∀ j, π j = 0 → IsNilpotent j)
    (I K : AddSubgroup R) (hIl : ∀ r x, x ∈ I → r * x ∈ I) (hIr : ∀ r x, x ∈ I → x * r ∈ I)
    (hKr : ∀ r x, x ∈ K → x * r ∈ K)
    (hI : ∃ x ∈ I, x ∉ Subring.center R) (hK : ∀ x ∈ K, x ∈ Subring.center R)
    (hJl : ∀ j x, π j = 0 → x ∈ I → j * x ∈ K) (hJr : ∀ j x, π j = 0 → x ∈ I → x * j ∈ K) :
    ∃ x, x ∉ Subring.center R ∧
      ((∃ i j, i ≠ j ∧ Nat.card (adHom x).range ≤
          (Nat.card (E i) ^ d i * Nat.card (E j) ^ d j) * Nat.card K) ∨
       (∃ i, Nat.card (adHom x).range ≤ Nat.card (E i) ^ d i * Nat.card K) ∨
       (∃ i, 2 ≤ d i ∧ Nat.card (adHom x).range ≤ Nat.card (E i) ^ (2 * d i - 2))) := by
  classical
  obtain ⟨e, he, hpe⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker π
    (fun x hx => hnil x hx) (pe_complete (E := E)) (fun i => hπ _)
  have hpe : ∀ α, π (e α) = pe α.1 α.2 α.2 := fun α => congrFun hpe α
  have hid : ∀ α, e α * e α = e α := fun α => he.idem α
  have hort : ∀ α β, α ≠ β → e α * e β = 0 := fun α β h => he.ortho h
  obtain ⟨x0, hx0, hx0c⟩ := hI
  have hex : ∃ α β, e α * x0 * e β ∉ Subring.center R := by
    by_contra h
    push Not at h
    apply hx0c
    have : x0 = ∑ α, ∑ β, e α * x0 * e β := by
      simp_rw [← Finset.mul_sum, he.complete, mul_one, ← Finset.sum_mul, he.complete, one_mul]
    rw [this]
    exact Subring.sum_mem _ fun α _ => Subring.sum_mem _ fun β _ => h α β
  obtain ⟨⟨i, a⟩, ⟨j, b⟩, hx⟩ := hex
  set x := e ⟨i, a⟩ * x0 * e ⟨j, b⟩ with hxdef
  have hxI : x ∈ I := hIr _ _ (hIl _ _ hx0)
  have xa : e ⟨i, a⟩ * x = x := by rw [hxdef]; simp only [← mul_assoc, hid]
  have xb : x * e ⟨j, b⟩ = x := by rw [hxdef]; simp only [mul_assoc, hid]
  have hmem : ∀ ρ, (∀ t, π ρ i t a = 0) → (∀ t, π ρ j b t = 0) → adHom x ρ ∈ K := by
    intro ρ h1 h2
    change ρ * x - x * ρ ∈ K
    apply K.sub_mem
    · rw [← xa, ← mul_assoc]
      apply hJl _ _ _ hxI
      rw [map_mul, hpe]; exact mul_pe_zero _ _ _ h1
    · rw [← xb, mul_assoc]
      apply hJr _ _ _ hxI
      rw [map_mul, hpe]; exact pe_mul_zero _ _ _ h2
  by_cases hij : i = j
  swap
  · refine ⟨x, hx, Or.inl ⟨i, j, hij, ?_⟩⟩
    refine (count_range (adHom x) (fun r => ((fun t => π r i t a), (fun t => π r j b t)) :
      R → (Fin (d i) → E i) × (Fin (d j) → E j)) K ?_).trans (le_of_eq ?_)
    · intro r r' h
      rw [← map_sub]
      simp only [Prod.mk.injEq] at h
      apply hmem
      · intro t; rw [map_sub]; exact sub_eq_zero.2 (congrFun h.1 t)
      · intro t; rw [map_sub]; exact sub_eq_zero.2 (congrFun h.2 t)
    · rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  subst hij
  by_cases hd : 2 ≤ d i
  swap
  · have hsub : ∀ t : Fin (d i), t = a := by
      intro t; have := t.2; have := a.2; exact Fin.ext (by omega)
    have hba : b = a := hsub b
    subst hba
    refine ⟨x, hx, Or.inr (Or.inl ⟨i, ?_⟩)⟩
    refine (count_range (adHom x) (fun r => (fun t => π r i t b) :
      R → (Fin (d i) → E i)) K ?_).trans (le_of_eq ?_)
    · intro r r' h
      rw [← map_sub]
      have : ∀ t, π (r - r') i t b = 0 := by
        intro t; rw [map_sub]; exact sub_eq_zero.2 (congrFun h t)
      apply hmem _ this
      intro t; rw [hsub t]; exact this b
    · rw [Nat.card_fun, Nat.card_fin]
  -- block of size at least two
  have hother : ∀ a : Fin (d i), ∃ b, b ≠ a := by
    intro a
    haveI : Nontrivial (Fin (d i)) := Fin.nontrivial_iff_two_le.2 hd
    exact exists_ne a
  have hKk : ∀ c ∈ K, ∀ a, c * e ⟨i, a⟩ = 0 := by
    intro c hc a
    obtain ⟨b, hb⟩ := hother a
    obtain ⟨T, T1, T2, T3⟩ := unit_lift π hπ hnil e he hpe i a b
    apply T3 _ (by rw [mul_assoc, hid])
    rw [mul_assoc, T1]
    have h1 := Subring.mem_center_iff.1 (hK _ (hKr T _ hc)) (e ⟨i, b⟩)
    have h2 := Subring.mem_center_iff.1 (hK _ hc) (e ⟨i, b⟩)
    rw [mul_assoc, T2, ← mul_assoc, h2, ← T1, mul_assoc, ← mul_assoc (e ⟨i, b⟩),
      hort _ _ (by simp [hb]), zero_mul, mul_zero, T1] at h1
    exact h1.symm
  have hoff : ∃ a b : Fin (d i), a ≠ b ∧ ∃ x ∈ I, x ≠ 0 ∧ e ⟨i, a⟩ * x = x ∧ x * e ⟨i, b⟩ = x := by
    have hxne : x ≠ 0 := fun h => hx (by rw [h]; exact Subring.zero_mem _)
    by_cases hab : a = b
    · subst hab
      obtain ⟨b, hb⟩ := hother a
      obtain ⟨T, T1, T2, T3⟩ := unit_lift π hπ hnil e he hpe i a b
      exact ⟨a, b, hb.symm, x * T, hIr _ _ hxI, fun h => hxne (T3 _ xb h),
        by rw [← mul_assoc, xa], by rw [mul_assoc, T2]⟩
    · exact ⟨a, b, hab, x, hxI, hxne, xa, xb⟩
  obtain ⟨a, b, hab, x1, hx1, hx1n, x1a, x1b⟩ := hoff
  let V : AddSubgroup R :=
    { carrier := {x | x ∈ I ∧ e ⟨i, a⟩ * x = x ∧ x * e ⟨i, b⟩ = x}
      zero_mem' := ⟨I.zero_mem, by simp, by simp⟩
      add_mem' := by
        rintro x y ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
        exact ⟨I.add_mem h1 g1, by rw [mul_add, h2, g2], by rw [add_mul, h3, g3]⟩
      neg_mem' := by
        rintro x ⟨h1, h2, h3⟩
        exact ⟨I.neg_mem h1, by rw [mul_neg, h2], by rw [neg_mul, h3]⟩ }
  obtain ⟨y, hyV, hy0, hyc⟩ := core_same π hπ e he hpe i a b hab V ⟨x1, ⟨hx1, x1a, x1b⟩, hx1n⟩
    (by
      rintro r x ⟨h1, h2, h3⟩ hr
      exact ⟨hIl _ _ h1, by rw [← mul_assoc, ← hr, mul_assoc, h2], by rw [mul_assoc, h3]⟩)
    (by
      rintro r x ⟨h1, h2, h3⟩ hr
      exact ⟨hIr _ _ h1, by rw [← mul_assoc, h2], by rw [mul_assoc, hr, ← mul_assoc, h3]⟩)
    (fun x hx => hx.2)
    (by
      rintro j x hj ⟨h1, h2, h3⟩
      have := hKk _ (hJl j x hj h1) b
      rwa [mul_assoc, h3] at this)
    (by
      rintro j x hj ⟨h1, h2, h3⟩
      have := hKk _ (hJr j x hj h1) a
      rwa [← Subring.mem_center_iff.1 (hK _ (hJr j x hj h1)), ← mul_assoc, h2] at this)
  refine ⟨y, fun hyZ => hy0 ?_, Or.inr (Or.inr ⟨i, hd, hyc⟩)⟩
  have := Subring.mem_center_iff.1 hyZ (e ⟨i, a⟩)
  rw [hyV.2.1, ← hyV.2.2, mul_assoc, hort _ _ (by simp [hab.symm]), mul_zero] at this
  exact hyV.2.2.symm.trans this

/-- Selecting the last noncentral power of the kernel. -/
lemma core_ideal {R : Type*} [Ring R] [Finite R] {S : Type*} [Ring S]
    (π : R →+* S) (hN : ∃ N, (RingHom.ker π) ^ N = ⊥) (hnc : ∃ x : R, x ∉ Subring.center R) :
    ∃ I K : AddSubgroup R, (∀ r x, x ∈ I → r * x ∈ I) ∧ (∀ r x, x ∈ I → x * r ∈ I) ∧
      (∀ r x, x ∈ K → x * r ∈ K) ∧ (∃ x ∈ I, x ∉ Subring.center R) ∧
      (∀ x ∈ K, x ∈ Subring.center R) ∧ (∀ x ∈ K, π x = 0) ∧
      (∀ j x, π j = 0 → x ∈ I → j * x ∈ K) ∧ (∀ j x, π j = 0 → x ∈ I → x * j ∈ K) := by
  classical
  have hP : ∃ N, ∀ x ∈ (RingHom.ker π) ^ N, x ∈ Subring.center R := by
    obtain ⟨N, h⟩ := hN
    refine ⟨N, fun x hx => ?_⟩
    rw [h] at hx
    rw [(Submodule.mem_bot R).1 hx]; exact Subring.zero_mem _
  have h1 := Nat.find_spec hP
  have h0 : Nat.find hP ≠ 0 := by
    intro h
    rw [h] at h1
    obtain ⟨x, hx⟩ := hnc
    exact hx (h1 x (by
      rw [Submodule.pow_zero, Submodule.one_eq_span]
      exact Submodule.mem_span_singleton.2 ⟨x, by simp⟩))
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h2 : ∃ x ∈ (RingHom.ker π) ^ s, x ∉ Subring.center R := by
    have := Nat.find_min hP (m := s) (by omega)
    push Not at this
    exact this
  rw [hs] at h1
  refine ⟨((RingHom.ker π) ^ s).toAddSubgroup, ((RingHom.ker π) ^ (s+1)).toAddSubgroup, ?_, ?_, ?_, h2, h1, ?_, ?_, ?_⟩
  · intro r x hx; exact Ideal.mul_mem_left _ r hx
  · intro r x hx; exact Ideal.mul_mem_right r _ hx
  · intro r x hx; exact Ideal.mul_mem_right r _ hx
  · intro x hx; exact (Ideal.pow_le_self (Nat.succ_ne_zero s)) hx
  · intro j x hj hx
    change j * x ∈ (RingHom.ker π) ^ (s+1)
    rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hj hx
  · intro j x hj hx
    change x * j ∈ (RingHom.ker π) ^ (s+1)
    rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul hx hj

lemma exists_quot (R : Type u) [Ring R] [Finite R] :
    ∃ (v : ℕ) (d : Fin v → ℕ) (E : Fin v → Type u) (_ : ∀ i, Field (E i)) (_ : ∀ i, Finite (E i))
      (π : R →+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i)),
      Function.Surjective π ∧ (∃ N, (RingHom.ker π) ^ N = ⊥) ∧ ∀ i, 1 ≤ d i := by
  classical
  obtain ⟨v, D, d, hD, hd, ⟨f⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ Ring.jacobson R)
  haveI : Finite (R ⧸ Ring.jacobson R) := Quotient.finite _
  have hfin : ∀ i, Finite (D i) := by
    intro i
    haveI := hd i
    have : Finite (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := Finite.of_equiv _ f.toEquiv
    refine Finite.of_injective (β := ∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i))
      (fun c => Pi.single i (Matrix.scalar (Fin (d i)) c)) ?_
    intro c c' h
    have h1 := congrFun (congrFun (congrFun h i) 0) 0
    simpa using h1
  refine ⟨v, d, D, fun i => (haveI := hfin i; littleWedderburn (D i)), hfin,
    (f : _ →+* _).comp (Ideal.Quotient.mk (Ring.jacobson R)), ?_, ?_, ?_⟩
  · exact f.surjective.comp Ideal.Quotient.mk_surjective
  · have hn : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
    obtain ⟨N, hN⟩ := hn
    refine ⟨N, ?_⟩
    have : RingHom.ker ((f : (R ⧸ Ring.jacobson R) →+* (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i))).comp (Ideal.Quotient.mk (Ring.jacobson R))) = Ring.jacobson R := by
      ext x
      rw [RingHom.mem_ker]
      change f (Ideal.Quotient.mk _ x) = 0 ↔ _
      rw [map_eq_zero_iff f f.injective, Ideal.Quotient.eq_zero_iff_mem]
    rw [this]; exact hN
  · intro i; exact Nat.one_le_iff_ne_zero.2 (hd i).out

lemma cent_ge {E : Type*} [Field E] [Finite E] {n : ℕ} (X : Matrix (Fin n) (Fin n) E) :
    Nat.card E ^ n ≤ Nat.card (Subring.centralizer ({X} : Set (Matrix (Fin n) (Fin n) E))) := by
  classical
  let f := Matrix.toLin' X
  have htor : Module.IsTorsion (Polynomial E) (Module.AEval' f) :=
    Module.AEval.isTorsion_of_finiteDimensional E (Fin n → E) f
  haveI : Finite (Module.AEval' f) := Finite.of_equiv _ (Module.AEval'.of f).toEquiv
  haveI : Module.Finite (Polynomial E) (Module.AEval' f) := Module.Finite.of_finite
  obtain ⟨ι, hι, p, hp, e, ⟨φ0⟩⟩ := Module.equiv_directSum_of_isTorsion htor
  let Q : ι → Type _ := fun i => Polynomial E ⧸ Ideal.span {p i ^ e i}
  let φ : Module.AEval' f ≃ₗ[Polynomial E] (∀ i, Q i) :=
    φ0.trans (DirectSum.linearEquivFunOnFintype (Polynomial E) ι
      (fun i => Polynomial E ⧸ Submodule.span (Polynomial E) {p i ^ e i}))
  let g : Module.AEval' f → Module.End (Polynomial E) (Module.AEval' f) := fun v =>
    φ.symm.toLinearMap ∘ₗ (LinearMap.mulLeft (Polynomial E) (φ v)) ∘ₗ φ.toLinearMap
  have hg : Function.Injective g := by
    intro v w h
    have h1 := congrArg (fun k => φ (k (φ.symm 1))) h
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.mulLeft_apply, mul_one] at h1
    exact φ.injective h1
  let H : Module.End (Polynomial E) (Module.AEval' f) → ((Fin n → E) →ₗ[E] (Fin n → E)) := fun k =>
    (Module.AEval'.of f).symm.toLinearMap ∘ₗ (k.restrictScalars E) ∘ₗ (Module.AEval'.of f).toLinearMap
  have hH : ∀ k x, H k x = (Module.AEval'.of f).symm (k (Module.AEval'.of f x)) := fun _ _ => rfl
  have hcomm : ∀ k x, f (H k x) = H k (f x) := by
    intro k x
    rw [hH, hH, ← Module.AEval'.X_smul_of, map_smul, Module.AEval'.of_symm_X_smul]
  let G : Module.AEval' f → Subring.centralizer ({X} : Set (Matrix (Fin n) (Fin n) E)) := fun v =>
    ⟨LinearMap.toMatrix' (H (g v)), by
      rw [Subring.mem_centralizer_iff]
      rintro _ rfl
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      apply LinearMap.ext
      intro x
      exact hcomm (g v) x⟩
  have hG : Function.Injective G := by
    intro v w h
    apply hg
    have h1 := LinearMap.toMatrix'.injective (congrArg Subtype.val h)
    apply LinearMap.ext
    intro x
    have h2 := congrArg (fun k => k ((Module.AEval'.of f).symm x)) h1
    simp only [hH, LinearEquiv.apply_symm_apply] at h2
    exact (Module.AEval'.of f).symm.injective h2
  have := Nat.card_le_card_of_injective G hG
  refine le_trans (le_of_eq ?_) this
  rw [← Nat.card_congr (Module.AEval'.of f).toEquiv, Nat.card_fun, Nat.card_fin]

lemma prod_bound {R : Type*} [Ring R] [Finite R] {v : ℕ} {d : Fin v → ℕ} {E : Fin v → Type*}
    [∀ i, Field (E i)] [∀ i, Finite (E i)]
    (π : R →+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i)) (hπ : Function.Surjective π) (y : R) :
    ∏ i, Nat.card (E i) ^ d i ≤ Nat.card (Subring.centralizer ({y} : Set R)) := by
  classical
  refine le_trans ?_ (card_centralizer_quot π hπ y)
  refine le_trans (Finset.prod_le_prod' fun i _ => cent_ge (π y i)) ?_
  rw [← Nat.card_pi]
  refine Nat.card_le_card_of_injective (fun c => ⟨fun i => (c i).1, ?_⟩) ?_
  · rw [Subring.mem_centralizer_iff]
    rintro _ rfl
    funext i
    exact Subring.mem_centralizer_iff.1 (c i).2 _ rfl
  · intro c c' h
    funext i
    exact Subtype.ext (congrFun (congrArg Subtype.val h) i)

lemma big_case {R : Type u} [Ring R] [Finite R] {q m : ℕ} (hq : 2 ≤ q) (hm : 3 ≤ m)
    (hR : Nat.card R = q ^ (m ^ 2)) (hZ : Nat.card (Subring.center R) = q)
    (hnc : ∃ x : R, x ∉ Subring.center R)
    (hx : ∀ x : R, x ∉ Subring.center R →
      Nat.card (Subring.centralizer ({x} : Set R)) * q ^ (2 * m - 2) ≤ q ^ (m ^ 2))
    (hy : ∃ y : R, Nat.card (Subring.centralizer ({y} : Set R)) ≤ q ^ m) :
    ∃ (E : Type u) (_ : Field E), Nat.card E = q ∧ Nonempty (R ≃+* Matrix (Fin m) (Fin m) E) := by
  classical
  obtain ⟨v, d, E, hF, hfin, π, hπ, hN, hd1⟩ := exists_quot R
  have hnil : ∀ j, π j = 0 → IsNilpotent j := by
    intro j hj
    obtain ⟨N, hN⟩ := hN
    refine ⟨N, ?_⟩
    have : j ^ N ∈ (RingHom.ker π) ^ N := Ideal.pow_mem_pow hj N
    rw [hN] at this
    exact (Submodule.mem_bot R).1 this
  obtain ⟨I, K, hIl, hIr, hKr, hI, hK, hKπ, hJl, hJr⟩ := core_ideal π hN hnc
  obtain ⟨x, hxc, hcase⟩ := core_exists π hπ hnil I K hIl hIr hKr hI hK hJl hJr
  have hidx : q ^ (2 * m - 2) ≤ Nat.card (adHom x).range := by
    have h1 := hx x hxc
    rw [← hR, ← card_adHom x] at h1
    exact Nat.le_of_mul_le_mul_left h1 Nat.card_pos
  have hKq : Nat.card K < q := by
    rw [← hZ]
    have h1 : (1 : R) ∉ K := by
      intro h
      obtain ⟨n, hn⟩ := hnil 1 (hKπ 1 h)
      rw [one_pow] at hn
      obtain ⟨x, hx⟩ := hnc
      exact hx (by rw [← mul_one x, hn, mul_zero]; exact Subring.zero_mem _)
    exact Set.ncard_lt_ncard (s := (K : Set R)) (t := (Subring.center R : Set R))
      ⟨hK, fun h => h1 (h (Subring.one_mem _))⟩ (Set.toFinite _)
  obtain ⟨y, hy⟩ := hy
  have hprod := (prod_bound π hπ y).trans hy
  have hpos : ∀ i, 1 ≤ Nat.card (E i) ^ d i := fun i => Nat.one_le_iff_ne_zero.2 (by
    have : 0 < Nat.card (E i) := Nat.card_pos
    positivity)
  have hbad : ¬ Nat.card (adHom x).range ≤ q ^ m * Nat.card K := by
    intro h
    have h1 : q ^ m * Nat.card K < q ^ m * q := Nat.mul_lt_mul_of_pos_left hKq (by positivity)
    have h2 : q ^ m * q ≤ q ^ (2 * m - 2) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsing : ∀ i, Nat.card (E i) ^ d i ≤ q ^ m := fun i =>
    (Finset.single_le_prod' (fun i _ => hpos i) (Finset.mem_univ i)).trans hprod
  rcases hcase with ⟨i, j, hij, h⟩ | ⟨i, h⟩ | ⟨i, hdi, h⟩
  · exfalso
    refine hbad (h.trans (Nat.mul_le_mul_right _ (le_trans ?_ hprod)))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact Nat.mul_le_mul_left _ (Finset.single_le_prod' (f := fun i => Nat.card (E i) ^ d i)
      (fun i _ => hpos i) (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩))
  · exact absurd (h.trans (Nat.mul_le_mul_right _ (hsing i))) hbad
  · let g : R →+* Matrix (Fin (d i)) (Fin (d i)) (E i) := (Pi.evalRingHom _ i).comp π
    have hg : Function.Surjective g := (Function.surjective_eval i).comp hπ
    have hcM : Nat.card (Matrix (Fin (d i)) (Fin (d i)) (E i)) = Nat.card (E i) ^ (d i ^ 2) := by
      simp [Matrix, Nat.card_pi, ← pow_mul, sq]
    have h3 := Nat.card_le_card_of_surjective g hg
    rw [hcM, hR] at h3
    obtain ⟨e1, e2⟩ := num_final hq (by omega) hdi (hidx.trans h) (hsing i) h3
    have hb : Function.Bijective g := by
      refine (Nat.bijective_iff_surjective_and_card g).2 ⟨hg, ?_⟩
      rw [hcM, hR, e1, e2]
    refine ⟨E i, hF i, e2, ⟨?_⟩⟩
    rw [← e1]
    exact RingEquiv.ofBijective g hb

/-- double centralizer of a set of vertices -/
def dc {R : Type*} [Ring R] (A : Set (Vertex R)) : Subring R :=
  Subring.centralizer (Subring.centralizer (Subtype.val '' A) : Set R)

lemma mem_dc {R : Type*} [Ring R] (A : Set (Vertex R)) (y : R) :
    y ∈ dc A ↔ ∀ c : R, (∀ a ∈ A, a.val * c = c * a.val) → c * y = y * c := by
  unfold dc
  rw [Subring.mem_centralizer_iff]
  constructor
  · intro h c hc
    apply h
    rw [SetLike.mem_coe, Subring.mem_centralizer_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact hc a ha
  · intro h c hc
    rw [SetLike.mem_coe, Subring.mem_centralizer_iff] at hc
    exact h c fun a ha => hc _ ⟨a, ha, rfl⟩

lemma mem_dc_vertex {R : Type*} [Ring R] (A : Set (Vertex R)) (y : Vertex R) :
    y.val ∈ dc A ↔ ∀ c : Vertex R, (∀ a ∈ A, a.val * c.val = c.val * a.val) → c.val * y.val = y.val * c.val := by
  rw [mem_dc]
  constructor
  · intro h c hc; exact h c.val hc
  · intro h c hc
    by_cases hz : ∃ w, c * w ≠ w * c
    · exact h ⟨c, hz⟩ hc
    · exact (Subring.mem_center_iff.1 ((mem_center_iff' c).2 hz) _).symm

lemma mem_dc_transfer {R S : Type*} [Ring R] [Ring S] (f : Vertex R ≃ Vertex S)
    (hf : ∀ x y, adjacent x y ↔ adjacent (f x) (f y)) (A : Set (Vertex R)) (y : Vertex R) :
    y.val ∈ dc A ↔ (f y).val ∈ dc (f '' A) := by
  rw [mem_dc_vertex, mem_dc_vertex]
  constructor
  · intro h c hc
    obtain ⟨c, rfl⟩ := f.surjective c
    rw [← comm_transfer f hf]
    apply h
    intro a ha
    rw [comm_transfer f hf]
    exact hc _ ⟨a, ha, rfl⟩
  · intro h c hc
    rw [comm_transfer f hf]
    apply h
    rintro _ ⟨a, ha, rfl⟩
    rw [← comm_transfer f hf]
    exact hc a ha

lemma center_le_dc {R : Type*} [Ring R] (A : Set (Vertex R)) : Subring.center R ≤ dc A := by
  intro y hy
  rw [mem_dc]
  intro c _
  exact Subring.mem_center_iff.1 hy c

lemma card_dc_eq {R : Type*} [Ring R] [Finite R] (A : Set (Vertex R)) :
    Nat.card (dc A) = Nat.card {y : Vertex R // y.val ∈ dc A} + Nat.card (Subring.center R) := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl (fun c : dc A => ∃ y, c.val * y ≠ y * c.val)), Nat.card_sum]
  congr 1
  · exact Nat.card_congr ⟨fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩, fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  · exact Nat.card_congr ⟨fun c => ⟨c.1.1, (mem_center_iff' _).2 c.2⟩,
      fun y => ⟨⟨y.1, center_le_dc A y.2⟩, (mem_center_iff' _).1 y.2⟩, fun _ => rfl, fun _ => rfl⟩

lemma card_dc_transfer {R S : Type*} [Ring R] [Ring S] [Finite R] [Finite S]
    (f : Vertex R ≃ Vertex S)
    (hf : ∀ x y, adjacent x y ↔ adjacent (f x) (f y)) (A : Set (Vertex R)) :
    Nat.card (dc A) + Nat.card (Subring.center S) =
      Nat.card (dc (f '' A)) + Nat.card (Subring.center R) := by
  rw [card_dc_eq, card_dc_eq]
  have := Nat.card_congr (Equiv.subtypeEquiv f (p := fun y => y.val ∈ dc A) (q := fun y => y.val ∈ dc (f '' A)) (mem_dc_transfer f hf A))
  omega

lemma dc_mono {R : Type*} [Ring R] {A B : Set (Vertex R)} (h : A ⊆ B) : dc A ≤ dc B := by
  intro y hy
  rw [mem_dc] at hy ⊢
  exact fun c hc => hy c fun a ha => hc a (h ha)

lemma card_sum_dvd {R : Type*} [Ring R] [Finite R] (Z D1 D2 D3 : Subring R) (h1 : D1 ≤ D3) (h2 : D2 ≤ D3)
    (h3 : D1 ⊓ D2 = Z) : Nat.card D1 * Nat.card D2 ∣ Nat.card Z * Nat.card D3 := by
  let g : D1 × D2 →+ D3 :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, D3.add_mem (h1 p.1.2) (h2 p.2.2)⟩
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp; abel }
  have h := AddSubgroup.card_mul_index g.ker
  rw [AddSubgroup.index_ker, Nat.card_prod] at h
  rw [← h]
  have hk : Nat.card g.ker = Nat.card Z := by
    subst h3
    refine Nat.card_congr ⟨fun p => ⟨p.1.1.1, p.1.1.2, ?_⟩, fun z => ⟨(⟨z.1, z.2.1⟩, ⟨-z.1, D2.neg_mem z.2.2⟩), ?_⟩, ?_, ?_⟩
    · have : p.1.1.1 + p.1.2.1 = 0 := congrArg Subtype.val p.2
      have := eq_neg_of_add_eq_zero_left this
      rw [this]; exact D2.neg_mem p.1.2.2
    · rw [AddMonoidHom.mem_ker]; ext; simp [g]
    · intro p
      have : p.1.1.1 + p.1.2.1 = 0 := congrArg Subtype.val p.2
      have := eq_neg_of_add_eq_zero_right this
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact Subtype.ext this.symm
    · intro z; rfl
  rw [hk]
  exact Nat.mul_dvd_mul_left _ (AddSubgroup.card_addSubgroup_dvd_card _)

lemma num_z {q z c1 c3 : ℕ} (hq : IsPrimePow q) (hz : 0 < z) (h1 : c1 + q = q ^ 2 + z)
    (h3 : c3 + q = q ^ 3 + z) (hd1 : z ∣ c1) (hd3 : z ∣ c3) (h : c1 * c1 ∣ z * c3) : z = q := by
  obtain ⟨p, l, hp, hl, rfl⟩ := hq
  have hp : p.Prime := hp.nat_prime
  set q := p ^ l with hqdef
  have hq2 : 2 ≤ q := (hp.two_le).trans (Nat.le_self_pow hl.ne' p)
  obtain ⟨u, rfl⟩ := hd1
  obtain ⟨w, rfl⟩ := hd3
  have hu : u ^ 2 ∣ w := by
    have : (z * z) * u ^ 2 ∣ (z * z) * w := by
      convert h using 1 <;> ring
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) this
  have e1 : w + q = u * (q + 1) := by
    have : z * (w + q) = z * (u * (q + 1)) := by
      zify at *
      linear_combination h3 - (q + 1 : ℤ) * h1
    exact Nat.eq_of_mul_eq_mul_left hz this
  obtain ⟨k, rfl⟩ := hu
  have huq : u ∣ q := by
    have h1 : u ∣ u ^ 2 * k + q := by rw [e1]; exact Dvd.intro _ rfl
    exact (Nat.dvd_add_right (Dvd.intro (u * k) (by ring))).1 h1
  have hu0 : u ≠ 0 := by rintro rfl; simp at huq; omega
  have hu1 : u ≠ 1 := by
    rintro rfl
    nlinarith
  obtain ⟨r, hr⟩ := huq
  have e2 : u * k + r = u * r + 1 := by
    have : u * (u * k + r) = u * (u * r + 1) := by
      rw [hr] at e1; linear_combination e1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hu0) this
  have dvdp : ∀ t, t ∣ q → t ≠ 1 → p ∣ t := by
    intro t ht h1
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).1 ht
    rw [hj]
    apply dvd_pow_self
    rintro rfl; exact h1 (by simpa using hj)
  have hr1 : r = 1 := by
    by_contra hr1
    have p1 := dvdp u ⟨r, hr⟩ hu1
    have p2 := dvdp r ⟨u, by rw [hr, mul_comm]⟩ hr1
    have : p ∣ u * r + 1 := by rw [← e2]; exact dvd_add (p1.mul_right _) p2
    have := (Nat.dvd_add_right (p1.mul_right r)).1 this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  rw [hr1, mul_one] at hr
  rw [← hr] at h1
  have : (z : ℤ) * (q - 1) = q * (q - 1) := by zify at h1; linear_combination h1
  have := mul_right_cancel₀ (by have : (2:ℤ) ≤ q := by exact_mod_cast hq2
                                omega) this
  exact_mod_cast this

lemma single_diag_vertex {F : Type*} [Field F] {m : ℕ} (hm : 2 ≤ m) (t : Fin m) :
    ∃ y : Matrix (Fin m) (Fin m) F, Matrix.single t t 1 * y ≠ y * Matrix.single t t 1 := by
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  obtain ⟨s, hs⟩ := exists_ne t
  refine ⟨Matrix.single t s 1, fun h => ?_⟩
  have := congrFun (congrFun h t) s
  rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne _ _ _ _ _ hs] at this
  simp at this

/-- diagonal matrix unit as a vertex -/
def dv {F : Type*} [Field F] {m : ℕ} (hm : 2 ≤ m) (t : Fin m) : Vertex (Matrix (Fin m) (Fin m) F) :=
  ⟨Matrix.single t t 1, single_diag_vertex hm t⟩

lemma mem_dc_mat {F : Type*} [Field F] {m : ℕ} (hm : 2 ≤ m) (T : Finset (Fin m))
    (M : Matrix (Fin m) (Fin m) F) : M ∈ dc (dv hm '' (T : Set (Fin m))) ↔
      (∀ i j, i ≠ j → M i j = 0) ∧ ∀ i j, i ∉ T → j ∉ T → M i i = M j j := by
  classical
  rw [mem_dc]
  constructor
  · intro h
    constructor
    · intro i j hij
      have := h (Matrix.single j j 1) (by
        rintro _ ⟨t, _, rfl⟩
        change Matrix.single t t 1 * Matrix.single j j 1 = Matrix.single j j 1 * Matrix.single t t 1
        by_cases htj : t = j
        · subst htj; rfl
        · rw [Matrix.single_mul_single_of_ne _ _ _ _ htj, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm htj)])
      have := congrFun (congrFun this i) j
      rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hij, Matrix.mul_single_apply_same, mul_one] at this
      exact this.symm
    · intro i j hi hj
      have := h (Matrix.single i j 1) (by
        rintro _ ⟨t, ht, rfl⟩
        change Matrix.single t t 1 * Matrix.single i j 1 = Matrix.single i j 1 * Matrix.single t t 1
        have h1 : t ≠ i := by rintro rfl; exact hi ht
        have h2 : j ≠ t := by rintro rfl; exact hj ht
        rw [Matrix.single_mul_single_of_ne _ _ _ _ h1, Matrix.single_mul_single_of_ne _ _ _ _ h2])
      have := congrFun (congrFun this i) j
      rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, mul_one, one_mul] at this
      exact this.symm
  · rintro ⟨h1, h2⟩ c hc
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single j (fun b _ hb => by rw [h1 b j hb, mul_zero]) (by simp),
      Finset.sum_eq_single i (fun b _ hb => by rw [h1 i b hb.symm, zero_mul]) (by simp)]
    have hz : ∀ t ∈ T, ∀ s, s ≠ t → c s t = 0 ∧ c t s = 0 := by
      intro t ht s hs
      have h3 : Matrix.single t t 1 * c = c * Matrix.single t t 1 := hc _ ⟨t, ht, rfl⟩
      have h4 := congrFun (congrFun h3 s) t
      have h5 := congrFun (congrFun h3 t) s
      rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hs, Matrix.mul_single_apply_same, mul_one] at h4
      rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne _ _ _ _ _ hs, one_mul] at h5
      exact ⟨h4.symm, h5⟩
    by_cases hij : i = j
    · subst hij; rw [mul_comm]
    · by_cases hi : i ∈ T
      · rw [(hz i hi j (Ne.symm hij)).2]; simp
      · by_cases hj : j ∈ T
        · rw [(hz j hj i hij).1]; simp
        · rw [h2 i j hi hj, mul_comm]

lemma card_dc_mat {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : 2 ≤ m) (T : Finset (Fin m))
    (hT : ∃ i, i ∉ T) : Nat.card (dc (dv (F := F) hm '' (T : Set (Fin m)))) = Nat.card F ^ (T.card + 1) := by
  classical
  obtain ⟨i0, hi0⟩ := hT
  let g : (T → F) × F → dc (dv (F := F) hm '' (T : Set (Fin m))) := fun p =>
    ⟨Matrix.diagonal (fun i => if h : i ∈ T then p.1 ⟨i, h⟩ else p.2), by
      rw [mem_dc_mat]
      refine ⟨fun i j hij => Matrix.diagonal_apply_ne _ hij, fun i j hi hj => ?_⟩
      simp [hi, hj]⟩
  have hg : Function.Bijective g := by
    constructor
    · intro p p' h
      have h1 : ∀ i, (if h : i ∈ T then p.1 ⟨i, h⟩ else p.2) = if h : i ∈ T then p'.1 ⟨i, h⟩ else p'.2 :=
        fun i => congrFun (Matrix.diagonal_injective (congrArg Subtype.val h)) i
      apply Prod.ext
      · funext i
        have := h1 i.1
        simpa using this
      · have := h1 i0
        simpa [hi0] using this
    · rintro ⟨M, hM⟩
      have h := (mem_dc_mat hm T M).1 hM
      refine ⟨(fun i => M i.1 i.1, M i0 i0), Subtype.ext ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i ∈ T
        · simp [g, hi]
        · simp [g, hi, h.2 i0 i hi0 hi]
      · exact (Matrix.diagonal_apply_ne _ hij).trans (h.1 i j hij).symm
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_prod, Nat.card_fun, pow_succ]
  simp

lemma center_card_eq {F : Type*} [Field F] [Finite F] {m : ℕ} (hm : 3 ≤ m) {R : Type*} [Ring R] [Finite R]
    (f : Vertex R ≃ Vertex (Matrix (Fin m) (Fin m) F))
    (hf : ∀ x y, adjacent x y ↔ adjacent (f x) (f y)) :
    Nat.card (Subring.center R) = Nat.card F := by
  classical
  have hm2 : 2 ≤ m := by omega
  let t0 : Fin m := ⟨0, by omega⟩
  let t1 : Fin m := ⟨1, by omega⟩
  let t2 : Fin m := ⟨2, by omega⟩
  have h01 : t0 ≠ t1 := by simp [t0, t1]
  have h02 : t0 ≠ t2 := by simp [t0, t2]
  have h12 : t1 ≠ t2 := by simp [t1, t2]
  let A : Finset (Fin m) → Set (Vertex R) := fun T => f.symm '' (dv (F := F) hm2 '' (T : Set (Fin m)))
  have hA : ∀ T, f '' (A T) = dv (F := F) hm2 '' (T : Set (Fin m)) := by
    intro T; simp only [A, ← Set.image_comp]; simp
  have hcard : ∀ T : Finset (Fin m), (∃ i, i ∉ T) →
      Nat.card (dc (A T)) + Nat.card F = Nat.card F ^ (T.card + 1) + Nat.card (Subring.center R) := by
    intro T hT
    have := card_dc_transfer f hf (A T)
    rwa [hA, card_dc_mat hm2 T hT, card_center_matrix F m hm2] at this
  have c1 := hcard {t0} ⟨t1, by simp [h01.symm]⟩
  have c2 := hcard {t1} ⟨t0, by simp [h01]⟩
  have c3 := hcard {t0, t1} ⟨t2, by simp [h02.symm, h12.symm]⟩
  rw [Finset.card_singleton] at c1 c2
  rw [Finset.card_pair h01] at c3
  have c12 : Nat.card (dc (A {t0})) = Nat.card (dc (A {t1})) := by omega
  have hmono : ∀ T T' : Finset (Fin m), T ⊆ T' → dc (A T) ≤ dc (A T') := by
    intro T T' h
    exact dc_mono (Set.image_mono (Set.image_mono (by exact_mod_cast h)))
  have hinf : dc (A {t0}) ⊓ dc (A {t1}) = Subring.center R := by
    apply le_antisymm
    · rintro y ⟨h1, h2⟩
      by_contra hy
      rw [mem_center_iff', not_not] at hy
      have g1 := (mem_dc_transfer f hf _ ⟨y, hy⟩).1 h1
      have g2 := (mem_dc_transfer f hf _ ⟨y, hy⟩).1 h2
      rw [hA, mem_dc_mat] at g1 g2
      have hall : ∀ i, (f ⟨y, hy⟩).val i i = (f ⟨y, hy⟩).val t2 t2 := by
        intro i
        by_cases hi : i = t0
        · exact g2.2 _ _ (by simp [hi, h01]) (by simp [h12.symm])
        · exact g1.2 _ _ (by simp [hi]) (by simp [h02.symm])
      obtain ⟨w, hw⟩ := (f ⟨y, hy⟩).2
      apply hw
      have : (f ⟨y, hy⟩).val = Matrix.scalar (Fin m) ((f ⟨y, hy⟩).val t2 t2) := by
        ext i j
        by_cases hij : i = j
        · subst hij; rw [hall i]; simp
        · rw [g1.1 i j hij]; simp [hij]
      rw [this]
      exact (Matrix.scalar_commute _ (fun r => Commute.all _ _) w).eq
    · exact le_inf (center_le_dc _) (center_le_dc _)
  have hdvd := card_sum_dvd _ _ _ _ (hmono {t0} {t0, t1} (by simp)) (hmono {t1} {t0, t1} (by simp)) hinf
  rw [← c12] at hdvd
  haveI := Fintype.ofFinite F
  refine num_z (by rw [Nat.card_eq_fintype_card]; exact FiniteField.isPrimePow_card F) Nat.card_pos c1 c3 ?_ ?_ hdvd
  · exact AddSubgroup.card_dvd_of_le (H := (Subring.center R).toAddSubgroup) (K := (dc _).toAddSubgroup) (center_le_dc _)
  · exact AddSubgroup.card_dvd_of_le (H := (Subring.center R).toAddSubgroup) (K := (dc _).toAddSubgroup) (center_le_dc _)

lemma recognition_ge_three (F : Type*) [Field F] [Finite F] (m : ℕ) (hm : 3 ≤ m)
    (R : Type*) [Ring R] (h : sameGraph R (Matrix (Fin m) (Fin m) F)) :
    Nonempty (R ≃+* Matrix (Fin m) (Fin m) F) := by
  classical
  obtain ⟨f, hf⟩ := h
  have hm2 : 2 ≤ m := by omega
  haveI : Finite (Matrix (Fin m) (Fin m) F) := inferInstanceAs (Finite (Fin m → Fin m → F))
  haveI : Finite (Vertex R) := Finite.of_equiv _ f.symm
  obtain ⟨y0, hy0, hyc⟩ := mat_shift (F := F) hm2
  haveI : Finite R := finite_of_vertex (f.symm ⟨y0, hy0⟩)
  have hZ := center_card_eq hm f hf
  have hZB := card_center_matrix F m hm2
  have hB : Nat.card (Matrix (Fin m) (Fin m) F) = Nat.card F ^ (m^2) := by
    simp [Matrix, Nat.card_pi, ← pow_mul, sq]
  have hR : Nat.card R = Nat.card F ^ (m^2) := by
    rw [← hB, card_ring_eq, card_ring_eq (Matrix (Fin m) (Fin m) F), hZ, hZB, Nat.card_congr f]
  have hcent : ∀ x : Vertex R, Nat.card (Subring.centralizer ({x.val} : Set R)) =
      Nat.card (Subring.centralizer ({(f x).val} : Set (Matrix (Fin m) (Fin m) F))) := by
    intro x
    have := card_centralizer_transfer f hf x
    rw [hZ, hZB] at this
    omega
  obtain ⟨E, hE, hcE, ⟨φ⟩⟩ := big_case (R := R) (q := Nat.card F) (m := m)
    (Finite.one_lt_card) hm hR hZ
    ⟨(f.symm ⟨y0, hy0⟩).val, fun h => (mem_center_iff' _).1 h (f.symm ⟨y0, hy0⟩).2⟩
    (by
      intro x hx
      rw [mem_center_iff', not_not] at hx
      rw [hcent ⟨x, hx⟩]
      exact mat_centralizer_card hm2 _ (f ⟨x, hx⟩).2)
    ⟨(f.symm ⟨y0, hy0⟩).val, by rw [hcent, Equiv.apply_symm_apply]; exact hyc⟩
  haveI : Finite E := Nat.finite_of_card_ne_zero (by rw [hcE]; exact Nat.card_pos.ne')
  haveI := Fintype.ofFinite E
  haveI := Fintype.ofFinite F
  have e : E ≃+* F := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcE])
  exact ⟨φ.trans e.mapMatrix⟩

/-- Peirce corner `e R (1-e)` -/
def pM {R : Type*} [Ring R] (e : R) : AddSubgroup R where
  carrier := {m | e * m = m ∧ m * e = 0}
  zero_mem' := by simp
  add_mem' := by rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨by rw [mul_add, h1, h3], by rw [add_mul, h2, h4, add_zero]⟩
  neg_mem' := by rintro a ⟨h1, h2⟩; exact ⟨by rw [mul_neg, h1], by rw [neg_mul, h2, neg_zero]⟩

lemma mem_pM_compl {R : Type*} [Ring R] (e n : R) : n ∈ pM (1 - e) ↔ e * n = 0 ∧ n * e = n := by
  change (1 - e) * n = n ∧ n * (1 - e) = 0 ↔ _
  rw [sub_mul, mul_sub, one_mul, mul_one, sub_eq_self, sub_eq_zero, eq_comm (a := n)]

lemma pM_card {R : Type*} [Ring R] [Finite R] {e : R} (he : e * e = e) :
    Nat.card (adHom e).range = Nat.card (pM e) * Nat.card (pM (1 - e)) := by
  rw [← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨p.2.1 - p.1.1, p.2.1 + p.1.1, ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨h1, h2⟩ := p.1.2
    obtain ⟨h3, h4⟩ := (mem_pM_compl e _).1 p.2.2
    change (p.2.1 + p.1.1) * e - e * (p.2.1 + p.1.1) = _
    rw [add_mul, mul_add, h1, h2, h3, h4]; abel
  · rintro ⟨⟨m, h1, h2⟩, ⟨n, hn⟩⟩ ⟨⟨m', h1', h2'⟩, ⟨n', hn'⟩⟩ h
    obtain ⟨h3, h4⟩ := (mem_pM_compl e _).1 hn
    obtain ⟨h3', h4'⟩ := (mem_pM_compl e _).1 hn'
    have h : n - m = n' - m' := congrArg Subtype.val h
    have k1 := congrArg (fun t => e * t) h
    have k2 := congrArg (fun t => t * e) h
    simp only [mul_sub, sub_mul, h1, h2, h3, h4, h1', h2', h3', h4', zero_sub, sub_zero, neg_inj] at k1 k2
    subst k1; subst k2; rfl
  · rintro ⟨_, r, rfl⟩
    refine ⟨(⟨e * r - e * r * e, ?_, ?_⟩, ⟨r * e - e * r * e, (mem_pM_compl e _).2 ⟨?_, ?_⟩⟩), Subtype.ext ?_⟩
    · simp only [mul_sub, ← mul_assoc, he]
    · simp only [sub_mul, mul_assoc, he, sub_self]
    · simp only [mul_sub, ← mul_assoc, he, sub_self]
    · simp only [sub_mul, mul_assoc, he]
    · change (r * e - e * r * e) - (e * r - e * r * e) = r * e - e * r
      abel

lemma pM_not_center {R : Type*} [Ring R] {e x : R} (hx : x ∈ pM e) (h0 : x ≠ 0) : x ∉ Subring.center R := by
  intro h
  have := Subring.mem_center_iff.1 h e
  rw [hx.1, hx.2] at this
  exact h0 this

lemma pM_gen {R : Type*} [Ring R] [Finite R] {i c : ℕ}
    (hi : ∀ x : R, x ∉ Subring.center R → Nat.card (adHom x).range = i)
    {e : R} (he : e * e = e) (hec : e ∉ Subring.center R)
    (hc : Nat.card (Subring.centralizer ({e} : Set R)) = c) {x : R} (hx : x ∈ pM e) (h0 : x ≠ 0) :
    (∀ m ∈ pM e, ∃ s, s * e = e * s ∧ m = s * x - x * s) ∧
      Nat.card (Subring.center R) * Nat.card (pM e) ∣ c := by
  classical
  obtain ⟨x1, x2⟩ := hx
  let L : Subring.centralizer ({e} : Set R) →+ R :=
    { toFun := fun s => s.1 * x - x * s.1
      map_zero' := by simp
      map_add' := by intro a b; simp only [Subring.coe_add, add_mul, mul_add]; abel }
  have hsc : ∀ s : Subring.centralizer ({e} : Set R), s.1 * e = e * s.1 := fun s =>
    (Subring.mem_centralizer_iff.1 s.2 _ rfl).symm
  have hLM : L.range ≤ pM e := by
    rintro _ ⟨s, rfl⟩
    have hs := hsc s
    constructor
    · change e * (s.1 * x - x * s.1) = s.1 * x - x * s.1
      rw [mul_sub, ← mul_assoc, ← hs, mul_assoc, x1, ← mul_assoc, x1]
    · change (s.1 * x - x * s.1) * e = 0
      rw [sub_mul, mul_assoc, x2, mul_assoc, hs, ← mul_assoc, x2]; simp
  have hdiag : ∀ r, e * r * e + (1 - e) * r * (1 - e) ∈ Subring.centralizer ({e} : Set R) := by
    intro r
    rw [Subring.mem_centralizer_iff]
    rintro _ rfl
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, he]
    simp only [mul_assoc, he]
    abel
  have hNc : ∀ r, r * e - e * r * e ∈ pM (1 - e) := by
    intro r
    rw [mem_pM_compl]
    constructor
    · simp only [mul_sub, ← mul_assoc, he, sub_self]
    · simp only [sub_mul, mul_assoc, he]
  have hdec : ∀ r, adHom x r = L ⟨_, hdiag r⟩ + ((r * e - e * r * e) * x - x * (r * e - e * r * e)) := by
    intro r
    change r * x - x * r = ((e * r * e + (1 - e) * r * (1 - e)) * x - x * (e * r * e + (1 - e) * r * (1 - e))) + _
    have k1 : r * x = r * e * x := by rw [mul_assoc, x1]
    have a1 : (e * r * e + (1 - e) * r * (1 - e)) * x = e * r * e * x := by
      rw [add_mul, mul_assoc ((1 - e) * r), sub_mul 1 e x, one_mul, x1, sub_self, mul_zero, add_zero]
    have a2 : x * (e * r * e + (1 - e) * r * (1 - e)) = x * r - x * (r * e) := by
      have : x * (e * r * e + (1 - e) * r * (1 - e)) = (x * e) * (r * e) + (x * r - x * (r * e)) - (x * e) * (r - r * e) := by
        noncomm_ring
      rw [this, x2]; simp
    have a3 : x * (r * e - e * r * e) = x * (r * e) := by
      rw [mul_sub, mul_assoc, ← mul_assoc x e, x2]; simp
    rw [a1, a2, a3, sub_mul, k1]; abel
  have hcount : i ≤ (Nat.card L.range * Nat.card (pM (1 - e))) := by
    have := count_range (adHom x) (fun r => ((⟨L ⟨_, hdiag r⟩, ⟨_, rfl⟩⟩ : L.range), (⟨_, hNc r⟩ : pM (1 - e)))) ⊥ (by
      intro r r' h
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      rw [AddSubgroup.mem_bot, hdec, hdec, show L _ = L _ from congrArg Subtype.val h.1, h.2, sub_self])
    rwa [Nat.card_prod, AddSubgroup.card_bot, mul_one, hi x (pM_not_center ⟨x1, x2⟩ h0)] at this
  rw [← hi e hec, pM_card he] at hcount
  have hle := Nat.le_of_mul_le_mul_right hcount Nat.card_pos
  have heq : L.range = pM e := by
    apply SetLike.coe_injective
    exact Set.eq_of_subset_of_ncard_le hLM hle (Set.toFinite _)
  constructor
  · intro m hm
    rw [← heq] at hm
    obtain ⟨s, rfl⟩ := hm
    exact ⟨s.1, hsc s, rfl⟩
  · have h := AddSubgroup.card_mul_index L.ker
    rw [AddSubgroup.index_ker, heq, hc] at h
    rw [← h]
    apply Nat.mul_dvd_mul_right
    let ι : Subring.center R →+ L.ker :=
      { toFun := fun z => ⟨⟨z.1, Subring.center_le_centralizer _ z.2⟩, by
          rw [AddMonoidHom.mem_ker]
          change z.1 * x - x * z.1 = 0
          rw [Subring.mem_center_iff.1 z.2 x, sub_self]⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact AddSubgroup.card_dvd_of_injective ι (fun a b h => Subtype.ext (congrArg (fun t => t.1.1) h))

lemma num_basic {q z u i : ℕ} (hq : 2 ≤ q) (hz : 0 < z) (h1 : z * u + q = q ^ 2 + z)
    (h2 : z * u * i + q = q ^ 4 + z) :
    2 ≤ u ∧ u * i + (q ^ 2 + q) = u * (q ^ 2 + q + 1) := by
  have hu : 2 ≤ u := by
    by_contra h
    have : u ≤ 1 := by omega
    have : z * u ≤ z * 1 := Nat.mul_le_mul_left _ this
    nlinarith
  refine ⟨hu, ?_⟩
  have : z * (u * i + (q ^ 2 + q)) = z * (u * (q ^ 2 + q + 1)) := by
    zify at *
    linear_combination h2 - (q ^ 2 + q + 1 : ℤ) * h1
  exact Nat.eq_of_mul_eq_mul_left hz this

lemma num_two {q z u i a b : ℕ} (hq : 2 ≤ q) (hz : 0 < z) (h1 : z * u + q = q ^ 2 + z)
    (h2 : z * u * i + q = q ^ 4 + z) (hab : i = a * b) (ha : a ∣ u) (hb : b ∣ u) :
    z = q ∧ a = q ∧ b = q ∧ u = q := by
  obtain ⟨hu, h3⟩ := num_basic hq hz h1 h2
  have hal : a ≤ u := Nat.le_of_dvd (by omega) ha
  have hbl : b ≤ u := Nat.le_of_dvd (by omega) hb
  have hiu : i ≤ u * u := by rw [hab]; exact Nat.mul_le_mul hal hbl
  have huq : q ≤ u := by
    by_contra h
    push Not at h
    have e1 : u * i ≤ u * (u * u) := Nat.mul_le_mul_left _ hiu
    zify at *
    have : (u - 1 : ℤ) * (u * (u + 1) - q * (q + 1)) ≥ 0 := by nlinarith
    have h5 : (u : ℤ) * (u + 1) - q * (q + 1) < 0 := by nlinarith
    nlinarith
  have hudvd : u ∣ q ^ 2 + q := (Nat.dvd_add_right (Dvd.intro i rfl)).1 (h3 ▸ Dvd.intro _ rfl)
  obtain ⟨k, hk⟩ := hudvd
  have hik : i + k = q ^ 2 + q + 1 := by
    have : u * (i + k) = u * (q ^ 2 + q + 1) := by rw [mul_add, ← hk, h3]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk; omega
    · exact h
  have hzk : (z : ℤ) * (q ^ 2 + q - k) = k * (q ^ 2 - q) := by
    zify at h1 hk
    linear_combination (k : ℤ) * h1 + (z : ℤ) * hk
  have hu2 : u ≤ q + 1 := by
    by_contra h
    push Not at h
    have hkq : k < q := by
      by_contra h'
      push Not at h'
      have := Nat.mul_le_mul h h'
      nlinarith
    have hpos : (0 : ℤ) < q ^ 2 + q - k := by zify at hkq hq; nlinarith
    have l1 : (z : ℤ) < k := by
      by_contra h'
      push Not at h'
      have := mul_le_mul_of_nonneg_right h' hpos.le
      zify at hkq hk0
      nlinarith
    have l2 : (k : ℤ) - 1 < z := by
      by_contra h'
      push Not at h'
      have := mul_le_mul_of_nonneg_right h' hpos.le
      zify at hkq hk0
      nlinarith [sq_nonneg ((q : ℤ) - k)]
    omega
  rcases Nat.lt_or_ge q u with hlt | hge
  · exfalso
    have hu' : u = q + 1 := by omega
    subst hu'
    have hkq : k = q := by
      have : (q + 1) * k = (q + 1) * q := by rw [← hk]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    subst hkq
    have hi : a * b = k ^ 2 + 1 := by omega
    have half : ∀ a b, a ∣ k + 1 → a * b = k ^ 2 + 1 → 2 * a ≤ k + 1 := by
      intro a b ha hab
      obtain ⟨t, ht⟩ := ha
      rcases Nat.lt_or_ge t 2 with h | h
      · exfalso
        have : t = 1 := by
          rcases Nat.eq_zero_or_pos t with h0 | h0
          · subst h0; simp at ht
          · omega
        subst this
        rw [mul_one] at ht
        have d1 : k + 1 ∣ k ^ 2 + 1 := by rw [ht]; exact Dvd.intro _ (by rw [← ht, ht]; exact hab)
        have d2 : (k : ℤ) + 1 ∣ 2 := by
          have : ((k : ℤ) + 1) ∣ k ^ 2 + 1 := by exact_mod_cast d1
          have h4 := dvd_sub this (Dvd.intro ((k : ℤ) - 1) rfl : (k : ℤ) + 1 ∣ (k + 1) * (k - 1))
          have e : (k : ℤ) ^ 2 + 1 - (k + 1) * (k - 1) = 2 := by ring
          rwa [e] at h4
        have := Int.le_of_dvd (by norm_num) d2
        omega
      · rw [ht, mul_comm]; exact Nat.mul_le_mul_left _ h
    have g1 := half a b ha hi
    have g2 := half b a hb (by rw [mul_comm]; exact hi)
    have := Nat.mul_le_mul g1 g2
    nlinarith
  · have hu' : u = q := by omega
    subst hu'
    have hz' : z = u := by
      have : (z : ℤ) * (u - 1) = u * (u - 1) := by zify at h1; linear_combination h1
      have := mul_right_cancel₀ (by have : (2:ℤ) ≤ u := by exact_mod_cast hq
                                    omega) this
      exact_mod_cast this
    have hkq : k = u + 1 := by
      have : u * k = u * (u + 1) := by rw [← hk]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hi : a * b = u * u := by rw [← hab]; nlinarith
    have ha' : a = u := by
      apply le_antisymm hal
      by_contra h
      push Not at h
      have : a * b ≤ a * u := Nat.mul_le_mul_left _ hbl
      nlinarith
    have hb' : b = u := by
      subst ha'
      exact Nat.eq_of_mul_eq_mul_left (by omega) hi
    exact ⟨hz', ha', hb', rfl⟩

/-- no noncentral idempotents: contradiction by counting -/
lemma no_idem {R : Type u} [Ring R] [Finite R] {q c i : ℕ}
    (hnc : ∃ x : R, x ∉ Subring.center R)
    (hc : ∀ x : R, x ∉ Subring.center R → Nat.card (Subring.centralizer ({x} : Set R)) = c)
    (hcz : Nat.card (Subring.center R) ∣ c)
    (hi : ∀ x : R, x ∉ Subring.center R → Nat.card (adHom x).range = i)
    (hb : ∀ r a : ℕ, r.Prime → r ^ a ∣ c → r ^ a ≤ q ^ 2) (hi2 : q ^ 2 < 2 * i)
    (hid : ∀ e : R, e * e = e → e ∈ Subring.center R) : False := by
  classical
  obtain ⟨v, d, E, hF, hfin, π, hπ, hN, hd1⟩ := exists_quot R
  haveI : ∀ i, Fintype (E i) := fun i => Fintype.ofFinite _
  have hnil : ∀ j, π j = 0 → IsNilpotent j := by
    intro j hj
    obtain ⟨N, hN⟩ := hN
    refine ⟨N, ?_⟩
    have : j ^ N ∈ (RingHom.ker π) ^ N := Ideal.pow_mem_pow hj N
    rw [hN] at this
    exact (Submodule.mem_bot R).1 this
  obtain ⟨I, K, hIl, hIr, hKr, ⟨x0, hx0, hx0c⟩, hK, hKπ, hJl, hJr⟩ := core_ideal π hN hnc
  obtain ⟨e, he, hpe⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker π
    (fun x hx => hnil x hx) (pe_complete (E := E)) (fun i => hπ _)
  have hpe : ∀ α, π (e α) = pe α.1 α.2 α.2 := fun α => congrFun hpe α
  have hidd : ∀ α, e α * e α = e α := fun α => he.idem α
  have hec : ∀ α r, r * e α = e α * r := fun α r => Subring.mem_center_iff.1 (hid _ (hidd α)) r
  have hex : ∃ α, e α * x0 ∉ Subring.center R := by
    by_contra h
    push Not at h
    apply hx0c
    have : x0 = ∑ α, e α * x0 := by rw [← Finset.sum_mul, he.complete, one_mul]
    rw [this]
    exact Subring.sum_mem _ fun α _ => h α
  obtain ⟨⟨i0, a⟩, hx⟩ := hex
  set ε := e ⟨i0, a⟩ with hε
  set x := ε * x0 with hxdef
  have hεε : ε * ε = ε := hidd _
  have hεc : ∀ r, r * ε = ε * r := hec _
  have hxI : x ∈ I := hIl _ _ hx0
  have xa : ε * x = x := by rw [hxdef, ← mul_assoc, hεε]
  have hsub : ∀ t : Fin (d i0), t = a := by
    intro t
    by_contra hta
    obtain ⟨T, hT⟩ := hπ (pe i0 a t)
    have h1 := congrArg π (hεc T)
    rw [map_mul, map_mul, hT, hε, hpe, pe_mul_same] at h1
    have h2 := congrFun (congrFun (congrFun h1 i0) a) t
    simp [pe, hta, Ne.symm hta] at h2
  have hker : ∀ r, π r i0 a a = 0 → π (r * ε) = 0 := by
    intro r h
    rw [map_mul, hε, hpe]
    apply mul_pe_zero
    intro t; rw [hsub t]; exact h
  -- entry map
  let η : R → E i0 := fun r => π r i0 a a
  have hηadd : ∀ r s, η (r + s) = η r + η s := by intro r s; simp [η]
  have hηmul : ∀ r s, η (r * s) = η r * η s := by
    intro r s
    simp only [η, map_mul, Pi.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single a (fun b _ hb => absurd (hsub b) hb) (by simp)]
  have hη1 : η 1 = 1 := by simp [η]
  have hηε : η ε = 1 := by simp [η, hε, hpe, pe]
  let ηh : R →+ E i0 := { toFun := η, map_zero' := by simp [η], map_add' := hηadd }
  -- characteristic
  obtain ⟨p, hchar⟩ := CharP.exists (E i0)
  have hp : p.Prime := CharP.char_is_prime (E i0) p
  have hpε : ∃ N, (p : R) ^ N * ε = 0 := by
    have h0 : π ((p : R) * ε) = 0 := hker _ (by simp [Matrix.natCast_apply, CharP.cast_eq_zero])
    obtain ⟨N, hN⟩ := hnil _ h0
    refine ⟨N + 1, ?_⟩
    have h1 : ((p : R) * ε) ^ N = (p : R) ^ N * ε ^ N := (Nat.cast_commute p ε).mul_pow N
    have h2 : ε ^ N * ε = ε := by
      clear h1 hN
      induction N with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_assoc, hεε, ih]
    have h3 : (p : R) ^ N * ε = 0 := by
      rw [← h2, ← mul_assoc, ← h1, hN, zero_mul]
    rw [pow_succ', mul_assoc, h3, mul_zero]
  obtain ⟨N, hpN⟩ := hpε
  have hpow_comm : ∀ y : R, (p : R) ^ N * y = y * (p : R) ^ N := fun y =>
    ((Nat.cast_commute p y).pow_left N).eq
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := (E i0)ˣ)
  obtain ⟨t0, ht0⟩ := hπ (Pi.single i0 (Matrix.scalar (Fin (d i0)) (θ : E i0)))
  have hηt0 : η (t0 * ε) = θ := by rw [hηmul, hηε, mul_one]; simp [η, ht0]
  -- a commutative-type subring
  obtain ⟨C, hCZ, hCt, hCc⟩ : ∃ C : Subring R, Subring.center R ≤ C ∧ t0 * ε ∈ C ∧ Nat.card C ∣ c := by
    by_cases h : t0 * ε ∈ Subring.center R
    · exact ⟨Subring.center R, le_rfl, h, hcz⟩
    · refine ⟨Subring.centralizer {t0 * ε}, Subring.center_le_centralizer _, ?_, (hc _ h).dvd⟩
      rw [Subring.mem_centralizer_iff]; rintro _ rfl; rfl
  let P : AddSubgroup R :=
    { carrier := {y | y ∈ C ∧ (p : R) ^ N * y = 0}
      zero_mem' := ⟨C.zero_mem, by simp⟩
      add_mem' := by rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨C.add_mem h1 h3, by rw [mul_add, h2, h4, add_zero]⟩
      neg_mem' := by rintro a ⟨h1, h2⟩; exact ⟨C.neg_mem h1, by rw [mul_neg, h2, neg_zero]⟩ }
  have hPc : Nat.card P ∣ c :=
    (AddSubgroup.card_dvd_of_le (H := P) (K := C.toAddSubgroup) (fun y hy => hy.1)).trans hCc
  have hPp : ∃ a, Nat.card P = p ^ a := by
    haveI := Fact.mk hp
    have : IsPGroup p (Multiplicative P) := by
      intro g
      refine ⟨N, ?_⟩
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      apply Subtype.ext
      have := g.toAdd.2.2
      rw [AddSubgroup.coe_nsmul, nsmul_eq_mul, Nat.cast_pow]
      exact this
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 this
    exact ⟨a, by rw [← ha]; rfl⟩
  obtain ⟨n, hn⟩ := hPp
  have hPle : Nat.card P ≤ q ^ 2 := by rw [hn]; exact hb p n hp (hn ▸ hPc)
  -- K part
  let W : AddSubgroup R :=
    { carrier := {y | y ∈ K ∧ (p : R) ^ N * y = 0}
      zero_mem' := ⟨K.zero_mem, by simp⟩
      add_mem' := by rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨K.add_mem h1 h3, by rw [mul_add, h2, h4, add_zero]⟩
      neg_mem' := by rintro a ⟨h1, h2⟩; exact ⟨K.neg_mem h1, by rw [mul_neg, h2, neg_zero]⟩ }
  have hPbig : Nat.card (E i0) * Nat.card W ≤ Nat.card P := by
    let g : P →+ E i0 := ηh.comp P.subtype
    have hg : Function.Surjective g := by
      intro b
      by_cases hb0 : b = 0
      · exact ⟨0, by rw [hb0, map_zero]⟩
      · obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.2 (hθ (Units.mk0 b hb0)))
        have hn' : (θ : E i0) ^ n = b := by
          have := congrArg Units.val hn
          simpa using this
        have hεC : ε ∈ C := hCZ (hid _ hεε)
        refine ⟨⟨(t0 * ε) ^ n * ε, C.mul_mem (C.pow_mem hCt n) hεC, ?_⟩, ?_⟩
        · rw [← mul_assoc, hpow_comm, mul_assoc, hpN, mul_zero]
        · change η ((t0 * ε) ^ n * ε) = b
          rw [hηmul, hηε, mul_one, ← hn']
          clear hn hn'
          induction n with
          | zero => simp [hη1]
          | succ n ih => rw [pow_succ, hηmul, ih, hηt0, pow_succ]
    have h := AddSubgroup.card_mul_index g.ker
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hg, Nat.card_congr AddSubgroup.topEquiv.toEquiv] at h
    rw [← h, mul_comm]
    apply Nat.mul_le_mul_right
    refine Nat.card_le_card_of_injective (fun w : W => (⟨⟨w.1, hCZ (hK _ w.2.1), w.2.2⟩, ?_⟩ : g.ker)) ?_
    · rw [AddMonoidHom.mem_ker]
      change η w.1 = 0
      simp [η, hKπ _ w.2.1]
    · intro w w' h
      exact Subtype.ext (congrArg (fun t => t.1.1) h)
  let U := AddSubgroup.zmultiples (1 : E i0)
  have hU : 2 ≤ Nat.card U := by
    haveI : Nontrivial U := ⟨⟨⟨1, AddSubgroup.mem_zmultiples _⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card
  have hUq : Nat.card (E i0 ⧸ U) * Nat.card U = Nat.card (E i0) := (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup U).symm
  have hcount := count_range (adHom x) (fun r => (QuotientAddGroup.mk (η r) : E i0 ⧸ U)) W (by
    intro r r' h
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨n, hn⟩ := h
    have hz : π ((r' - r - (n : R)) * ε) = 0 := by
      apply hker
      have : η r' - η r - (n : E i0) = 0 := by
        rw [zsmul_one] at hn; rw [hn]; ring
      rw [map_sub, map_sub, map_intCast]
      simpa [η, Matrix.intCast_apply] using this
    have e1 : adHom x r - adHom x r' = x * ((r' - r - (n : R)) * ε) - ((r' - r - (n : R)) * ε) * x := by
      change (r * x - x * r) - (r' * x - x * r') = _
      have h1 : ((r' - r - (n : R)) * ε) * x = (r' - r - (n : R)) * x := by rw [mul_assoc, xa]
      have h2 : x * ((r' - r - (n : R)) * ε) = x * (r' - r - (n : R)) := by
        rw [hεc, ← mul_assoc, hεc, xa]
      have h3 : x * (n : R) = n * x := (Int.cast_commute n x).eq.symm
      rw [h1, h2]
      simp only [mul_sub, sub_mul, h3]; abel
    have hpx : (p : R) ^ N * x = 0 := by rw [← xa, ← mul_assoc, hpN, zero_mul]
    refine ⟨?_, ?_⟩
    · rw [e1]
      exact K.sub_mem (hJr _ _ hz hxI) (hJl _ _ hz hxI)
    · change (p : R) ^ N * ((r * x - x * r) - (r' * x - x * r')) = 0
      have h4 : ∀ s, (p : R) ^ N * (s * x) = 0 := by
        intro s; rw [← mul_assoc, hpow_comm, mul_assoc, hpx, mul_zero]
      have h5 : ∀ s, (p : R) ^ N * (x * s) = 0 := by
        intro s; rw [← mul_assoc, hpx, zero_mul]
      simp only [mul_sub, h4, h5, sub_zero])
  rw [hi x hx] at hcount
  have : 2 * i ≤ q ^ 2 := by
    calc 2 * i ≤ Nat.card U * (Nat.card (E i0 ⧸ U) * Nat.card W) := Nat.mul_le_mul hU hcount
      _ = Nat.card (E i0) * Nat.card W := by rw [← hUq]; ring
      _ ≤ _ := hPbig.trans hPle
  omega

lemma idem_case {R : Type u} [Ring R] [Finite R] {q : ℕ} (hq : 2 ≤ q)
    {e : R} (hee : e * e = e) (hec : e ∉ Subring.center R)
    (hc : ∀ x : R, x ∉ Subring.center R → Nat.card (Subring.centralizer ({x} : Set R)) = q ^ 2)
    (hcomm : ∀ x : R, x ∉ Subring.center R → ∀ a b, a * x = x * a → b * x = x * b → a * b = b * a)
    (hi : ∀ x : R, x ∉ Subring.center R → Nat.card (adHom x).range = q ^ 2)
    (hZ : Nat.card (Subring.center R) = q) (hR : Nat.card R = q ^ (2 ^ 2))
    (hM : ∀ e : R, e * e = e → e ∉ Subring.center R → Nat.card (pM e) = q) :
    ∃ (E : Type u) (_ : Field E), Nat.card E = q ∧ Nonempty (R ≃+* Matrix (Fin 2) (Fin 2) E) := by
  classical
  obtain ⟨v, d, E, hF, hfin, π, hπ, hN, hd1⟩ := exists_quot R
  haveI : ∀ i, Fintype (E i) := fun i => Fintype.ofFinite _
  have hnil : ∀ j, π j = 0 → IsNilpotent j := by
    intro j hj
    obtain ⟨N, hN⟩ := hN
    refine ⟨N, ?_⟩
    have : j ^ N ∈ (RingHom.ker π) ^ N := Ideal.pow_mem_pow hj N
    rw [hN] at this
    exact (Submodule.mem_bot R).1 this
  have hnz : ∀ e : R, e * e = e → e ∉ Subring.center R → ∃ x ∈ pM e, x ≠ 0 := by
    intro e h1 h2
    by_contra h
    push Not at h
    have : pM e = ⊥ := (AddSubgroup.eq_bot_iff_forall _).2 h
    have h3 := hM e h1 h2
    rw [this, AddSubgroup.card_bot] at h3
    omega
  have hgen : ∀ e : R, e * e = e → e ∉ Subring.center R → ∀ x ∈ pM e, x ≠ 0 → ∀ m ∈ pM e,
      ∃ s, s * e = e * s ∧ m = s * x - x * s := fun e h1 h2 x hx h0 =>
    (pM_gen hi h1 h2 (hc e h2) hx h0).1
  by_cases hbig : ∃ i, 2 ≤ d i
  · obtain ⟨i, hdi⟩ := hbig
    obtain ⟨e', he', hpe⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker π
      (fun x hx => hnil x hx) (pe_complete (E := E)) (fun i => hπ _)
    let a : Fin (d i) := ⟨0, by omega⟩
    let b : Fin (d i) := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b]
    set g := e' ⟨i, a⟩ with hgdef
    have hpg : π g = pe i a a := congrFun hpe ⟨i, a⟩
    have hgg : g * g = g := he'.idem _
    obtain ⟨T, hT⟩ := hπ (pe i a b)
    have hba0 : (pe i a b : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i)) * pe i a a = 0 := by
      apply mul_pe_zero
      intro t; simp [pe, Matrix.single_apply, hab.symm]
    have hne0 : (pe i a b : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (E i)) ≠ 0 := by
      intro h
      have := congrFun (congrFun (congrFun h i) a) b
      simp [pe] at this
    have hgc : g ∉ Subring.center R := by
      intro h
      have h1 := congrArg π (Subring.mem_center_iff.1 h T)
      rw [map_mul, map_mul, hT, hpg, pe_mul_same, hba0] at h1
      exact hne0 h1.symm
    have hJ0 : ∀ x ∈ pM g, π x = 0 → x = 0 := by
      intro x hx hx0
      by_contra h0
      have hT' : g * T - g * T * g ∈ pM g := by
        constructor
        · simp only [mul_sub, ← mul_assoc, hgg]
        · simp only [sub_mul, mul_assoc, hgg, sub_self]
      obtain ⟨s, _, hs⟩ := hgen g hgg hgc x hx h0 _ hT'
      have := congrArg π hs
      rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, hx0, hpg, hT, pe_mul_same, hba0,
        mul_zero, zero_mul, sub_zero, sub_zero] at this
      exact hne0 this
    have hqA : q ≤ Nat.card (E i) ^ (d i - 1) := by
      have hinj : Function.Injective (fun (m : pM g) (s : {s : Fin (d i) // s ≠ a}) => π m.1 i a s.1) := by
        intro m m' h
        have hd : m.1 - m'.1 ∈ pM g := (pM g).sub_mem m.2 m'.2
        have h0 : π (m.1 - m'.1) = 0 := by
          rw [← hd.1, map_mul, hpg]
          apply pe_mul_zero
          intro t
          by_cases ht : t = a
          · have h2 := congrArg (fun r => π r i a a) hd.2
            simp only [map_mul, hpg, map_zero, Pi.mul_apply, Pi.zero_apply, Matrix.zero_apply, pe,
              Pi.single_eq_same, Matrix.mul_single_apply_same, mul_one] at h2
            rw [ht]; exact h2
          · have := congrFun h ⟨t, ht⟩
            rw [map_sub]; exact sub_eq_zero.2 this
        exact Subtype.ext (sub_eq_zero.1 (hJ0 _ hd h0))
      have h := Nat.card_le_card_of_injective _ hinj
      rw [hM g hgg hgc, Nat.card_fun] at h
      have c1 : Nat.card {s : Fin (d i) // s ≠ a} = d i - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]; simp
      rwa [c1] at h
    have hpos : ∀ i, 1 ≤ Nat.card (E i) ^ d i := fun i => Nat.one_le_iff_ne_zero.2 (by
      have : 0 < Nat.card (E i) := Nat.card_pos
      positivity)
    have h2 : Nat.card (E i) ^ d i ≤ q ^ 2 := by
      refine (Finset.single_le_prod' (f := fun i => Nat.card (E i) ^ d i) (fun i _ => hpos i) (Finset.mem_univ i)).trans ?_
      rw [← hc e hec]
      exact prod_bound π hπ e
    let G : R →+* Matrix (Fin (d i)) (Fin (d i)) (E i) := (Pi.evalRingHom _ i).comp π
    have hG : Function.Surjective G := (Function.surjective_eval i).comp hπ
    have hcM : Nat.card (Matrix (Fin (d i)) (Fin (d i)) (E i)) = Nat.card (E i) ^ (d i ^ 2) := by
      simp [Matrix, Nat.card_pi, ← pow_mul, sq]
    have h3 := Nat.card_le_card_of_surjective G hG
    rw [hcM, hR] at h3
    have h1 : q ^ (2 * 2 - 2) ≤ Nat.card (E i) ^ (2 * d i - 2) := by
      have e1 : 2 * d i - 2 = (d i - 1) * 2 := by omega
      rw [e1, pow_mul]
      exact Nat.pow_le_pow_left hqA 2
    obtain ⟨e1, e2⟩ := num_final hq le_rfl hdi h1 h2 h3
    have hb : Function.Bijective G := by
      refine (Nat.bijective_iff_surjective_and_card G).2 ⟨hG, ?_⟩
      rw [hcM, hR, e1, e2]
    refine ⟨E i, hF i, e2, ⟨?_⟩⟩
    rw [← e1]
    exact RingEquiv.ofBijective G hb
  · exfalso
    push Not at hbig
    have hScomm : ∀ x y, π (x * y) = π y * π x := by
      intro x y
      rw [map_mul]
      funext i
      ext s t
      have hs : ∀ a b : Fin (d i), a = b := by
        intro a b; have := hbig i; have := a.2; have := b.2; exact Fin.ext (by omega)
      rw [Pi.mul_apply, Pi.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hs s k, hs t k, mul_comm]
    have hMJ : ∀ e : R, ∀ m ∈ pM e, π m = 0 := by
      intro e m hm
      rw [← hm.1, hScomm, ← map_mul, hm.2, map_zero]
    have hkill : ∀ e : R, e * e = e → e ∉ Subring.center R → ∀ j, π j = 0 → j * e = e * j →
        ∀ m ∈ pM e, j * m = 0 ∧ m * j = 0 := by
      intro e h1 h2
      have hP : ∃ N, ∀ m ∈ pM e, m ∈ (RingHom.ker π) ^ N → m = 0 := by
        obtain ⟨N, h⟩ := hN
        refine ⟨N, fun x _ hx => ?_⟩
        rw [h] at hx
        exact (Submodule.mem_bot R).1 hx
      have g1 := Nat.find_spec hP
      have g0 : Nat.find hP ≠ 0 := by
        intro h
        rw [h] at g1
        obtain ⟨x, hx, hx0⟩ := hnz e h1 h2
        exact hx0 (g1 x hx (by
          rw [Submodule.pow_zero, Submodule.one_eq_span]
          exact Submodule.mem_span_singleton.2 ⟨x, by simp⟩))
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero g0
      have g2 := Nat.find_min hP (m := s) (by omega)
      push Not at g2
      obtain ⟨x, hx, hxs, hx0⟩ := g2
      rw [hs] at g1
      have kx : ∀ j, π j = 0 → j * e = e * j → j * x = 0 ∧ x * j = 0 := by
        intro j hj hje
        constructor
        · apply g1
          · exact ⟨by rw [← mul_assoc, ← hje, mul_assoc, hx.1], by rw [mul_assoc, hx.2, mul_zero]⟩
          · rw [Nat.succ_eq_add_one, Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hj hxs
        · apply g1
          · exact ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hje, ← mul_assoc, hx.2, zero_mul]⟩
          · rw [Nat.succ_eq_add_one, Submodule.pow_succ]; exact Ideal.mul_mem_mul hxs hj
      intro j hj hje m hm
      obtain ⟨t, ht, rfl⟩ := hgen e h1 h2 x hx hx0 m hm
      have k1 := kx (j * t) (by rw [map_mul, hj, zero_mul]) (by rw [mul_assoc, ht, ← mul_assoc, hje, mul_assoc])
      have k2 := kx (t * j) (by rw [map_mul, hj, mul_zero]) (by rw [mul_assoc, hje, ← mul_assoc, ht, mul_assoc])
      have k3 := kx j hj hje
      constructor
      · rw [mul_sub, ← mul_assoc, k1.1, ← mul_assoc, k3.1]; simp
      · rw [sub_mul, mul_assoc, k3.2, mul_assoc, k2.2]; simp
    have hff : (1 - e) * (1 - e) = 1 - e := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hee]; abel
    have hfc : (1 - e) ∉ Subring.center R := by
      intro h
      apply hec
      have := (Subring.center R).sub_mem (Subring.one_mem _) h
      rwa [sub_sub_cancel] at this
    have hcen : ∀ w, π w = 0 → w * e = e * w → w ∈ Subring.center R := by
      intro w hw hwe
      have hwf : w * (1 - e) = (1 - e) * w := by rw [mul_sub, sub_mul, hwe]; simp
      rw [Subring.mem_center_iff]
      intro r
      have m1 : e * r - e * r * e ∈ pM e := by
        constructor
        · simp only [mul_sub, ← mul_assoc, hee]
        · simp only [sub_mul, mul_assoc, hee, sub_self]
      have m2 : r * e - e * r * e ∈ pM (1 - e) := by
        rw [mem_pM_compl]
        constructor
        · simp only [mul_sub, ← mul_assoc, hee, sub_self]
        · simp only [sub_mul, mul_assoc, hee]
      have k1 := hkill e hee hec w hw hwe _ m1
      have k2 := hkill (1 - e) hff hfc w hw hwf _ m2
      set A := e * r * e + (r - e * r - r * e + e * r * e) with hA
      have hAe : A * e = e * A := by
        rw [hA]
        simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, hee]
        simp only [mul_assoc, hee]
        abel
      have hAw := hcomm e hec A w hAe hwe
      have hr : r = A + (e * r - e * r * e) + (r * e - e * r * e) := by rw [hA]; abel
      rw [hr, add_mul, add_mul, mul_add, mul_add, k1.1, k1.2, k2.1, k2.2, hAw]
    obtain ⟨x, hx, hx0⟩ := hnz e hee hec
    let W : AddSubgroup R :=
      { carrier := {y | y ∈ Subring.center R ∧ π y = 0}
        zero_mem' := ⟨Subring.zero_mem _, map_zero _⟩
        add_mem' := by rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨Subring.add_mem _ h1 h3, by rw [map_add, h2, h4, add_zero]⟩
        neg_mem' := by rintro a ⟨h1, h2⟩; exact ⟨Subring.neg_mem _ h1, by rw [map_neg, h2, neg_zero]⟩ }
    have hWq : Nat.card W < q := by
      rw [← hZ]
      refine Set.ncard_lt_ncard (s := (W : Set R)) (t := (Subring.center R : Set R))
        ⟨fun y hy => hy.1, fun h => ?_⟩ (Set.toFinite _)
      obtain ⟨n, hn⟩ := hnil 1 (h (Subring.one_mem _)).2
      rw [one_pow] at hn
      exact hx0 (by rw [← mul_one x, hn, mul_zero])
    have hmem : ∀ r, e * r * x - x * (r - r * e) ∈ pM e := by
      intro r
      constructor
      · simp only [mul_sub, ← mul_assoc, hee, hx.1]
      · have : (e * r * x - x * (r - r * e)) * e = e * r * (x * e) - x * (r * e - r * (e * e)) := by noncomm_ring
        rw [this, hx.2, hee]; simp
    have hdec : ∀ r, adHom x r - (e * r * x - x * (r - r * e)) ∈ W := by
      intro r
      set n := r * e - e * r * e with hn
      have hnM : n ∈ pM (1 - e) := by
        rw [mem_pM_compl]
        constructor
        · simp only [hn, mul_sub, ← mul_assoc, hee, sub_self]
        · simp only [hn, sub_mul, mul_assoc, hee]
      obtain ⟨n1, n2⟩ := (mem_pM_compl e n).1 hnM
      have : adHom x r - (e * r * x - x * (r - r * e)) = n * x - x * n := by
        change r * x - x * r - _ = _
        have h1 : n * x = r * x - e * r * x := by
          rw [hn, sub_mul, mul_assoc r e x, mul_assoc (e * r) e x, hx.1]
        have h2 : x * n = x * (r * e) := by
          rw [hn, mul_sub, mul_assoc e r e, ← mul_assoc x e, hx.2]; simp
        rw [h1, h2, mul_sub]; abel
      rw [this]
      have z1 : π x = 0 := hMJ e x hx
      apply W.sub_mem
      · have p0 : π (n * x) = 0 := by rw [map_mul, z1, mul_zero]
        exact ⟨hcen _ p0 (by rw [mul_assoc, hx.2, ← mul_assoc, n1]; simp), p0⟩
      · have p0 : π (x * n) = 0 := by rw [map_mul, z1, zero_mul]
        exact ⟨hcen _ p0 (by rw [mul_assoc, n2, ← mul_assoc, hx.1]), p0⟩
    have hcount := count_range (adHom x) (fun r => (⟨_, hmem r⟩ : pM e)) W (by
      intro r r' h
      have h1 := congrArg Subtype.val h
      simp only at h1
      have h2 := W.sub_mem (hdec r) (hdec r')
      rw [h1, sub_sub_sub_cancel_right] at h2
      exact h2)
    rw [hi x (pM_not_center hx hx0), hM e hee hec] at hcount
    have : q * Nat.card W < q * q := Nat.mul_lt_mul_of_pos_left hWq (by omega)
    nlinarith

lemma mat_two_comm {F : Type*} [Field F] [Finite F] (x : Matrix (Fin 2) (Fin 2) F)
    (hx : ∃ y, x * y ≠ y * x) :
    Nat.card (Subring.centralizer ({x} : Set (Matrix (Fin 2) (Fin 2) F))) = Nat.card F ^ 2 ∧
    ∀ a b, a * x = x * a → b * x = x * b → a * b = b * a := by
  constructor
  · apply le_antisymm
    · have := mat_centralizer_card le_rfl x hx
      have e : Nat.card F ^ (2 ^ 2) = Nat.card F ^ 2 * Nat.card F ^ (2 * 2 - 2) := by rw [← pow_add]; norm_num
      rw [e] at this
      have h0 : 0 < Nat.card F := Nat.card_pos
      exact Nat.le_of_mul_le_mul_right this (by positivity)
    · exact cent_ge x
  · obtain ⟨v, φ, h0, h1⟩ := mat_test x hx
    -- a matrix commuting with x is determined by its value at v
    have key : ∀ c : Matrix (Fin 2) (Fin 2) F, c * x = x * c → c.mulVec v = 0 → c = 0 := by
      intro c hc hv
      have hv2 : c.mulVec (x.mulVec v) = 0 := by
        rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      have hdet : v 0 * (x.mulVec v) 1 - v 1 * (x.mulVec v) 0 ≠ 0 := by
        intro hd
        simp only [dotProduct, Fin.sum_univ_two] at h0 h1
        set w := x.mulVec v
        have a1 : v 0 = 0 := by linear_combination (-(v 0)) * h1 + w 0 * h0 + φ 1 * hd
        have a2 : v 1 = 0 := by linear_combination (-(v 1)) * h1 + w 1 * h0 - φ 0 * hd
        have hw : v = 0 := by ext i; fin_cases i <;> simp [a1, a2]
        have : w = 0 := by simp [w, hw]
        rw [this] at h1; simp at h1
      ext i j
      have g1 := congrFun hv i
      have g2 := congrFun hv2 i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at g1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at g2
      have b0 : c i 0 = 0 := by
        apply (mul_eq_zero.1 (_ : c i 0 * (v 0 * (x.mulVec v) 1 - v 1 * (x.mulVec v) 0) = 0)).resolve_right hdet
        linear_combination (x.mulVec v) 1 * g1 - v 1 * g2
      have b1 : c i 1 = 0 := by
        apply (mul_eq_zero.1 (_ : c i 1 * (v 0 * (x.mulVec v) 1 - v 1 * (x.mulVec v) 0) = 0)).resolve_right hdet
        linear_combination -(x.mulVec v) 0 * g1 + v 0 * g2
      fin_cases j
      · exact b0
      · exact b1
    have hform : ∀ a : Matrix (Fin 2) (Fin 2) F, a * x = x * a → ∃ s t : F, a = s • (1 : Matrix (Fin 2) (Fin 2) F) + t • x := by
      intro a ha
      -- solve a v = s v + t x v
      set w := x.mulVec v with hw
      have hdet : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
        intro hd
        simp only [dotProduct, Fin.sum_univ_two] at h0 h1
        have a1 : v 0 = 0 := by linear_combination (-(v 0)) * h1 + w 0 * h0 + φ 1 * hd
        have a2 : v 1 = 0 := by linear_combination (-(v 1)) * h1 + w 1 * h0 - φ 0 * hd
        have hv0 : v = 0 := by ext i; fin_cases i <;> simp [a1, a2]
        have : w = 0 := by simp [w, hv0]
        rw [this] at h1; simp at h1
      set y := a.mulVec v with hy
      refine ⟨(y 0 * w 1 - y 1 * w 0) / (v 0 * w 1 - v 1 * w 0), (v 0 * y 1 - v 1 * y 0) / (v 0 * w 1 - v 1 * w 0), ?_⟩
      rw [← sub_eq_zero]
      apply key
      · simp only [sub_mul, mul_sub, add_mul, mul_add, ha, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      · rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hy, ← hw]
        ext i
        fin_cases i
        · change y 0 - ((y 0 * w 1 - y 1 * w 0) / (v 0 * w 1 - v 1 * w 0) * v 0 + (v 0 * y 1 - v 1 * y 0) / (v 0 * w 1 - v 1 * w 0) * w 0) = 0
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_zero, eq_div_iff hdet]; ring
        · change y 1 - ((y 0 * w 1 - y 1 * w 0) / (v 0 * w 1 - v 1 * w 0) * v 1 + (v 0 * y 1 - v 1 * y 0) / (v 0 * w 1 - v 1 * w 0) * w 1) = 0
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_zero, eq_div_iff hdet]; ring
    intro a b ha hb
    obtain ⟨s, t, rfl⟩ := hform a ha
    obtain ⟨s', t', rfl⟩ := hform b hb
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
    rw [mul_comm s' s, mul_comm t' t, mul_comm t' s, mul_comm s' t]
    abel

lemma recognition_two (F : Type*) [Field F] [Finite F]
    (R : Type*) [Ring R] (h : sameGraph R (Matrix (Fin 2) (Fin 2) F)) :
    Nonempty (R ≃+* Matrix (Fin 2) (Fin 2) F) := by
  classical
  obtain ⟨f, hf⟩ := h
  haveI : Finite (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Finite (Fin 2 → Fin 2 → F))
  haveI : Finite (Vertex R) := Finite.of_equiv _ f.symm
  obtain ⟨y0, hy0, -⟩ := mat_shift (F := F) (m := 2) le_rfl
  haveI : Finite R := finite_of_vertex (f.symm ⟨y0, hy0⟩)
  set q := Nat.card F with hqdef
  have hq : 2 ≤ q := Finite.one_lt_card
  have hZB := card_center_matrix F 2 le_rfl
  have hB : Nat.card (Matrix (Fin 2) (Fin 2) F) = q ^ 4 := by
    simp [Matrix, Nat.card_pi, ← pow_mul, hqdef]
  set z := Nat.card (Subring.center R) with hz
  have hz0 : 0 < z := Nat.card_pos
  have hR : Nat.card R + q = q ^ 4 + z := by
    have h1 := card_ring_eq (Matrix (Fin 2) (Fin 2) F)
    rw [hB, hZB] at h1
    rw [card_ring_eq, h1, Nat.card_congr f]; omega
  have hnc : ∃ x : R, x ∉ Subring.center R :=
    ⟨(f.symm ⟨y0, hy0⟩).val, fun h => (mem_center_iff' _).1 h (f.symm ⟨y0, hy0⟩).2⟩
  have hcent : ∀ x : R, x ∉ Subring.center R →
      Nat.card (Subring.centralizer ({x} : Set R)) + q = q ^ 2 + z := by
    intro x hx
    rw [mem_center_iff', not_not] at hx
    have := card_centralizer_transfer f hf ⟨x, hx⟩
    rwa [hZB, (mat_two_comm _ (f ⟨x, hx⟩).2).1] at this
  have hcomm : ∀ x : R, x ∉ Subring.center R → ∀ a b, a * x = x * a → b * x = x * b → a * b = b * a := by
    intro x hx a b ha hb
    rw [mem_center_iff', not_not] at hx
    by_cases ha' : ∃ y, a * y ≠ y * a
    · by_cases hb' : ∃ y, b * y ≠ y * b
      · have h1 := (comm_transfer f hf ⟨a, ha'⟩ ⟨x, hx⟩).1 ha
        have h2 := (comm_transfer f hf ⟨b, hb'⟩ ⟨x, hx⟩).1 hb
        exact (comm_transfer f hf ⟨a, ha'⟩ ⟨b, hb'⟩).2 ((mat_two_comm _ (f ⟨x, hx⟩).2).2 _ _ h1 h2)
      · push Not at hb'; exact (hb' a).symm
    · push Not at ha'; exact ha' b
  obtain ⟨x0, hx0⟩ := hnc
  set c := Nat.card (Subring.centralizer ({x0} : Set R)) with hcdef
  have hcc := hcent x0 hx0
  have hc : ∀ x : R, x ∉ Subring.center R → Nat.card (Subring.centralizer ({x} : Set R)) = c := by
    intro x hx; have := hcent x hx; omega
  have hcz : z ∣ c := AddSubgroup.card_dvd_of_le (H := (Subring.center R).toAddSubgroup)
    (K := (Subring.centralizer ({x0} : Set R)).toAddSubgroup) (Subring.center_le_centralizer _)
  have hc0 : 0 < c := Nat.card_pos
  set i := Nat.card (adHom x0).range with hidef
  have hci : c * i = Nat.card R := card_adHom x0
  have hi : ∀ x : R, x ∉ Subring.center R → Nat.card (adHom x).range = i := by
    intro x hx
    have h1 := card_adHom x
    rw [hc x hx, ← hci] at h1
    exact Nat.eq_of_mul_eq_mul_left hc0 h1
  obtain ⟨u, hu⟩ := hcz
  have h1 : z * u + q = q ^ 2 + z := by rw [← hu]; exact hcc
  have h2 : z * u * i + q = q ^ 4 + z := by rw [← hu, hci]; exact hR
  by_cases hid : ∀ e : R, e * e = e → e ∈ Subring.center R
  · exfalso
    obtain ⟨hu2, h3⟩ := num_basic hq hz0 h1 h2
    refine no_idem (q := q) ⟨x0, hx0⟩ hc ⟨u, hu⟩ hi ?_ ?_ hid
    · intro r a hr hra
      have d1 : z ∣ q ^ 2 - q := by
        have : z * u = (q ^ 2 - q) + z := by
          have : q ≤ q ^ 2 := by nlinarith
          omega
        exact (Nat.dvd_add_left (dvd_refl z)).1 (this ▸ Dvd.intro u rfl)
      have d2 : u ∣ q ^ 2 + q := (Nat.dvd_add_right (Dvd.intro i rfl)).1 (h3 ▸ Dvd.intro _ rfl)
      have d3 : r ^ a ∣ q ^ 2 * (q ^ 2 - 1) := by
        have e : q ^ 2 * (q ^ 2 - 1) = (q ^ 2 - q) * (q ^ 2 + q) := by
          have g1 : q ≤ q ^ 2 := by nlinarith
          have g2 : 1 ≤ q ^ 2 := by nlinarith
          zify [g1, g2]; ring
        rw [e]; exact hra.trans (hu ▸ Nat.mul_dvd_mul d1 d2)
      have hpos : 0 < q ^ 2 - 1 := by
        have : 4 ≤ q ^ 2 := by nlinarith
        omega
      by_cases hrq : r ∣ q ^ 2
      · have hcop : Nat.Coprime (r ^ a) (q ^ 2 - 1) := by
          apply Nat.Coprime.pow_left
          rw [Nat.Prime.coprime_iff_not_dvd hr]
          intro h
          have : r ∣ 1 := by
            have h4 := Nat.dvd_sub hrq h
            rwa [Nat.sub_sub_self (by nlinarith)] at h4
          exact hr.one_lt.ne' (Nat.dvd_one.1 this)
        exact Nat.le_of_dvd (by positivity) (hcop.dvd_of_dvd_mul_right d3)
      · have hcop : Nat.Coprime (r ^ a) (q ^ 2) :=
          Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hr).2 hrq)
        exact (Nat.le_of_dvd hpos (hcop.dvd_of_dvd_mul_left d3)).trans (Nat.sub_le _ _)
    · by_contra h
      push Not at h
      have : u * (2 * i) ≤ u * q ^ 2 := Nat.mul_le_mul_left _ h
      nlinarith
  · push Not at hid
    obtain ⟨e, hee, hec⟩ := hid
    have hall : ∀ e : R, e * e = e → e ∉ Subring.center R →
        z = q ∧ Nat.card (pM e) = q ∧ Nat.card (pM (1 - e)) = q ∧ u = q := by
      intro e hee hec
      have hff : (1 - e) * (1 - e) = 1 - e := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, hee]; abel
      have hfc : (1 - e) ∉ Subring.center R := by
        intro h
        apply hec
        have := (Subring.center R).sub_mem (Subring.one_mem _) h
        rwa [sub_sub_cancel] at this
      have hdv : ∀ e : R, e * e = e → e ∉ Subring.center R → Nat.card (pM e) ∣ u := by
        intro e hee hec
        by_cases h : ∃ x ∈ pM e, x ≠ 0
        · obtain ⟨x, hx, h0⟩ := h
          have := (pM_gen hi hee hec (hc e hec) hx h0).2
          rw [hu] at this
          exact Nat.dvd_of_mul_dvd_mul_left hz0 this
        · push Not at h
          rw [(AddSubgroup.eq_bot_iff_forall _).2 h, AddSubgroup.card_bot]
          exact one_dvd _
      exact num_two hq hz0 h1 h2 ((hi e hec).symm.trans (pM_card hee)) (hdv e hee hec) (hdv _ hff hfc)
    obtain ⟨hzq, -, -, huq⟩ := hall e hee hec
    have hcq : c = q ^ 2 := by omega
    have hRq : Nat.card R = q ^ (2 ^ 2) := by
      have : q ^ (2 ^ 2) = q ^ 4 := by norm_num
      omega
    have hiq : i = q ^ 2 := by
      have : q ^ 2 * i = q ^ 2 * q ^ 2 := by
        rw [← hcq, hci, hRq, hcq, ← pow_add]; norm_num
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    obtain ⟨E, hE, hcE, ⟨φ⟩⟩ := idem_case hq hee hec (fun x hx => (hc x hx).trans hcq) hcomm
      (fun x hx => (hi x hx).trans hiq) (hz.symm.trans hzq) hRq (fun e h1 h2 => (hall e h1 h2).2.1)
    haveI : Finite E := Nat.finite_of_card_ne_zero (by rw [hcE]; omega)
    haveI := Fintype.ofFinite E
    haveI := Fintype.ofFinite F
    have e : E ≃+* F := FiniteField.ringEquivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcE])
    exact ⟨φ.trans e.mapMatrix⟩

end Prove2MeMatrixRingRecognition.Proof_recognition

open Prove2MeMatrixRingRecognition.Proof_recognition

theorem Prove2MeMatrixRingRecognition.recognition (F : Type*) [Field F] [Finite F] (m : ℕ) (hm : 2 ≤ m)
    (R : Type*) [Ring R] (h : sameGraph R (Matrix (Fin m) (Fin m) F)) :
    Nonempty (R ≃+* Matrix (Fin m) (Fin m) F) := by
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · have : m = 2 := by omega
    subst this
    exact recognition_two F R h
  · exact recognition_ge_three F m h3 R h
