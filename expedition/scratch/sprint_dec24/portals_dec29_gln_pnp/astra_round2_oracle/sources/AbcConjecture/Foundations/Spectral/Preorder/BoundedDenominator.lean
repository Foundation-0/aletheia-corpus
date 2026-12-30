module

public import AbcConjecture.Foundations.Spectral.Tensor

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def IsBoundedDenomRestriction (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ IsIntegerRestriction ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem IsIntegerRestriction.smul_both (h : IsIntegerRestriction S T) (c : ℚ) : IsIntegerRestriction (c • S) (c • T) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun x => by rw [tensorImage_smul, Pi.smul_apply, Pi.smul_apply, hA]⟩

theorem IsIntegerRestriction.smul_int [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : IsIntegerRestriction ((c : ℚ) • S) S := by
  obtain ⟨u⟩ := ‹Nonempty V›
  refine IsIntegerRestriction.sub (fun v _ => if v = u then c else 1) (fun _ x => x) fun x => ?_
  simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem IsBoundedDenomRestriction.one_le (h : IsBoundedDenomRestriction H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact (Nat.one_le_cast.2 hq).trans hH

theorem IsIntegerRestriction.denomRestriction_of_intRestriction (h : IsIntegerRestriction S T) (hH : 1 ≤ H) : IsBoundedDenomRestriction H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem Res.exists_ratRestriction_of_restriction [Nonempty V] (h : Res S T) : ∃ H, IsBoundedDenomRestriction H S T := by
  obtain ⟨q, hq, h⟩ := h.exists_intRestriction_of_restriction
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by simpa using h⟩

theorem IsBoundedDenomRestriction.mono (h : IsBoundedDenomRestriction H S T) (hH : H ≤ H') : IsBoundedDenomRestriction H' S T :=
  let ⟨q, hq, hqH, h⟩ := h
  ⟨q, hq, hqH.trans hH, h⟩

protected theorem IsBoundedDenomRestriction.trans (h : IsBoundedDenomRestriction H S T) (h' : IsBoundedDenomRestriction H' T U) : IsBoundedDenomRestriction (H * H') S U := by
  obtain ⟨q, hq, hqH, h⟩ := h
  obtain ⟨q', hq', hqH', h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hqH hqH' (by positivity) ((Nat.cast_nonneg q).trans hqH)
  · have := (h.smul_both q').trans h'
    rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this

theorem IsBoundedDenomRestriction.trans_intRestriction_right (h : IsBoundedDenomRestriction H S T) (h' : IsIntegerRestriction T U) : IsBoundedDenomRestriction H S U := by
  simpa using h.trans (h'.denomRestriction_of_intRestriction le_rfl)

theorem IsIntegerRestriction.trans_isBoundedDenomRestriction (h : IsIntegerRestriction S T) (h' : IsBoundedDenomRestriction H T U) : IsBoundedDenomRestriction H S U := by
  simpa using (h.denomRestriction_of_intRestriction le_rfl).trans h'

protected theorem IsBoundedDenomRestriction.kr {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : IsBoundedDenomRestriction H S T) (h' : IsBoundedDenomRestriction H' S' T') : IsBoundedDenomRestriction (H * H') (kr S S') (kr T T') := by
  obtain ⟨q, hq, hqH, h⟩ := h
  obtain ⟨q', hq', hqH', h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hqH hqH' (by positivity) ((Nat.cast_nonneg q).trans hqH)
  · convert h.kr h' using 1
    funext z
    simp only [kr, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    ring

protected theorem IsBoundedDenomRestriction.denomRestriction_kroneckerPi {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {H : ι → ℝ} (h : ∀ i, IsBoundedDenomRestriction (H i) (S i) (T i)) :
    IsBoundedDenomRestriction (∏ i, H i) (tensorProdFamily S) (tensorProdFamily T) := by
  choose q hq hqH h using h
  refine ⟨∏ i, q i, prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => hqH i
  · convert IsIntegerRestriction.intRestriction_kroneckerPi h using 1
    funext z
    simp [tensorProdFamily, prod_mul_distrib]

protected theorem IsBoundedDenomRestriction.pw (h : IsBoundedDenomRestriction H S T) (n : ℕ) : IsBoundedDenomRestriction (H ^ n) (pw n S) (pw n T) := by
  simpa [tensorPow_eq_kroneckerPi] using IsBoundedDenomRestriction.denomRestriction_kroneckerPi (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (H := fun _ => H) fun _ => h

theorem IsBoundedDenomRestriction.tensorPow_ratRestriction_of_le [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H) {m n : ℕ}
    (h : m ≤ n) : IsBoundedDenomRestriction (H ^ (n - m)) (pw m T) (pw n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  obtain ⟨t, ht⟩ := hT y
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hy (by simpa using ht)
  have htH : (t.natAbs : ℝ) ≤ H := by simpa [ht] using hH y
  rw [Nat.add_sub_cancel_left]
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.2 ht0) k, ?_, ?_⟩
  · push_cast
    exact pow_le_pow_left₀ (by positivity) htH k
  · have h1 : IsIntegerRestriction ((t : ℚ) ^ k • pw m T) (kr (pw m T) (pw k T)) :=
      IsIntegerRestriction.sub' (fun v x => (x, fun _ => y v)) fun x => by simp [kr, pw, ht, mul_comm]
    have h2 := ((IsIntegerRestriction.smul_int (t.sign ^ k) _).trans h1).trans (tensorPow_add₂ T m k).2
    have h3 : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
      rw [Int.cast_pow, ← mul_pow, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast, Nat.cast_pow]
    rwa [smul_smul, h3] at h2

theorem tableImage_kronecker_unitOn [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (B : ∀ v, X v → A × Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    tensorImage B (kr (unitOn (A := A) univ) T) x = ∑ a, tensorImage (fun v x y => B v x (a, y)) T x := by
  obtain ⟨u⟩ := ‹Nonempty V›
  simp only [tensorImage]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p : A × ∀ v, Y v => fun v => (p.1, p.2 v)) ?_ _ _ ?_ ?_
  · rintro ⟨a, y⟩ ⟨a', y'⟩ h
    have h' : ∀ v, a = a' ∧ y v = y' v := fun v => Prod.ext_iff.1 (congrFun h v)
    exact Prod.ext (h' u).1 (funext fun v => (h' v).2)
  · intro z hz
    have : ¬∀ v w, (z v).1 = (z w).1 := fun h =>
      hz ⟨((z u).1, fun v => (z v).2), funext fun v => Prod.ext (h u v) rfl⟩
    simp [kr, unitOn, this]
  · intro p
    simp [kr, unitOn]

theorem IsIntegerRestriction.exists_sum [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : IsIntegerRestriction S (kr (unitOn (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, IsIntegerRestriction (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => tensorImage (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB, tableImage_kronecker_unitOn, Finset.sum_apply]

end AbcFoundations
