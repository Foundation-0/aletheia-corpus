import PCurvature.Basic.FundamentalMatrix
import PCurvature.EquivalentForms.Eisenstein
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Polynomial.IsIntegral

namespace PCurvatureTheory.Converse
open Polynomial Finset
variable {R L : Type*} [CommRing R] [IsDomain R] [CharZero R] [Field L] [CharZero L]

theorem chain [Algebra R L] {B : Subalgebra R L} {I : Submodule B L} {E : L → L} (ha : ∀ a b, E (a + b) = E a + E b)
    (hm : ∀ a ∈ B, ∀ b ∈ B, E (a * b) - (a * E b + b * E a) ∈ I) (hc : ∀ c, E (algebraMap R L c) ∈ I) {y : L} (hy : y ∈ B) (P : R[X]) :
    E (aeval y P) - aeval y P.derivative * E y ∈ I := by
  induction P using Polynomial.induction_on with
  | C c => simpa using hc c
  | add P Q hP hQ => convert add_mem hP hQ using 1; simp only [map_add, ha]; ring
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C c * X ^ n = P at ih
    convert add_mem (hm _ (aeval (⟨y, hy⟩ : B) P).2 y hy) (I.smul_mem ⟨y, hy⟩ ih) using 1
    simp [Subalgebra.smul_def]; ring

variable (D : L →+ L) (hD : ∀ a b, D (a * b) = a * D b + b * D a)

include hD in
theorem iterate_mul (a b : L) (n : ℕ) : D^[n] (a * b) = ∑ i ∈ range (n + 1), n.choose i • (D^[i] a * D^[n - i] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_choose_succ_nsmul fun i j => D^[i] a * D^[j] b, Function.iterate_succ_apply', ih, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [map_nsmul, hD, Nat.succ_sub (mem_range_succ_iff.1 hi), Function.iterate_succ_apply', smul_add, mul_comm]

variable [Algebra R[X] L] [Algebra.IsAlgebraic R[X] L] (hi : Function.Injective (algebraMap R[X] L))
  (hf : ∀ a, D (algebraMap R[X] L a) = algebraMap R[X] L (derivative a))
include hi

include hD hf in
theorem exists_iterate_mem (y : L) : ∃ v, ∀ p : ℕ, p.Prime → D^[p] y / p ∈ Algebra.adjoin R[X] {y, v} := by
  obtain ⟨P, h0, h1⟩ := exists_simple_root hi (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨(aeval y P.derivative)⁻¹, fun p hp => ?_⟩
  set B := Algebra.adjoin R[X] {y, (aeval y P.derivative)⁻¹}
  have hy : y ∈ B := Algebra.subset_adjoin (by simp)
  have hv : (aeval y P.derivative)⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
  let I (c : L) : Submodule B L :=
    { carrier := {a | a / c ∈ B}
      add_mem' {a b} ha hb := show _ ∈ B from add_div a b c ▸ B.add_mem ha hb
      zero_mem' := by simp
      smul_mem' b a ha := show b.1 * a / c ∈ B from mul_div_assoc b.1 a c ▸ B.mul_mem b.2 ha }
  have hI (a c : L) : a ∈ I c ↔ a / c ∈ B := Iff.rfl
  have c1 := chain (I := I 1) D.map_add (by simp [hD]) (by simp [hf, hI]) hy
  simp only [hI, div_one] at c1
  have hy' : D y ∈ B := by simpa [h0, h1] using mul_mem hv (c1 P)
  have hB : Set.MapsTo D B B := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain rfl | rfl := ha
      · exact hy'
      have h : D (aeval y P.derivative) ∈ B := by
        simpa using add_mem (c1 P.derivative) (mul_mem (aeval (⟨y, hy⟩ : B) P.derivative.derivative).2 hy')
      have e := hD (aeval y P.derivative) (aeval y P.derivative)⁻¹
      rw [mul_inv_cancel₀ h1, show D 1 = 0 by simpa using hD 1 1, eq_comm, add_eq_zero_iff_eq_neg, ← eq_inv_mul_iff_mul_eq₀ h1] at e
      exact e ▸ B.mul_mem hv (neg_mem (mul_mem hv h))
    | algebraMap c => simp [hf]
    | add a b _ _ ha hb => exact D.map_add a b ▸ B.add_mem ha hb
    | mul a b ha hb ha' hb' => exact hD a b ▸ B.add_mem (B.mul_mem ha hb') (B.mul_mem hb ha')
  have hp0 : (p : L) ≠ 0 := by simpa using hp.ne_zero
  have hs {n : ℕ} (hn : p ∣ n) {a} (ha : a ∈ B) : n • a ∈ I p := by
    obtain ⟨n, rfl⟩ := hn
    simpa [hI, mul_assoc, hp0] using nsmul_mem ha n
  have := chain (I := I p) (iterate_map_add D p) (fun a ha b hb => ?_) (fun c => ?_) hy P
  · simpa [h0, h1, mul_div_assoc, neg_div] using B.mul_mem hv this
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hp.pos
    have := I (n + 1 : ℕ) |>.sum_mem (t := range n) fun i hi =>
      hs (hp.dvd_choose_self i.succ_ne_zero (by simpa using hi)) (B.mul_mem (hB.iterate (i + 1) ha) (hB.iterate (n - i) hb))
    convert this using 1
    rw [iterate_mul D hD, sum_range_succ, sum_range_succ']
    simp [-Function.iterate_succ]; ring
  · rw [← Function.Semiconj.iterate_right (fun a => (hf a).symm) p c, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, map_nsmul]
    exact hs (Nat.dvd_factorial hp.pos le_rfl) (B.algebraMap_mem _)

variable [IsIntegrallyClosed R] [Algebra.IsAlgebraic ℤ R]

theorem exists_dvd {s : Set L} (hs : s.Finite) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → ∀ f : R[X], algebraMap R[X] L f / p ∈ Algebra.adjoin R[X] s → ∀ k, (p : R) ∣ f.coeff k := by
  obtain ⟨d, hd, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples R[X] hs.toFinset
  have key {a} (ha : a ∈ Algebra.adjoin R[X] s) : ∃ k : ℕ, IsIntegral R[X] (d ^ k • a) := by
    obtain ⟨k, hk⟩ := Algebra.pow_smul_mem_of_smul_subset_of_mem_adjoin d s (integralClosure R[X] L)
      (by rintro _ ⟨a, ha, rfl⟩; exact h a (by simpa)) ha (algebraMap_mem _ _)
    exact ⟨k, hk k le_rfl⟩
  obtain ⟨n, hn, hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) d.leadingCoeff).exists_nonzero_dvd (by simpa)
  refine ⟨n.natAbs + 1, fun p hn' hp f hf => ?_⟩
  obtain ⟨k, hk⟩ := key hf
  let F := FractionRing R[X]
  let φ : F →ₐ[R[X]] L := IsFractionRing.liftAlgHom (g := Algebra.ofId R[X] L) hi
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.1 <| (isIntegral_algHom_iff φ φ.injective
    (x := algebraMap R[X] F (d ^ k * f) / algebraMap R[X] F p)).1 (by simpa [Algebra.smul_def, mul_div_assoc] using hk)
  rw [eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ F)).2 (by simpa using hp.ne_zero)), ← map_mul] at hg
  let π := Ideal.Quotient.mk (Ideal.span {(p : R)})
  have hπ (a) : π a = 0 ↔ (p : R) ∣ a := Ideal.Quotient.eq_zero_iff_dvd _ _
  have hu : IsUnit (π d.leadingCoeff) := by
    have : IsCoprime (p : ℤ) n := Int.isCoprime_iff_nat_coprime.2 (Nat.coprime_of_lt_prime (by simpa) hn' hp)
    have := ((this.map (algebraMap ℤ R)).of_isCoprime_of_dvd_right hc).map π
    rwa [(hπ _).2 (by simp), isCoprime_zero_left] at this
  have hr : d.map π ∈ nonZeroDivisors _ := mem_nonzeroDivisors_of_coeff_mem d.natDegree (by simpa using hu.mem_nonZeroDivisors)
  have : f.map π = 0 := (pow_mem hr k).1 _ <| by
    rw [← Polynomial.map_pow, ← Polynomial.map_mul, ← IsFractionRing.injective _ F hg, Polynomial.map_mul, ← C_eq_natCast, map_C, (hπ _).2 dvd_rfl, C_0, mul_zero]
  exact fun k => (hπ _).1 (by simpa using congr(coeff $this k))

include hD hf in
theorem zeroCurvature {ι : Type*} [Fintype ι] [DecidableEq ι] {q : R[X]} {A : Matrix ι ι R[X]} {Y : Matrix ι ι L} (hY : IsUnit Y)
    (h : algebraMap R[X] L q • Y.map D = A.map (algebraMap R[X] L) * Y) : ∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p := by
  choose v hv using exists_iterate_mem D hD hi hf
  obtain ⟨Z, hZ⟩ := hY.exists_right_inv
  let s := ⋃ (i) (j), ({Z i j, Y i j, v (Y i j)} : Set L)
  have hs (i j) : {Z i j, Y i j, v (Y i j)} ⊆ s := Set.subset_iUnion₂_of_subset i j le_rfl
  obtain ⟨p₀, H⟩ := exists_dvd hi (s := s) (Set.finite_iUnion fun i => Set.finite_iUnion fun j => by simp)
  refine ⟨p₀, fun p h0 hp i j => H p h0 hp _ ?_⟩
  have := congr(($(higher_solves _ D hD hf h p) * Z) i j)
  rw [mul_assoc, hZ, mul_one, Matrix.map_apply, smul_mul_assoc, Matrix.smul_apply] at this
  rw [← this, smul_div_assoc, Matrix.mul_apply, sum_div]
  refine mul_mem (pow_mem (algebraMap_mem _ q) p) (sum_mem fun k _ => ?_)
  rw [mul_div_right_comm]
  exact mul_mem (Algebra.adjoin_mono ((Set.subset_insert _ _).trans (hs i k)) (hv _ p hp)) (Algebra.subset_adjoin (hs k j (.inl rfl)))

end PCurvatureTheory.Converse
