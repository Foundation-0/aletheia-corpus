import PCurvature.Basic.FundamentalMatrix
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix
open scoped PowerSeries
variable {K L ι μ : Type*} [Field K] [Field L]

namespace Fund
section
variable [Algebra K L]

def down (φ : L →ₗ[K] K) : L⟦X⟧ →+ K⟦X⟧ := .mk' (fun y => .mk fun n => φ (PowerSeries.coeff n y)) fun y z => by ext; simp

variable (φ : L →ₗ[K] K)

@[simp] theorem coeff_down (y : L⟦X⟧) (n : ℕ) : PowerSeries.coeff n (down φ y) = φ (PowerSeries.coeff n y) := by simp [down]

theorem down_mul (a : K⟦X⟧) (y : L⟦X⟧) : down φ (PowerSeries.map (algebraMap K L) a * y) = a * down φ y := by
  ext n
  simp [PowerSeries.coeff_mul, ← Algebra.smul_def]

theorem down_derivative (y : L⟦X⟧) : down φ (PowerSeries.derivative y) = PowerSeries.derivative (down φ y) := by
  ext n
  simpa [PowerSeries.coeff_derivative, mul_comm] using map_nsmul φ (n + 1) (PowerSeries.coeff (n + 1) y)

theorem exists_down_coe (p : L[X]) : ∃ g : K[X], down φ p = g := by
  refine ⟨PowerSeries.trunc (p.natDegree + 1) (down φ p), PowerSeries.ext fun n => ?_⟩
  rw [coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · simp [coeff_eq_zero_of_natDegree_lt (not_lt.1 h)]

theorem exists_forms [Fintype ι] (s : Finset μ) (c : μ → K) (v : μ → ι → L) (h : ∑ t ∈ s, c t • ∏ j, v t j ≠ 0) :
    ∃ φ : ι → L →ₗ[K] K, ∑ t ∈ s, c t * ∏ j, φ j (v t j) ≠ 0 := by
  classical
  contrapose! h
  let b := Module.Basis.ofVectorSpace K L
  let B := (s ×ˢ Finset.univ).biUnion fun t => (b.repr (v t.1 t.2)).support
  have hv (t) (ht : t ∈ s) (j) : v t j = ∑ β ∈ B, b.coord β (v t j) • b β :=
    (b.linearCombination_repr _).symm.trans <| Finsupp.linearCombination_apply_of_mem_supported K fun β hβ =>
      Finset.mem_biUnion.2 ⟨(t, j), by simpa using ht, hβ⟩
  calc _ = ∑ t ∈ s, ∑ p ∈ Fintype.piFinset fun _ => B, (c t * ∏ j, b.coord (p j) (v t j)) • ∏ j, b (p j) :=
        Finset.sum_congr rfl fun t ht => by
          rw [Finset.prod_congr rfl fun j _ => hv t ht j, Finset.prod_univ_sum]
          simp only [Finset.smul_sum, Finset.prod_smul, smul_smul]
    _ = 0 := Finset.sum_comm.trans <| Finset.sum_eq_zero fun p _ => by rw [← Finset.sum_smul, h fun j => b.coord (p j), zero_smul]

theorem exists_down_det [Fintype ι] [DecidableEq ι] {H : Matrix ι ι L⟦X⟧} (h : H.det ≠ 0) :
    ∃ φ : ι → L →ₗ[K] K, (Matrix.of fun i j => down (φ j) (H i j)).det ≠ 0 := by
  obtain ⟨n, hn⟩ := not_forall.1 (mt (PowerSeries.forall_coeff_eq_zero _).1 h)
  simp only [det_apply, Units.smul_def, map_sum, map_zsmul, PowerSeries.coeff_prod, Finset.smul_sum] at hn
  obtain ⟨φ, hφ⟩ := exists_forms (Finset.univ ×ˢ Finset.univ.finsuppAntidiag n) (fun t : Equiv.Perm ι × _ => ((t.1.sign : ℤ) : K))
    (fun t j => PowerSeries.coeff (t.2 j) (H (t.1 j) j)) (by simpa only [Finset.sum_product, Int.cast_smul_eq_zsmul] using hn)
  refine ⟨φ, fun h => hφ ?_⟩
  have := congrArg (PowerSeries.coeff n) h
  simp only [det_apply, Units.smul_def, map_sum, map_zsmul, PowerSeries.coeff_prod, Finset.smul_sum] at this
  simpa [Finset.sum_product] using this

end

theorem transcendental_iff_powers {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {x : A} :
    Transcendental R x ↔ LinearIndependent R fun n : ℕ => x ^ n := by
  have : (fun n : ℕ => x ^ n) = (aeval (R := R) x).toLinearMap ∘ basisMonomials R := by ext; simp
  rw [transcendental_iff_injective, this]
  exact ⟨fun h => (basisMonomials R).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 h),
    LinearMap.injective_of_linearIndependent (basisMonomials R).span_eq⟩

end Fund
open Fund

theorem linearIndependent_series_map (f : K →+* L) {y : μ → K⟦X⟧} :
    LinearIndependent L[X] (fun i => PowerSeries.map f (y i)) ↔ LinearIndependent K[X] y := by
  simp only [linearIndependent_iff', poly_smul]
  refine ⟨fun h s g hg i hi => (Polynomial.map_eq_zero f).1 (h s (fun i => (g i).map f) ?_ i hi), fun h s g hg i hi => ?_⟩
  · simpa [polynomial_map_coe] using congrArg (PowerSeries.map f) hg
  let := f.toAlgebra
  refine Polynomial.ext fun n => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  choose p hp using fun i => exists_down_coe φ (g i)
  have : p i = 0 := h s p (by
    rw [← map_zero (down φ), ← hg, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, ← hp, ← down_mul, mul_comm]; rfl) i hi
  simpa [this] using congrArg (PowerSeries.coeff n) (hp i)

theorem isAlgebraic_series_map (f : K →+* L) {y : K⟦X⟧} : IsAlgebraic L[X] (PowerSeries.map f y) ↔ IsAlgebraic K[X] y := by
  rw [← not_iff_not, ← Transcendental, ← Transcendental, transcendental_iff_powers, transcendental_iff_powers]
  simpa using linearIndependent_series_map f (y := fun n : ℕ => y ^ n)

variable [CharZero K] [CharZero L] [Fintype ι] [DecidableEq ι]

theorem puiseux_iff {u : K[X]} {B : Matrix ι ι K[X]} : Puiseux u B ↔ ∃ (H : Matrix ι ι K⟦X⟧) (e : ι → ℚ), H.det ≠ 0 ∧ ∀ i j,
    (u : K⟦X⟧) * (PowerSeries.X * PowerSeries.derivative (H i j) + PowerSeries.C (e j : K) * H i j) = ∑ k, (B i k : K⟦X⟧) * H k j := by
  refine exists₂_congr fun H e => and_congr_right fun _ => Matrix.ext_iff.symm.trans (forall₂_congr fun i j => ?_)
  rw [Matrix.smul_apply, Matrix.add_apply, mul_diagonal, mul_comm (H i j), PowerSeries.algebraMap_apply, eq_ratCast]
  rfl

theorem puiseux_ordinary {u : K[X]} (hu : u.coeff 0 ≠ 0) (B : Matrix ι ι K[X]) : Puiseux u (B.map (X * ·)) := by
  let S : Sys K ι := ⟨u, B, hu.isUnit⟩
  refine puiseux_iff.2 ⟨S.fund, 0, ((isUnit_iff_isUnit_det _).1 S.isUnit_fund).ne_zero, fun i j => ?_⟩
  have : (u : K⟦X⟧) * _ = ∑ k, (B i k : K⟦X⟧) * S.fund k j := Sys.solves_iff.1 S.solves_fund i j
  simp [mul_left_comm (u : K⟦X⟧), this, Finset.mul_sum, mul_assoc]

theorem Sys.puiseux_of_ordinary (S : Sys K ι) {s : K} (h : S.q.eval s ≠ 0) : Puiseux (taylor s S.q) (S.A.map fun a => X * taylor s a) :=
  puiseux_ordinary (by simpa using h) (S.A.map (taylor s))

theorem puiseux_map (f : K →+* L) {u : K[X]} {B : Matrix ι ι K[X]} : Puiseux (u.map f) (B.map (Polynomial.map f)) ↔ Puiseux u B := by
  simp only [puiseux_iff]
  refine ⟨fun ⟨H, e, h0, h⟩ => ?_, fun ⟨H, e, h0, h⟩ => ⟨(PowerSeries.map f).mapMatrix H, e, ?_, fun i j => ?_⟩⟩
  · let := f.toAlgebra
    obtain ⟨φ, hφ⟩ := exists_down_det (K := K) h0
    refine ⟨_, e, hφ, fun i j => ?_⟩
    have h := congrArg (down (φ j)) (h i j)
    have hm (a y) : down (φ j) (PowerSeries.map f a * y) = a * down (φ j) y := down_mul _ a y
    rw [← PowerSeries.map_X f, ← map_ratCast f, ← PowerSeries.map_C] at h
    simpa only [map_apply, of_apply, polynomial_map_coe, hm, map_add, map_sum, down_derivative] using h
  · rwa [← RingHom.map_det, map_ne_zero_iff _ (PowerSeries.map_injective f f.injective)]
  · simpa [polynomial_map_coe, Fund.derivative_map] using congrArg (PowerSeries.map f) (h i j)

end PCurvatureTheory
