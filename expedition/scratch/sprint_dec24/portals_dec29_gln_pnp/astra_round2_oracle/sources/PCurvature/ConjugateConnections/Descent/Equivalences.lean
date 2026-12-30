import PCurvature.ConjugateConnections.Basic
import PCurvature.Basic.GaugeTransformation
import PCurvature.Basic.GalochkinCondition
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.AlgebraicClosure

namespace PCurvatureTheory.Conjugate.Descent

open Polynomial Matrix

variable {ι R R' : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing R']

section
variable (q q' q'' Δ Δ' : R[X]) (A A' A'' P P' : Matrix ι ι R[X])

theorem defect_map (f : R[X] →+* R'[X]) (hf : ∀ p, derivative (f p) = f (derivative p)) :
    defect (f q) (A.map f) (f q') (A'.map f) (f Δ) (P.map f) = (defect q A q' A' Δ P).map f :=
  Matrix.ext fun i j => by simp [defect, mul_apply, hf]

theorem defect_smul : defect q A q' A' (Δ' * Δ) (Δ' • P) = Δ' ^ 2 • defect q A q' A' Δ P := by
  refine Matrix.ext fun i j => ?_
  simp only [defect, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, map_apply, smul_eq_mul,
    derivative_mul]
  ring

theorem defect_mul : q' • defect q A q'' A'' (Δ' * Δ) (P' * P) =
    (q * Δ) • (defect q' A' q'' A'' Δ' P' * P) + (q'' * Δ') • (P' * defect q A q' A' Δ P) := by
  have h : (P' * P).map derivative = P'.map derivative * P + P' * P.map derivative :=
    Matrix.ext fun i j => by simp [mul_apply, Finset.sum_add_distrib]
  simp only [defect, h, derivative_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
  module

end

variable {S T : Sys ℂ ι} {q d : ℂ[X]} {A G : Matrix ι ι ℂ[X]}

theorem gauge_iff : Sys.Gauge S T G d ↔ G.det ≠ 0 ∧ d ≠ 0 ∧ defect S.q S.A T.q T.A d G = 0 := by
  refine and_congr_right' (and_congr_right' (sub_eq_zero.symm.trans (Eq.congr_left ?_)))
  rw [defect]
  module

theorem exists_gauge (hq : q ≠ 0) (hS : Equivalent S.q S.A q A) (hT : Equivalent T.q T.A q A) : ∃ G d, Sys.Gauge S T G d := by
  obtain ⟨Δ, P, hΔ, hP, h⟩ := hS
  obtain ⟨Δ', P', hΔ', hP', h'⟩ := hT
  refine ⟨Δ' • (P'.adjugate * P), P'.det * Δ, gauge_iff.2 ⟨by simp [det_adjugate, *], mul_ne_zero hP' hΔ, ?_⟩⟩
  have e := defect_mul S.q T.q q (P'.det * Δ) Δ' S.A T.A A (Δ' • (P'.adjugate * P)) P'
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate, smul_one_mul, smul_smul, ← mul_assoc, defect_smul, h, h'] at e
  simpa [← Matrix.mul_assoc, adjugate_mul, hq, hΔ', hP'] using congrArg (P'.adjugate * ·) e.symm

theorem isG_of_equivalent (h : Equivalent T.q T.A q A) (hT : T.Arithmetic) (hG : Galochkin q A) : T.IsG := by
  obtain ⟨Δ, P, hΔ, hP, h⟩ := h
  obtain ⟨hq, ha, C, hC⟩ := hG
  obtain ⟨_, ⟨a, rfl⟩, h0⟩ := (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).exists_notMem_finite
    (finite_setOfPred_isRoot (mul_ne_zero hq T.q_ne_zero))
  obtain ⟨h1, h2⟩ : q.eval (a : ℂ) ≠ 0 ∧ T.q.eval (a : ℂ) ≠ 0 := by simpa using h0
  have key (B : Subalgebra ℤ ℂ) (c : ℂ) {p : ℂ[X]} (hp : ∀ k, c * p.coeff k ∈ B) (k) : c * (taylor (a : ℂ) p).coeff k ∈ B := by
    rw [taylor_coeff, eval_eq_sum_range, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [hasseDeriv_coeff, ← mul_assoc, mul_left_comm]
    exact mul_mem (mul_mem (natCast_mem _ _) (hp _)) (pow_mem (natCast_mem _ _) _)
  have alg {p : ℂ[X]} (hp : ∀ k, IsAlgebraic ℤ (p.coeff k)) (k) : IsAlgebraic ℤ ((taylor (a : ℂ) p).coeff k) := by
    have := @key (Subalgebra.algebraicClosure ℤ ℂ) 1 p
    simp only [one_mul] at this
    exact this hp k
  let U : Sys ℂ ι := ⟨taylor (a : ℂ) q, A.map (taylor (a : ℂ)), by simpa using h1⟩
  have hU : U.IsG := by
    refine Sys.isG_iff.2 ⟨fun k => ⟨alg (fun k => (ha k).1) k, fun i j => alg (fun k => (ha k).2 i j) k⟩, C, fun n => ?_⟩
    obtain ⟨D, h3, h4, h5⟩ := hC n
    refine ⟨D, h3, h4, fun m hm i j k => ?_⟩
    simp only [U, higher_taylor, mul_div_right_comm] at h5 ⊢
    exact key (integralClosure ℤ ℂ) _ (h5 m hm i j) k
  let f : ℂ[X] →+* ℂ[X] := (taylorAlgHom (a : ℂ)).toRingHom
  have hf {p} (hp : p ≠ 0) : f p ≠ 0 := (map_ne_zero_iff f (taylor_injective _)).2 hp
  have g : Sys.Gauge (T.shift a h2.isUnit) U (P.map f) (f Δ) :=
    gauge_iff.2 ⟨(f.map_det P).symm.trans_ne (hf hP), hf hΔ,
      (defect_map _ _ _ _ _ _ f fun p => by simp [f, taylor_apply, derivative_comp]).trans (by simp [h])⟩
  have h3 := (hU.within (fun k => ⟨alg (fun k => (hT k).1) k, fun i j => alg (fun k => (hT k).2 i j) k⟩) g.within.2).shift
    (isAlgebraic_natCast (R := ℤ) a).neg (by simpa [Sys.shift, taylor_eval, coeff_zero_eq_eval_zero] using T.unit)
  simpa [Sys.shift, taylor_taylor, Function.comp_def] using h3

theorem exists_specialisation (t : Finset ℂ) : ∃ (R : Subring ℂ) (f : R →+* ℂ), (∀ x ∈ t, x ∈ R) ∧ (∀ x, IsAlgebraic ℤ (f x)) ∧
    (∀ x : R, IsAlgebraic ℤ x.1 → f x = x) ∧ ∀ x : R, x.1 ∈ t → f x = 0 → x.1 = 0 := by
  classical
  let K := algebraicClosure ℚ ℂ
  have : IsAlgClosed K := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hK {x} : x ∈ K ↔ IsAlgebraic ℤ x := mem_algebraicClosure_iff.trans (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).symm
  have null (K B : Type) [Field K] [IsAlgClosed K] [CommRing B] [Nontrivial B] [Algebra K B] [Algebra.FiniteType K B] : Nonempty (B →ₐ[K] K) := by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal B
    let := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
    exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ K m)⟩
  let B := Algebra.adjoin K ((t ∪ t.image (·⁻¹) : Finset ℂ) : Set ℂ)
  have : Algebra.FiniteType K B := B.fg_iff_finiteType.1 (Subalgebra.fg_adjoin_finset _)
  obtain ⟨φ⟩ := null K B
  let f : B →+* ℂ := (algebraMap K ℂ).comp φ.toRingHom
  refine ⟨B.toSubring, f, fun x hx => Algebra.subset_adjoin (by simp [hx]), fun x => hK.1 (φ x).2,
    fun x hx => congrArg Subtype.val (φ.commutes ⟨x, hK.2 hx⟩), fun (x : B) hx (h : f x = 0) => by_contra fun h0 => ?_⟩
  have e : x * ⟨x.1⁻¹, Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  simpa [h] using congrArg f e

open scoped Kronecker in
theorem exists_arithmetic {A} (h : Equivalent S.q (S.A ⊗ₖ (1 : Matrix ι ι ℂ[X])) q A)
    (ha : ∀ k, IsAlgebraic ℤ (q.coeff k) ∧ ∀ i j, IsAlgebraic ℤ ((A i j).coeff k)) :
    ∃ T : Sys ℂ ι, T.Arithmetic ∧ Equivalent T.q (T.A ⊗ₖ (1 : Matrix ι ι ℂ[X])) q A := by
  classical
  obtain ⟨Δ, P, hΔ, hP, h⟩ := h
  let E {μ : Type} [Fintype μ] (M : Matrix μ μ ℂ[X]) : Finset ℂ[X] := Finset.univ.image fun i : μ × μ => M i.1 i.2
  obtain ⟨t, ht, tS, tA, tP⟩ : ∃ t : Finset ℂ[X], (S.q ∈ t ∧ q ∈ t ∧ Δ ∈ t ∧ P.det ∈ t) ∧ E S.A ⊆ t ∧ E A ⊆ t ∧ E P ⊆ t :=
    ⟨{S.q, q, Δ, P.det} ∪ E S.A ∪ E A ∪ E P, by simp +contextual [Finset.subset_iff]⟩
  obtain ⟨R, f, hR, alg, hf, h0⟩ := exists_specialisation (t.biUnion coeffs)
  have lift {p} (hp : p ∈ t) : ∃ r : R[X], r.map R.subtype = p :=
    ⟨_, map_toSubring p R fun x hx => hR x (Finset.mem_biUnion.2 ⟨p, hp, hx⟩)⟩
  have lifts {μ : Type} [Fintype μ] {M : Matrix μ μ ℂ[X]} (hM : E M ⊆ t) : ∃ N : Matrix μ μ R[X], N.map (Polynomial.map R.subtype) = M := by
    choose N hN using fun i j => lift (hM (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))
    exact ⟨N, Matrix.ext hN⟩
  have ne {p : R[X]} (hp : p.map R.subtype ∈ t) {k} (hk : (p.map R.subtype).coeff k ≠ 0) : (p.map f).coeff k ≠ 0 := by
    have := Finset.mem_biUnion.2 ⟨_, hp, coeff_mem_coeffs hk⟩
    rw [coeff_map] at *
    exact mt (h0 _ this) hk
  have ne' {p : R[X]} (hp : p.map R.subtype ∈ t) (h : p.map R.subtype ≠ 0) : p.map f ≠ 0 :=
    fun e => ne hp (leadingCoeff_ne_zero.2 h) (by rw [e, coeff_zero])
  have fixed {p : R[X]} (hp : ∀ k, IsAlgebraic ℤ ((p.map R.subtype).coeff k)) : p.map f = p.map R.subtype :=
    Polynomial.ext fun k => by simpa using hf _ (by simpa using hp k)
  obtain ⟨s, hs⟩ := lift ht.1
  obtain ⟨q, rfl⟩ := lift ht.2.1
  obtain ⟨Δ, rfl⟩ := lift ht.2.2.1
  obtain ⟨B, hB⟩ := lifts tS
  obtain ⟨A, rfl⟩ := lifts tA
  obtain ⟨P, rfl⟩ := lifts tP
  have hd (g : R →+* ℂ) : (P.map (Polynomial.map g)).det = P.det.map g := ((mapRingHom g).map_det P).symm
  have key (g : R →+* ℂ) := defect_map s q Δ (B ⊗ₖ 1) A P (mapRingHom g) fun p => derivative_map p g
  have hk (g : R →+* ℂ) : (B ⊗ₖ (1 : Matrix ι ι R[X])).map (Polynomial.map g) = B.map (Polynomial.map g) ⊗ₖ 1 :=
    Matrix.ext fun i j => by by_cases e : i.2 = j.2 <;> simp [one_apply, e]
  simp only [coe_mapRingHom, hk] at key
  rw [← hs, ← hB, key] at h
  rw [hd, ← hs] at ht
  refine ⟨⟨s.map f, B.map (Polynomial.map f), (ne ht.1 (hs ▸ S.unit.ne_zero)).isUnit⟩, fun k => by simp [alg], Δ.map f, P.map (Polynomial.map f),
    ne' ht.2.2.1 hΔ, hd f ▸ ne' ht.2.2.2 (hd _ ▸ hP), ?_⟩
  have hA : A.map (Polynomial.map f) = A.map (Polynomial.map R.subtype) := Matrix.ext fun i j => fixed fun k => (ha k).2 i j
  dsimp only
  rw [← fixed fun k => (ha k).1, ← hA, key, Matrix.map_injective (map_injective _ R.subtype_injective) (a₂ := 0) (h.trans (by simp))]
  simp

end PCurvatureTheory.Conjugate.Descent
