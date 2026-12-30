import PCurvature.Basic.FundamentalMatrix
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace PCurvatureTheory.Reduce
open Polynomial Matrix NumberField Filter

variable {R k ι : Type*} [CommRing R] [CommRing k] [IsDomain k] [Fintype ι] [DecidableEq ι] {p : ℕ} [CharP k p]

theorem higher_eq_zero (hp : 0 < p) (f : R →+* k) {q : R[X]} {A : Matrix ι ι R[X]} {Y : Matrix ι ι k[X]} (hd : Y.det ≠ 0)
    (hY : q.map f • Y.map derivative = A.map (Polynomial.map f) * Y) (i j : ι) (n : ℕ) : f ((higher q A p i j).coeff n) = 0 := by
  have h : q.map f ^ p • Y.map derivative^[p] = higher (q.map f) (A.map (Polynomial.map f)) p * Y :=
    higher_solves (.id k[X]) derivative.toAddMonoidHom (derivative' (R := k)).leibniz (fun _ => rfl) hY p
  have h0 : Y.map derivative^[p] = 0 := Matrix.ext fun i j => by
    rw [map_apply, iterate_derivative_eq_factorial_smul_sum, nsmul_eq_mul, (CharP.cast_eq_zero_iff k[X] p _).2 (Nat.dvd_factorial hp le_rfl), zero_mul, Matrix.zero_apply]
  replace h := congrArg (· * Y.adjugate) h
  simp only [h0, smul_zero, zero_mul, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, higher_map] at h
  rw [← coeff_map, show (higher q A p i j).map f = 0 by simpa [hd] using congrFun₂ h i j, coeff_zero]

theorem wronskian_ne_zero (hp : 0 < p) {r : ℕ} {y : Fin r → k[X]} (hy : LinearIndependent (Algebra.adjoin k {(X : k[X]) ^ p}) y) :
    (Matrix.of fun i j : Fin r => derivative^[i] (y j)).det ≠ 0 := by
  have (s : Finset (Fin r)) : ∀ c : Fin r → k[X], (∀ j ∉ s, c j = 0) → (∀ i < s.card, ∑ j, derivative^[i] (y j) * c j = 0) → ∀ j, c j = 0 := by
    induction s using Finset.strongInduction with | _ s ih
    refine fun c hs hc a => by_contra fun ha => ?_
    have has : a ∈ s := by_contra fun h => ha (hs a h)
    obtain ⟨d, hd⟩ : ∃ d : Fin r → k[X], ∀ j, d j = c j * c a ^ (p - 1) := ⟨_, fun _ => rfl⟩
    have hda : d a = c a ^ p := by rw [hd, mul_pow_sub_one hp.ne']
    have rel (i) (hi : i < s.card) : ∑ j, derivative^[i] (y j) * d j = 0 := by simp only [hd, ← mul_assoc, ← Finset.sum_mul, hc i hi, zero_mul]
    have const := ih (s.erase a) (Finset.erase_ssubset has) (fun j => derivative (d j)) (fun j hj => by
      by_cases h : j = a
      · simp [h, hda, derivative_pow]
      · rw [hd, hs j (by simpa [h] using hj), zero_mul, map_zero]) fun i hi => by
      rw [Finset.card_erase_of_mem has] at hi
      simpa only [map_sum, Polynomial.derivative_mul, Finset.sum_add_distrib, ← Function.iterate_succ_apply', rel (i + 1) (by omega), zero_add, map_zero]
        using congrArg derivative (rel i (by omega))
    have mem (j) : d j ∈ Algebra.adjoin k {(X : k[X]) ^ p} := by
      rw [← expand_contract p (const j) hp.ne']
      exact aeval_mem_adjoin_singleton k _
    have := Fintype.linearIndependent_iff.1 hy (fun j => ⟨d j, mem j⟩)
      ((Finset.sum_congr rfl fun j _ => mul_comm (d j) (y j)).trans (rel 0 (Finset.card_pos.2 ⟨a, has⟩))) a
    exact pow_ne_zero p ha (hda ▸ congrArg Subtype.val this)
  intro h
  obtain ⟨c, h0, hc⟩ := exists_mulVec_eq_zero_iff.2 h
  exact h0 (funext (this .univ c (by simp) fun i hi => congrFun hc ⟨i, by simpa using hi⟩))

variable {K : Type*} [Field K] [NumberField K]

theorem eventually_notMem {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ P, I ≤ P → (p : 𝓞 K) ∈ P → P = ⊤ := by
  filter_upwards [eventually_gt_atTop I.absNorm] with p h hp P hP hm
  obtain ⟨u, v, e⟩ := (Nat.coprime_of_lt_prime (Ideal.absNorm_eq_zero_iff.not.2 hI) h hp).cast (R := 𝓞 K)
  exact P.eq_top_iff_one.2 (e ▸ add_mem (P.mul_mem_left u hm) (P.mul_mem_left v (hP I.absNorm_mem)))

attribute [local instance] FractionRing.liftAlgebra in
theorem eventually_dvd : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : 𝓞 K, (∀ P : Ideal (𝓞 K), P.IsMaximal → (p : 𝓞 K) ∈ P → x ∈ P) → (p : 𝓞 K) ∣ x := by
  filter_upwards [eventually_notMem (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))] with p h hp x hx
  have := Fact.mk hp
  have sq : Squarefree (Ideal.span {(p : 𝓞 K)}) := fun P hP => Ideal.isUnit_iff.2 <| h hp P
    (Ideal.le_of_dvd (by
      simpa using pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(p : ℤ)}) P 2 (by simpa using hp.ne_zero) (by simpa [Ideal.map_span, sq] using hP)))
    (Ideal.dvd_span_singleton.1 (dvd_of_mul_left_dvd hP))
  obtain ⟨n, hn⟩ : x ∈ (Ideal.span {(p : 𝓞 K)}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    exact fun P hP => hx P (hP.2.isMaximal (ne_bot_of_le_ne_bot (by simpa using hp.ne_zero) hP.1)) (hP.1 (Ideal.mem_span_singleton_self _))
  exact Ideal.mem_span_singleton.1 (Ideal.dvd_span_singleton.1 (sq.isRadical n _ (by rwa [Ideal.span_singleton_pow, Ideal.dvd_span_singleton])))

theorem zeroCurvature_of_solutions {q : (𝓞 K)[X]} {A : Matrix ι ι (𝓞 K)[X]}
    (h : ∀ᶠ P : Ideal (𝓞 K) in cofinite, P.IsMaximal → ∃ Y : Matrix ι ι (𝓞 K ⧸ P)[X], Y.det ≠ 0 ∧
      q.map (Ideal.Quotient.mk P) • Y.map derivative = A.map (Polynomial.map (Ideal.Quotient.mk P)) * Y) :
    ∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p := by
  have := (eventually_cofinite.1 h).eventually_all.2 fun P hP =>
    eventually_notMem (Ring.ne_bot_of_isMaximal_of_not_isField (of_not_imp hP) (RingOfIntegers.not_isField K))
  refine eventually_atTop.1 ?_
  filter_upwards [this, eventually_dvd (K := K)] with p bad hd hp i j n
  refine hd hp _ fun P hP hm => ?_
  obtain ⟨Y, h0, hY⟩ := of_not_not (fun h => hP.ne_top (bad P h hp P le_rfl hm)) hP
  have : CharP (𝓞 K ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).2 (Ideal.Quotient.eq_zero_iff_mem.2 hm)
  exact Ideal.Quotient.eq_zero_iff_mem.1 (higher_eq_zero hp.pos _ h0 hY i j n)

noncomputable def companion (r : ℕ) (a : ℕ → ℤ[X]) : Matrix (Fin r) (Fin r) ℤ[X] :=
  .of fun i j => if h : i + 1 < r then if j = ⟨i + 1, h⟩ then a r else 0 else -a j

theorem companion_solves {r : ℕ} {a : ℕ → ℤ[X]} (f : ℤ[X] →+* R) (D : R → R) {y : R} (h : ∑ i ∈ .range (r + 1), f (a i) * D^[i] y = 0) (i : Fin r) :
    f (a r) * D (D^[i] y) = ∑ j, f (companion r a i j) * D^[j] y := by
  rw [← Function.iterate_succ_apply' D]
  by_cases hi : i + 1 < r
  · simp [companion, hi, apply_ite f]
  · rw [Finset.sum_range_succ, Finset.sum_range] at h
    rw [show i.1.succ = r by omega]
    simpa [companion, hi] using eq_neg_of_add_eq_zero_right h

end PCurvatureTheory.Reduce
