/- Reading edition
Introduces pairs of lattice maps that are adjoint for the symplectic form and satisfy a
square relation. Derives a quadratic form identity, parity facts and integrality of scaled
theta values over valuation rings.
-/

import P.Periods.S.SymplecticAdjointsOfPeriodEndomorphisms
import P.Periods.S.SmallRelationIntegrality
import P.Periods.G.GaloisTransportOfLatticeThetaValues

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix

variable {h j m n r t : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν : ℂ} {R : Subring ℂ} {z : V (Fin h)}
  {v w : V (Fin h) →ₗ[ℝ] V (Fin h)} {A : ValuationSubring ℂ}

theorem IsContentGenerator.div_mem_regularSubalgebra {ι : Type} {x : ι → ℂ} {ν' : ℂ} (p : IsContentGenerator R x ν) (q : ∀ i, x i / ν' ∈ R) :
    ν / ν' ∈ R :=
  have ⟨_, _, i, i₀, k⟩ := p
  div_mul_div_cancel₀ i₀ ▸ R.mul_mem k (q i)

variable (W v w n) in
structure AdjointLatticePair : Prop where
  left : IsIntegralPeriodEndomorphism W v
  right : IsIntegralPeriodEndomorphism W w
  adjoint : ∀ a c, sym (w a) c = sym a (v c)
  square : ∀ a, v (w (v a)) = n • v a

namespace AdjointLatticePair

theorem symm (p : AdjointLatticePair n W v w) : AdjointLatticePair n W w v := by
  have adj (a c) : sym (v a) c = sym a (w c) := by rw [sym_antisymm, ← p.adjoint, ← sym_antisymm]
  refine ⟨p.right, p.left, adj, fun a => eq_of_sym_pairings_eq fun c => ?_⟩
  rw [p.adjoint, adj, p.adjoint, p.square, sym_nsmul_left, sym_nsmul_right, p.adjoint]

theorem sym_combination_sq_identity (p : AdjointLatticePair n W v w) (m : ℕ) (a c) :
    sym ((n + m) • a - 2 • w (v a)) ((n + m) • c - 2 • w (v c)) + 4 * m * sym (v a) (v c) = (n + m) ^ 2 * sym a c := by
  have sub (a b c : V (Fin h)) : sym (a - b) c = sym a c - sym b c ∧ sym c (a - b) = sym c a - sym c b := by
    constructor <;> simp [sym] <;> ring
  simp only [sub, sym_nsmul_left, sym_nsmul_right, p.adjoint, p.square, ← p.symm.adjoint a]
  push_cast
  ring

theorem div_mem_regularSubalgebra [IsLocalRing R] (p : AdjointLatticePair n W v w) (hW : CellAssignment W) (b : HasIntegralThetaValues r W κ R) (hr : 2 ≤ r) {B G}
    (hG : IsArithmeticThetaFunction W R r t B G) {c : ℕ} (ht : Even (r * (n + m) + t + r)) (hc : (n + m) ^ 2 + c = (r ^ j) ^ 2)
    (hB : ∀ a a', B a a' = 4 * m * sym (v a) (v a') + c * sym a a')
    (hz : IsContentGenerator R (scaledThetaTranslate W κ (r ^ 2) z) ν) (l) :
    scaledThetaTranslate W κ (r ^ 2) ((n + m) • z - 2 • w (v z)) l * G z / ν ^ (r ^ j) ^ 2 ∈ R :=
  (((p.right.comp p.left).smallRelation_adjoint_scaledTheta hW b (by omega) (n + m) l).mul hG).div_mem_regularSubalgebra hW b hr ht (fun a a' => by
    rw [Pi.add_apply, Pi.add_apply, hB, ← add_assoc, ← hc]
    exact (congrArg (· + _) (p.sym_combination_sq_identity m a a')).trans (by push_cast; ring)) hz

end AdjointLatticePair

theorem even_of_sq_add_eq_prime_pow_sq {c : ℕ} (e : n ^ 2 + c = (r ^ j) ^ 2) : Even (r * n + c * (r * 1) + r) := by
  rw [show r * n + c * (r * 1) + r = r * (n + c + 1) by ring, Nat.even_mul, or_iff_not_imp_left,
    Nat.not_even_iff_odd, Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_add, ← Nat.odd_pow_iff two_ne_zero (n := n),
    ← Nat.odd_add, e]
  exact fun o => o.pow.pow

theorem exists_valuation_hom (A : ValuationSubring ℂ) : ∃ f : ℂ → Additive A.ValueGroupˣ,
    (∀ x ≠ 0, ∀ y ≠ 0, f (x * y) = f x + f y ∧ (f x ≤ f y ↔ x / y ∈ A)) ∧ ∀ x ≠ 0, ∀ k : ℕ, f (x ^ k) = k • f x := by
  classical
  refine ⟨fun x => if o : x = 0 then 0 else .ofMul (.mk0 (A.valuation x) (A.valuation.ne_zero_iff.2 o)),
    fun x x₀ y y₀ => ⟨?_, ?_⟩, fun x x₀ k => ?_⟩
  · simp only [x₀, y₀, mul_ne_zero x₀ y₀, dite_false]
    exact Units.ext (map_mul _ _ _)
  · simp only [x₀, y₀, dite_false]
    rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (A.valuation.ne_zero_iff.2 y₀))]
    rfl
  · simp only [x₀, pow_ne_zero k x₀, dite_false]
    exact Units.ext (map_pow _ _ _)

variable (b : HasIntegralThetaValues r W κ A.toSubring) (hW : CellAssignment W) (hr : 2 ≤ r)
include b hW hr

theorem HasIntegralThetaValues.exists_normalizing_coordinate2 (z) :
    ∃ l, IsContentGenerator A.toSubring (scaledThetaTranslate W κ (r ^ 2) z) (scaledThetaTranslate W κ (r ^ 2) z l) := by
  have r₀ := NeZero.mk (show r ^ 2 ≠ 0 by positivity)
  obtain ⟨c, hc⟩ := Finite.exists_max fun c : LayeredIndex (Fin h) (r ^ 2) => A.valuation (scaledThetaTranslate W κ (r ^ 2) z (up c))
  choose u hu d hd using b.exists_unit_scaledTheta_reduce hW r₀.out
  have c₀ : scaledThetaTranslate W κ (r ^ 2) z (up c) ≠ 0 := fun o => (b.exists_ne_zero3 hW hr z).elim fun l ne =>
    right_ne_zero_of_mul ((hd l z).symm.trans_ne ne) (by simpa [o] using hc (d l))
  refine ⟨up c, c₀, fun l => ?_, up c, c₀, (div_self c₀).symm ▸ one_mem _⟩
  rw [hd, mul_div_assoc]
  refine mul_mem (hu l) ((A.valuation_le_one_iff _).1 ?_)
  rw [map_div₀]
  exact div_le_one_of_le₀ (hc _) zero_le

theorem AdjointLatticePair.exists_unit_of_isUnit_linear_sum (p : AdjointLatticePair n W v w) (n₀ : n ≠ 0) (m₀ : m ≠ 0) (hm : n + m = r ^ j)
    (fix : v z = z) (hz : IsContentGenerator A.toSubring (scaledThetaTranslate W κ (r ^ 2) z) ν) :
    ∃ l, scaledThetaTranslate W κ (r ^ 2) ((n + m) • z - 2 • w z) l ≠ 0 ∧
      ν ^ (r ^ j) ^ 2 / (scaledThetaTranslate W κ (r ^ 2) ((n + m) • z - 2 • w z) l * ν ^ (4 * m)) ∈ A := by
  have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
  have r₀ : r ≠ 0 := by omega
  choose l hl using b.exists_normalizing_coordinate2 hW hr
  obtain ⟨hOne, two, pow⟩ := exists_valuation_hom A
  obtain ⟨f, hf⟩ : ∃ f : V (Fin h) → _, ∀ {z ν}, IsContentGenerator A.toSubring (scaledThetaTranslate W κ (r ^ 2) z) ν →
      hOne ν = f z := ⟨_, fun {z ν} k => le_antisymm ((two _ k.1 _ (hl z).1).2.2 (k.div_mem_regularSubalgebra (hl z).2.1))
        ((two _ (hl z).1 _ k.1).2.2 (k.2.1 _))⟩
  have le {x y z ξ η ν} (a : IsContentGenerator A.toSubring (scaledThetaTranslate W κ (r ^ 2) x) ξ)
      (b : IsContentGenerator A.toSubring (scaledThetaTranslate W κ (r ^ 2) y) η)
      (c : IsContentGenerator A.toSubring (scaledThetaTranslate W κ (r ^ 2) z) ν) (i k : ℕ) :
      (ξ * η ^ i / ν ^ k ∈ A ↔ f x + i • f y ≤ k • f z) ∧ (ν ^ k / (ξ * η ^ i) ∈ A ↔ k • f z ≤ f x + i • f y) := by
    rw [← hf a, ← hf b, ← hf c, ← pow _ b.1, ← pow _ c.1, ← (two _ a.1 _ (pow_ne_zero i b.1)).1]
    exact ⟨(two _ (mul_ne_zero a.1 (pow_ne_zero i b.1)) _ (pow_ne_zero k c.1)).2.symm,
      (two _ (pow_ne_zero k c.1) _ (mul_ne_zero a.1 (pow_ne_zero i b.1))).2.symm⟩
  have law (x y) : f (x + y) + f (x - y) = 2 • f x + 2 • f y := by
    obtain ⟨ξ, η, p, q, e⟩ := b.exists_generators_sum_diff hW hr (hl x) (hl y)
    rw [← hf p, ← hf q, ← (two _ p.1 _ q.1).1, e, (two _ (pow_ne_zero 2 (hl x).1) _ (pow_ne_zero 2 (hl y).1)).1,
      pow _ (hl x).1, pow _ (hl y).1, hf (hl x), hf (hl y)]
  have key {v w} (p : AdjointLatticePair n W v w) (x) :
      n • f ((n + m) • x - 2 • w (v x)) + (4 * m) • f (w (v x)) = (n * (n + m) ^ 2) • f x := by
    refine quadratic_scaled_reflection_identity law (β := (w ∘ₗ v).toAddMonoidHom) n₀ (fun x => p.symm.square _) (fun x => ?_) rfl x
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (Nat.lt_pow_self hr (n := n)).le 2)
    have := p.div_mem_regularSubalgebra (m := 0) hW b hr ((isIntegralPeriodEndomorphism_zero.smallRelation_adjoint_scaledTheta hW b r₀ 1 (l x)).pow c)
      (even_of_sq_add_eq_prime_pow_sq hc.symm) hc.symm (by simp) (hl x) (l (n • x - 2 • w (v x)))
    simp only [Pi.pow_apply, LinearMap.zero_apply, smul_zero, sub_zero, one_smul] at this
    exact le_of_add_le_add_right (((le (hl _) (hl x) (hl x) _ _).1.1 this).trans_eq (by rw [hc, add_nsmul]))
  have sq : (n + m) ^ 2 + 0 = (r ^ j) ^ 2 := by rw [hm, add_zero]
  have low := p.symm.div_mem_regularSubalgebra hW b hr ((p.right.smallRelation_sq_scaledTheta hW b r₀ (l (w z))).pow (2 * m))
    (by simpa using even_of_sq_add_eq_prime_pow_sq sq) sq (fun a a' => by simp; ring) hz (l ((n + m) • z - 2 • v (w z)))
  rw [Pi.pow_apply, ← pow_mul, ← mul_assoc, ← hm] at low
  replace low := nsmul_le_nsmul_right ((le (hl _) (hl (w z)) hz _ _).1.1 low) n
  have scale : f (v (w z)) = n • n • f z := by
    have zero : f 0 = 0 := by simpa using quadratic_zsmul_add_zsmul law 0 0 z z
    simpa [show v (w z) = n • z by simpa only [fix] using p.square z, sq, ← mul_nsmul', ← natCast_zsmul, pow_two,
      mul_zsmul] using quadratic_zsmul_add_zsmul law n 0 z z
  rw [← mul_nsmul', ← key p.symm z, nsmul_add, add_le_add_iff_left, scale, smul_comm] at low
  replace low := le_of_nsmul_le_nsmul_right n₀ (le_of_nsmul_le_nsmul_right (n := 4 * m) (by omega) low)
  refine ⟨l _, (hl _).1, (le (hl _) hz hz _ _).2.2 (le_of_nsmul_le_nsmul_right n₀ ?_)⟩
  rw [← hm, ← mul_nsmul', ← key p z, fix, nsmul_add, smul_comm n (4 * m)]
  exact add_le_add_right (nsmul_le_nsmul_right low _) _

end PeriodLatticeRealization
