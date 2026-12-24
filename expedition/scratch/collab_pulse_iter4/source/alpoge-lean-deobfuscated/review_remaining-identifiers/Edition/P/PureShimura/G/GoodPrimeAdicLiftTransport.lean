/- Reading edition
Packages properties holding for good odd primes into a structure, then derives uniqueness
and existence of p-adic lifts, reflexive transports, and uniformization comparisons for
Frobenius lifts over p-adically complete rings.
-/

import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
import P.PureShimura.F.FrobeniusIterateDivisibility
import P.PureShimura.F.FrobeniusTransportMatrices
import P.PureShimura.T.TorusAndRootElementsOfChevalleyGroups

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.AdicChartLifts
open Matrix LatticeModel LatticeModel.TriBits
open PureShimura2.IsPrimrecBoundedIndex (FlatConnectionData withinBounds_zero transport_map connection_trans frobenius_congr_mod_p span_le_comap isChartPlace_span_p flat_connection_self EtaleIdentityChart eq_zero_of_mem_all_pow)
open Transfer4 (WeightedLieData)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ Λ' : FiniteGrowthAlgebra.AuxVar2 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : SquareMatrix n A}
  {Z Z' : Vec2 n A}

variable (p H μ) in
structure LiftingHypotheses : Prop where
  hp : p.Prime
  o : p ≠ 2
  hRelation3 : ∀ {A : Type} [CommRing A], TorsionApproximation p A → TaggedIndex H μ A
  inducedMap : ∀ {A : Type} [CommRing A] {Λ} {g : SquareMatrix n A}, TorsionApproximation p A → g ∈ FiniteGrowthAlgebra.G H Λ ⊤ → isLatticeAutomorphism H Λ g
  wn : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : LocalAlgebraicChart n m R} {φ : A →+* A} {x G}, a.withinBounds p H μ Λ → TorsionApproximation p A → Lift p φ →
    IsLiftCompatible p H a φ x G → HasIndexFactorization p H μ Λ G ∧ ∀ d, isGaugeCompatible H a a d x (φ.comp x) G
  hgZero2 : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : LocalAlgebraicChart n m R} {Z}, a.withinBounds p H μ Λ → TorsionApproximation p A → ActiveKeysBounded H μ Λ Z → ∀ x : R →+* A,
    ∃! x', AsympMonotone (pIdeal p A) x x' ∧ ∃ Y, IsPrimrecBoundedIndex H a (pIdeal p A) x x' Y ∧ isWeightTriangular H μ (Y * ex H ((p : A) • Z))
theorem codeBit_closed (s : FiniteGrowthAlgebra.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → LiftingHypotheses p H μ := by
  obtain ⟨c, c0, h⟩ := curve_point_gives_solution s
  obtain ⟨c1, -, h1⟩ := PureShimura2.IsPrimrecBoundedIndex.parameterFiber _ _ H s
  obtain ⟨c2, -, h2⟩ := PureShimura2.IsPrimrecBoundedIndex.hgZero2 _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P ignoreExtra f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P ignoreExtra).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (isChartPlace_span_p hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have six_isUnit : IsUnit (2 * 3 : A) := by convert E.six_isUnit using 1; norm_num
  have γ : FiniteGrowthAlgebra.TaggedIndex H A := ⟨isUnit_of_mul_isUnit_left six_isUnit, isUnit_of_mul_isUnit_right six_isUnit, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.ResidueVector i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from FiniteGrowthAlgebra.coeff_operator_eigen_eq i] at this
    rw [FiniteGrowthAlgebra.coeff_operator_eigen_eq]; exact this⟩
  obtain ⟨g', -, e⟩ := FiniteGrowthAlgebra.SecondAuxIndex.G_le_units γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), FiniteGrowthAlgebra.SecondAuxIndex.isHomogeneous_of_mem γ h⟩, fun i j z => by_contra fun c =>
    z (FiniteGrowthAlgebra.SecondAuxIndex.mem_weightSpace_of_mem h i j c)⟩
theorem transfer_of_forall {Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → ℕ → Prop}
    (h : ∀ p n l (H : WeightedLieData n l) μ Λ c, LiftingHypotheses p H μ → Q p H μ Λ c) : ForAllLargePrimes Q :=
  fun n l H s => (codeBit_closed s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩

theorem uniformization_map_comp (h : IsLiftCompatible p H a φ x G) (τ : A →+* B) {ψ : B →+* B} (e : ψ.comp τ = τ.comp φ) : IsLiftCompatible p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  refine ⟨Y.map τ, ?_, Matrix.map_mul⟩
  rw [← RingHom.comp_assoc x τ ψ, e]; exact transport_map τ (span_le_comap τ) t
theorem derivation_map_one (d : right2 A) : (1 : SquareMatrix n A).map d = 0 := by
  ext i j; simp [one_apply, apply_ite d]
theorem symm_of_mul_eq_one2 {d : right2 A} {y : R' →+* A} (h : isGaugeCompatible H a b d x y g) (e : g' * g = 1) : isGaugeCompatible H b a d y x g' := by
  have z := PureShimura2.IsPrimrecBoundedIndex.natSmulCancels.map_mul_leibniz d g' g
  rw [e, derivation_map_one] at z
  rw [isGaugeCompatible, ← mul_one (_ + _), ← mul_eq_one_comm.1 e, ← mul_assoc, add_mul, mul_assoc g', ← h, mul_add, ← add_assoc, ← z, zero_add,
    ← mul_assoc, e, one_mul]
theorem det_isRegular_of_mul_eq_smul {c : A} (r : IsRegular c) (e : g * g' = c • 1) : IsRegular g.det :=
  (isRegular_mul_iff.1 (by rw [← det_mul, e, det_smul, det_one, mul_one]; exact r.pow _)).1
theorem eq_of_mul_eq_of_regular {c : A} (r : IsRegular c) (e : g * g' = c • 1) (h : G * g = G' * g) : G = G' :=
  smul_left_cancel_of_isRegular r (by rw [← mul_one G, ← mul_one G', ← mul_smul_comm, ← mul_smul_comm, ← e, ← mul_assoc, h, mul_assoc])
theorem uniqueLift {I : Ideal A} [IsHausdorff I A] (u : (p : A) ∈ I) (s : ∀ w : R, ∃ a, (p : R) ∣ w - a ^ p) (h : AsympMonotone I x x') : x' = x := by
  have : ∀ k w, x' w - x w ∈ I ^ (k + 1) := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact h
    | succ k ih =>
      intro w
      obtain ⟨a, b, e⟩ := s w
      obtain ⟨r, f⟩ := Polynomial.powAddExpansion (x a) (x' a - x a) p
      have : x' w - x w = (x' b - x b) * p + (x' a - x a) * (p * x a ^ (p - 1) + r * (x' a - x a)) := by
        rw [add_sub_cancel] at f
        rw [sub_eq_iff_eq_add.1 e]; simp only [map_add, map_mul, map_pow, map_natCast]
        linear_combination f
      rw [this, pow_succ]
      exact add_mem (Ideal.mul_mem_mul (ih b) u) (Ideal.mul_mem_mul (ih a) (add_mem (I.mul_mem_right _ u) (I.mul_mem_left _ (h a))))
  exact RingHom.ext fun w => sub_eq_zero.1 (eq_zero_of_mem_all_pow (I := I) fun k => Ideal.pow_le_pow_right k.le_succ (this k w))
theorem exists_pth_power_mod_p (w : IsPadicHenselRing p W) (c : W) : ∃ a, (p : W) ∣ c - a ^ p := by
  have := Ideal.Quotient.nontrivial_iff.2 w.2.2.1.ne_top
  have := (Ideal.Quotient.mk (pIdeal p W)).domain_nontrivial
  obtain ⟨a, e⟩ := w.2.2.2 _ (Polynomial.monic_X_pow_sub_C c w.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C w.1.pos]; exact_mod_cast w.1.pos)
  exact ⟨a, dvd_sub_comm.1 (by simpa using e)⟩
theorem mem_group_of_lieGroup (h : Lie.isAutomorphismMatrix H.L g) : isLatticeAutomorphism H ⊤ g := ⟨h, fun _ _ _ => trivial⟩
theorem level2 : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) g ↔ isLatticeAutomorphism H ⊤ g ∧ isWeightTriangular H μ g ∧ isWeightTriangular H (-μ) g := by
  have z : ∀ i j, H.wt i - H.wt j ∈ FiniteGrowthAlgebra.hPrimeCase ⊤ μ ↔ H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := fun i j => by
    simp [FiniteGrowthAlgebra.hPrimeCase, sub_eq_zero]
  simp only [isLatticeAutomorphism, isWeightTriangular, z, dotProduct_neg]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ _ => trivial⟩, fun i j c => by_contra fun e => c.ne (h.2 i j e), fun i j c =>
    by_contra fun e => c.ne (by rw [h.2 i j e])⟩, fun h => ⟨h.1.1, fun i j e => by
      have := mt (h.2.1 i j) e; have := mt (h.2.2 i j) e; omega⟩⟩
theorem commutes_index_pair_of_weight (h : isLatticeAutomorphism H (FiniteGrowthAlgebra.hPrimeCase ⊤ μ) g) : g * hCofWeight p H μ A = hCofWeight p H μ A * g := by
  ext i j
  rw [hCofWeight, mul_diagonal, diagonal_mul, mul_comm]
  by_cases e : g i j = 0
  · rw [e, mul_zero, mul_zero]
  · have := mt ((level2.1 h).2.1 i j) e
    have := mt ((level2.1 h).2.2 i j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    rw [show H.wt j ⬝ᵥ μ = H.wt i ⬝ᵥ μ by omega]
theorem diagonal_isTriangular (d : Fin n → A) : isWeightTriangular H μ (diagonal d) := isWeightTriangular_iff_subFamily.2 (diagonal_weightSupported (nonnegDotSubmonoid μ).zero_mem d)
theorem mul_exp_eq_exp_mul_of_intertwine (h : g * ad H.L A Z = ad H.L A Z' * g) : g * ex H Z = ex H Z' * g := by
  rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sq, sq, ← mul_assoc, h,
    mul_assoc, h, mul_assoc]

namespace LiftingHypotheses
variable (K : LiftingHypotheses p H μ) (ok : a.withinBounds p H μ Λ) (P : TorsionApproximation p A)
include K ok P
theorem exists_unique_transport (h : AsympMonotone (pIdeal p A) x x') : ∃! Y, IsPrimrecBoundedIndex H a (pIdeal p A) x x' Y := (withinBounds_zero ok).exists_unique_transport K.hp (isChartPlace_span_p K.hp K.o P) h
theorem spliceComm {x'' Y'} (t : IsPrimrecBoundedIndex H a (pIdeal p A) x x' Y) (t' : IsPrimrecBoundedIndex H a (pIdeal p A) x' x'' Y') : IsPrimrecBoundedIndex H a (pIdeal p A) x x'' (Y' * Y) :=
  (withinBounds_zero ok).transport_trans K.hp (isChartPlace_span_p K.hp K.o P) t.1 t t'.1 t'
theorem transport_weight_and_congr (t : IsPrimrecBoundedIndex H a (pIdeal p A) x x' Y) : isLatticeAutomorphism H Λ Y ∧ ∀ i j, (p : A) ∣ (Y - 1) i j :=
  (withinBounds_zero ok).transport_weight_and_congr K.hp (isChartPlace_span_p K.hp K.o P) t.1 t
theorem transport_refl2 (x : R →+* A) : IsPrimrecBoundedIndex H a (pIdeal p A) x x 1 := by
  obtain ⟨Y, t, u⟩ := K.exists_unique_transport ok P (x := x) fun f => (sub_self (x f)).symm ▸ zero_mem _
  exact (K.transport_weight_and_congr ok P t).1.1.1.mul_eq_left.1 (u _ (K.spliceComm ok P t t)) ▸ t
theorem exists_unique_uniformization (ignoreExtra : Lift p φ) (x : R →+* A) : ∃! G, IsLiftCompatible p H a φ x G := by
  obtain ⟨Y, t, u⟩ := K.exists_unique_transport ok P (frobenius_congr_mod_p (x := x) ignoreExtra ok.pad.2)
  exact ⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => u Y' t' ▸ e⟩
theorem uniformization_of_frobenius_lift (e : φ.comp x = x.comp a.φ) : IsLiftCompatible p H a φ x (a.G.map x) := ⟨1, e ▸ K.transport_refl2 ok P _, (one_mul _).symm⟩
theorem uniformization_comparison (hBaseCase8 : b.withinBounds p H μ Λ') {η : R' →+* R} {Γ G₀ : SquareMatrix n R} (fl : ∀ i, isGaugeCompatible H a b (a.d i) (.id R) η Γ)
    (f : IsLiftCompatible p H b a.φ η G₀) (c : Intertwining2 a.φ a.G G₀ Γ) (f1 : IsLiftCompatible p H a φ x G) (f2 : IsLiftCompatible p H b φ (x.comp η) G') :
    Intertwining2 φ G G' (Γ.map x) := by
  obtain ⟨firstMap, t0, rfl⟩ := f
  obtain ⟨secondMap, t1, rfl⟩ := f1
  obtain ⟨thirdMap, t2, rfl⟩ := f2
  obtain ⟨Y, t, -⟩ := K.exists_unique_transport hBaseCase8 P (x := (x.comp a.φ).comp η) (x' := (φ.comp x).comp η) fun f => t1.1 (η f)
  have hMapComm : firstMap.map x * b.G.map (x.comp η) * Γ.map x = Γ.map (x.comp a.φ) * a.G.map x := by
    have := congrArg (·.map x) c
    simp only [Matrix.map_mul] at this
    exact this
  rw [Intertwining2, (K.exists_unique_transport hBaseCase8 P t2.1).unique t2 (K.spliceComm hBaseCase8 P (transport_map x (span_le_comap x) t0) t), mul_assoc Y, mul_assoc Y, hMapComm, ← mul_assoc,
    (withinBounds_zero ok).transport_comm_gauge K.hp (isChartPlace_span_p K.hp K.o P) t1.1 t1 (withinBounds_zero hBaseCase8) fl t, mul_assoc]
  rfl
end LiftingHypotheses
theorem uniformization_comparison : GaugeTransportCompatibility := transfer_of_forall fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ hBaseCase8 fl f c _ _ _ _ P _ => K.uniformization_comparison ok P hBaseCase8 fl f c

end PureShimura2.FrobeniusChartsAndTransfer.AdicChartLifts
