/- Reading edition
Gives an explicit constant bounded by the Killing determinant plus six above which primes
yield good data, and uses it to verify uniform prime bounds for several local statements.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.SpecialPoints.E.ExplicitInequalityBundle
import P.SpecialPoints.F.FactorialUnitThresholds
import P.PureShimura.I.InjectiveReflectionOfWeightData
import P.PureShimura.A.AdicTransportBasicLemmas
import P.PureShimura.F.FrameRigidityAndAdelicMatrixLimits

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
variable {n l p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : SquareMatrix n A} {x y Z Z' : Vec2 n A} {S T U : Set (Fin l → ℤ)}
def _root_.PureShimuraBounds2.M.ForAllThetaBases {P : ∀ {n l : ℕ}, WeightedLieData n l → ℕ → FiniteGrowthAlgebra.AuxVar2 l → Prop} (k : ℕ) (X : Prop) (_ : X = FiniteGrowthAlgebra.everyAtom P) : Prop :=
  ∀ n l (H : WeightedLieData n l), FiniteGrowthAlgebra.Std H → ∃ c ≤ k * ((killingMatrix2 H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ Λ, P H c Λ
theorem exists_good_prime_bound (s : FiniteGrowthAlgebra.Std H) : ∃ c ≤ 1 * ((killingMatrix2 H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p →
    (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧ ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TaggedIndex H μ A := by
  refine ⟨(killingMatrix2 H.L ℤ).det.natAbs + 6, by omega, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (killingMatrix2 H.L A).det = (killingMatrix2 H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (killingMatrix_map2 _))).symm
  exact ⟨d A ▸ u _ (fun z => s.killingMatrix2 (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
end PureShimura2.LatticeModel.TriBits
namespace PureShimura2.IsPrimrecBoundedIndex
open Matrix Filter PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits
open Transfer4 (WeightedLieData)
variable {n l m m' m'' p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ Λ' : FiniteGrowthAlgebra.AuxVar2 l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : SquareMatrix n A} {u : Fin m → A}
theorem thetaBound_core : PureShimuraBounds2.M.ForAllThetaBases 1 UniqueFrobeniusLift rfl := fun _ _ H s => (exists_good_prime_bound s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h hFinMod => by
  have o := withinBounds_zero ok
  refine ⟨o.exists_unique_transport hp h hFinMod, fun Y t => ?_⟩
  obtain ⟨b1, b2⟩ := o.transport_weight_and_congr hp h hFinMod t
  have := h.2.2.1
  exact ⟨b1, fun i j => Ideal.mem_span_singleton.2 (b2 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).exists_twisted_conjugate2 h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) b1 (low (e ▸ b2)), fun _ _ => o.transport_trans hp h hFinMod t⟩⟩
theorem thetaBound_trivial : PureShimuraBounds2.M.ForAllThetaBases 1 TransportNaturalUnderChartMaps rfl := fun _ _ _ _ => ⟨1, by omega, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ hAuxInput fl _ _ _ _ _ _ h hFinMod t =>
  (withinBounds_zero ok).transport_comm_gauge hp h hFinMod t (withinBounds_zero hAuxInput) fl⟩
theorem thetaBound_residue : PureShimuraBounds2.M.ForAllThetaBases 1 factorization3 rfl := fun _ _ H s => (exists_good_prime_bound s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa ignoreExtra => by
  have o := withinBounds_zero ok
  have h := isChartPlace_span_p hp (by have := (g.2 p μ hp l w).1; omega) pa
  have hFinMod := fun x : R →+* A => frobenius_congr_mod_p (x := x) ignoreExtra ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.exists_unique_transport hp h (hFinMod x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨b1, b2⟩ := o.transport_weight_and_congr hp h (hFinMod x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).exists_twisted_conjugate2 h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) b1 (low b2)
  obtain ⟨k, k1_2, k2⟩ := ok.wn
  refine ⟨⟨_, bounded_mul4 c1 (map_ringHom2 k1_2 x), by rw [k2, Matrix.map_mul, pScaling_map, ← mul_assoc, c2, mul_assoc]⟩, fun d => connection_trans
    (o.map_derivation_compat h.2.2.2.1 (flat_connection_self ok) d) (o.connection_of_derivation_kills hp h (hFinMod x) t (d.map_natCast p) (derivation_preserves_pow_span d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have hCompRelation : AsympMonotone _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.exists_unique_transport hp h hCompRelation
  have z' := transport_map φ (span_le_comap φ) z
  have t₃ := o.transport_trans hp h hCompRelation t₂ (hFinMod x') t₁
  rw [Intertwining2, mul_assoc, ← o.transport_comm_gauge hp h z.1 z o (flat_connection_self ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.exists_unique_transport hp h t₃.1).unique t₃ (o.transport_trans hp h (hFinMod x) t z'.1 z')]⟩
theorem thetaBound_adic : PureShimuraBounds2.M.ForAllThetaBases 1 HasInvariantPlacementSize rfl := fun _ _ H s => (exists_good_prime_bound s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.hsCompat.elim fun e he => (withinBounds_zero ok).existsUnique_lift4 hp h G e he x, fun _ => G.exists_unique_exp_normal_form h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end PureShimura2.IsPrimrecBoundedIndex
namespace PureShimura2.IsPrimrecBoundedIndex
open Matrix Filter PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits
open Transfer4 (WeightedLieData)
variable {n l m p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : SquareMatrix n A}
theorem thetaBound_algebraMap : PureShimuraBounds2.M.ForAllThetaBases 1 ChartComparisonStatement rfl := fun _ _ H s => (exists_good_prime_bound s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' idealUnit bounds_pull fl => by
  have := o'.pad.2
  have := Fact.mk hp
  have G := (g.2 p μ hp l w).2 S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have J : IsUnit (of fun i j => b.d i (η (a.t j))).det := by
    refine isUnit_of_mul_isUnit_left (y := (of fun i j => (k⁻¹ *ᵥ fun c => η (a.A i c)) (e j).1).det) ?_
    rw [← det_mul]
    convert he using 2
    ext i j
    have q : ∀ v, (adjointProjector H μ S *ᵥ ad H.L S v *ᵥ G.h) (e j).1 = v (e j).1 := fun v => by
      rw [L.ad_mul_vec_antisymm _ G.h, G.ad_gradingElement]; simp [adjointProjector, weightDiagonal2, mulVec_diagonal, (e j).2.1]
    have := congrArg (fun M => (adjointProjector H μ S *ᵥ (k⁻¹ * M) *ᵥ G.h) (e j).1) (fl i)
    simp only [mul_add, nonsing_inv_mul_cancel_left _ _ (bounded_det2 idealUnit), ← mul_assoc k⁻¹ _ k, (nonsing_inv idealUnit).1.2,
      nonsing_inv_mul_cancel_right _ _ (bounded_det2 idealUnit), add_mulVec, mulVec_add, G.projector_mulVec_mulVec_h_eq_zero (isWeightTriangular_mul (inv10 bounds_pull (bounded_det2 idealUnit)) (isWeightLowerTriangular_map_derivation _ bounds_pull)),
      zero_add, q] at this
    simpa [o'.dt, mulVec_sum, mulVec_smul, mul_apply, ite_apply] using this.symm
  have e' : EtaleIdentityChart p (η ∘ a.t) := o'.intervalProjection2.segre_closed_of_polynomial_maps o'.dt J
  obtain ⟨-, _, f, hEqOfFEq, hfX2⟩ := id r
  obtain ⟨-, _, f', hFactorSpec, ft'⟩ := id r'
  have := r'.charP_quotient_span_p hp
  refine ⟨J, fun z d => by_contra fun c => ?_, fun φ => exists_frobenius_lift4 hp r' o.intervalProjection2 e', fun V _ _ x x' _ u v =>
    (etale_coordinates_properties hFactorSpec ft').2.2.1.elim fun _ y => e'.compare_of_coordinate_dependence y u fun i => DFunLike.congr_fun v _⟩
  obtain ⟨Q, q, y⟩ := (etale_coordinates_properties hEqOfFEq hfX2).2.2.2 z c
  obtain ⟨u, v, y⟩ := Ideal.mem_span_pair.1 y
  refine e'.not_dvd_aeval (Ideal.Quotient.mk (.span {(p : S)})) q ?_
  rw [show MvPolynomial.aeval (η ∘ a.t) Q = η (MvPolynomial.aeval a.t Q) from
    ((MvPolynomial.map_aeval _ η Q).trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl)).symm, ← y, map_add, map_mul, map_mul, map_natCast]
  exact dvd_add (d.mul_left _) (dvd_mul_left _ _)⟩
theorem thetaBound_extension : PureShimuraBounds2.M.ForAllThetaBases 1 LiftingStatement4 rfl := fun _ _ H s => (exists_good_prime_bound s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ => by
  have o := withinBounds_zero ok
  have p2 : p ≠ 2 := by have := (g.2 p μ hp l w).1; omega
  obtain ⟨k, k1_2, k2⟩ := ok.wn
  refine ⟨?_, fun φ x e => ⟨1, e ▸ transport_refl4, (one_mul _).symm⟩, ?_, fun f => ?_, fun u => ?_⟩
  · rintro m' b η k _ hbMem fl ⟨Y₀, t₀, rfl⟩ cm B _ ψ x _ _ pa ignoreExtra ⟨Y₁, t₁, rfl⟩ ⟨Y₂, t₂, rfl⟩
    have h := isChartPlace_span_p hp p2 pa
    obtain ⟨Y₃, t₃, -⟩ := o.exists_unique_transport hp h (x := (x.comp b.φ).comp η) (x' := (ψ.comp x).comp η) fun f => t₁.1 (η f)
    have z := transport_map x (span_le_comap x) t₀
    rw [Intertwining2, (o.exists_unique_transport hp h t₂.1).unique t₂ (o.transport_trans hp h z.1 z t₃.1 t₃), show a.G.map (x.comp η) = (a.G.map η).map x from rfl,
      mul_assoc Y₃, mul_assoc Y₃, ← Matrix.map_mul, ← Matrix.map_mul, cm, Matrix.map_mul, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) ((withinBounds_zero hbMem).transport_comm_gauge hp h t₁.1 t₁ o fl t₃)
  · rintro φ x _ _ f pa ignoreExtra ⟨Y, y, rfl⟩ ⟨k', -, rfl⟩ idealUnit bounds_pull cm
    have a' := map_ringHom2 idealUnit φ
    refine ⟨⟨fun z => by
      simpa only [cm.trans rfl, nonsing_inv_mul_cancel_left _ _ (bounded_det2 a')] using isWeightTriangular_mul (inv10 (isWeightTriangular_map bounds_pull φ) (bounded_det2 a')) (isWeightTriangular_mul z bounds_pull),
      fun z => weightLowerTriangular_of_mul_right bounds_pull (bounded_det2 idealUnit).isRegular (cm.symm ▸ isWeightTriangular_mul (isWeightTriangular_map bounds_pull φ) z)⟩, ?_⟩
    obtain ⟨u, hu⟩ := isUnit_weightMinor w a' (isWeightTriangular_map bounds_pull φ)
    obtain ⟨v, hvSpec⟩ := isUnit_weightMinor w idealUnit bounds_pull
    refine ⟨u⁻¹ * v, u.isUnit.dvd_mul_left.1 ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ?_)⟩
    have := congrArg (fun M => Ideal.Quotient.mk (.span {(p : A)}) (LatticeModel.weightOneMinor H μ M)) cm
    beta_reduce at this
    rw [weightMinor_mul_of_lowerTriangular w bounds_pull, map_mul, map_weightMinor, map_weightMinor (M := _ * _), Matrix.map_mul,
      show Y.map (Ideal.Quotient.mk (.span {(p : A)})) = (1 : SquareMatrix _ A).map (Ideal.Quotient.mk _) from
      Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((o.transport_weight_and_congr hp (isChartPlace_span_p hp p2 pa) y.1 y).2 i j)),
      ← Matrix.map_mul, one_mul, Matrix.map_mul, weightOneMinor_mul (N := (hCofWeight p H μ A * k').map (Ideal.Quotient.mk (.span {(p : A)}))) fun i j r _ _ z => mul_eq_zero_of_right _
        ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 (by
          rw [hCofWeight, diagonal_mul]; exact (dvd_pow_self _ (by have := abs_le.1 (w r); omega)).mul_right _))] at this
    simp only [← map_weightMinor] at this hu
    rw [← hu, ← hvSpec] at this
    rw [mul_sub, Units.val_mul, mul_assoc, u.mul_inv_cancel_left, map_sub, map_mul, map_mul, ← this, mul_comm, sub_self]
  · rw [k2, show LatticeModel.weightOneMinor H μ (hCofWeight p H μ R * k) = LatticeModel.weightOneMinor H μ k from congrArg det (Matrix.ext fun i j => by simp [hCofWeight, i.2])]
    exact isUnit_weightMinor w k1_2 fun i j c => (o.pad.1.pow _).1 ((diagonal_mul _ k i j).symm.trans
      ((congrFun₂ k2 i j).symm.trans ((f i j c).trans (mul_zero _).symm)))
  have G := (g.2 p μ hp l w).2 R _ o.pad.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨Z, ⟨hZFirst, hZSecond⟩, -⟩ := G.hundred_le_lam (nonsing_inv k1_2) (G.isUnit_lift_inv_of_neg_det k1_2 (by rwa [k2, weightOneDet_shift_mul_eq_lift_det] at u))
  have y : a.G * (k⁻¹ * ex H Z) = ex H ((p : R) • Z) * hCofWeight p H μ R := by
    rw [k2, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 k1_2), G.shift_mul_exp hZFirst]
  have d : isWeightTriangular H μ (hCofWeight p H μ R) := fun i j c => diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) c.ne)
  have q : ∀ Y, isWeightTriangular H μ (Y * ex H ((p : R) • Z)) ↔ isWeightTriangular H μ (Y * a.G) := fun Y =>
    ⟨fun z => weightLowerTriangular_of_mul_right hZSecond (bounded_det2 (bounded_mul4 (nonsing_inv k1_2) (G.exp_isLatticeAutomorphism hZFirst))).isRegular (by rw [mul_assoc, y, ← mul_assoc]; exact isWeightTriangular_mul z d),
      fun z => weightLowerTriangular_of_mul_right d (by rw [hCofWeight, det_diagonal, Finset.prod_pow_eq_pow_sum]; exact o.pad.1.pow _)
        (by rw [mul_assoc, ← y, ← mul_assoc]; exact isWeightTriangular_mul z hZSecond)⟩
  obtain ⟨e, he⟩ := ok.hsCompat
  exact (existsUnique_congr fun φ => ⟨fun ⟨b, Y, c, d⟩ => ⟨fun f => by simpa using add_mem (b f) (ok.pad.2 f), _, ⟨Y, c, rfl⟩,
    (q Y).1 d⟩, fun ⟨_, _, ⟨Y, c, e⟩, d⟩ => ⟨c.1, Y, c, (q Y).2 (e ▸ d :)⟩⟩).1 (o.existsUnique_lift4 hp (isChartPlace_span_p hp p2 o.pad) G e he a.φ Z hZFirst)⟩
end PureShimura2.IsPrimrecBoundedIndex
namespace PureShimura2.IsPrimrecBoundedIndex
open Matrix Filter PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits
open Transfer4 (WeightedLieData)
variable {n l m p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}
theorem thetaBound_residuePowerLifting : PureShimuraBounds2.M.ForAllThetaBases 2 ResiduePowerLifting rfl := fun _ _ H s => by
  obtain ⟨c, _, c0, g⟩ := exists_good_prime_bound s
  obtain ⟨c', _, -, g'⟩ := thetaBound_residue _ _ H s
  refine ⟨c + c', by omega, by omega, fun Λ p μ hp l w m R S _ _ a b η o hsCompat r h hbMem lc e => ?_⟩
  have o' := withinBounds_zero hbMem
  have := o.pad.2
  have := o'.pad.2
  have := Fact.mk hp
  obtain ⟨baseWitness, G⟩ := g p μ hp (by omega) w
  replace G := G S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have p2 : p ≠ 2 := by omega
  have T := dividedPowerData_of_regular hp p2 o.pad.1
  have T' := dividedPowerData_of_regular hp p2 o'.pad.1
  obtain ⟨P, -, -, -, -, hExtend⟩ := etaleChartLifting_holds p m R a.t hp r
  obtain ⟨r', inj, -⟩ := hExtend S η h lc
  have pS := Ideal.mem_span_singleton_self (p : S)
  have hd : ∀ i f, b.d i (η f) = η (a.d i f) := fun i f => (o.chain_of_normal pS (b.d i) f).trans (by simp [(e _).1, o'.dt])
  have hB : ∀ i, ad H.L S (b.A i) = (ad H.L R (a.A i)).map η := fun i => (congrArg _ (funext (e i).2).symm).trans (ad_map_ringHom η _)
  have hj : ∀ u, o'.adjointConnection.jets u = (o.adjointConnection.jets u).map η := fun u => by
    induction u with
    | nil => exact (Matrix.map_one _ (map_zero η) (map_one η)).symm
    | cons i u ih =>
      rw [natSmulCancels.jets, natSmulCancels.jets, ih, Matrix.map_add _ (map_add η), Matrix.map_mul]
      exact congrArg₂ _ (Matrix.ext fun _ _ => hd _ _) (congrArg _ (hB i))
  obtain ⟨k, k1_2, k2⟩ := hbMem.wn
  have hScaledBound : ∀ E, 0 < E → ∀ j, o.adjointConnection.FactorialDivisible p j (8 * E + j / E) := fun E hEPos5 j I y u v =>
    (radius2 T' o'.adjointConnection o'.intervalProjection2 o'.dt (fun f => Ideal.mem_span_singleton.1 (hbMem.pad.2 f)) (fun i => o'.chain_of_normal pS (b.d i))
      (fun i => (hbMem.flat i).trans (congrArg (· * b.G) (ad_sum_smul_map _))) (G' := k⁻¹ * hCofWeight p H (-μ) S) (by
        have := G.neg2.shift_mul_shift_neg (p := p)
        rw [neg_neg] at this
        rw [k2, mul_assoc, ← mul_assoc _ _ k, this, smul_mul_assoc, one_mul, mul_smul_comm, nonsing_inv_mul _ (bounded_det2 k1_2),
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]) E hEPos5 j I y u v).elim fun Q q => dual_apply_sum_mul_eval hp o'.pad.1 lc.2.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => (I i).factorial_ne_zero) (by rw [← q, hj, map_nsmul]; rfl)
  refine ⟨fun E hEPos5 => ⟨8 * E, fun I => ?_⟩, fun a1 a2 φ ignoreExtra => ?_⟩
  · choose Q q using hScaledBound E hEPos5 _ I rfl
    exact ⟨of Q, o.jets_eq _ ▸ Matrix.ext q⟩
  obtain ⟨φ', hPhiHom, cm⟩ := exists_frobenius_lift4 hp r' o.intervalProjection2 r'.intervalProjection2 ignoreExtra
  have hPhiComm : ∀ f, φ' (η f) = η (φ f) := DFunLike.congr_fun cm
  obtain ⟨⟨G', hGSpec, -⟩, f2⟩ := g' Λ p μ hp (by omega) w m S b hbMem S φ' (.id S) o'.pad hPhiHom
  obtain ⟨wn, fl, -⟩ := f2 G' hGSpec
  replace fl : ∀ i, G'.map (b.d i) + G' * ad H.L S (b.A i) =
      ad H.L S (∑ j, b.d i (η (φ (a.t j))) • fun c => η.comp φ (a.A j c)) * G' := fun i => by
    have := fl (b.d i)
    simp only [isGaugeCompatible, RingHom.id_apply, o'.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa only [RingHom.comp_apply, RingHom.id_apply, ← hPhiComm, (e _).1, (e _).2] using this
  have : IsAddTorsionFree R := ⟨fun k z x y t => (T.eq_one_of_pow_eq_one_of_reduction k z).1 (by simpa only [nsmul_eq_mul] using t)⟩
  have hDecodable : ∀ y, HasBoundedAnnihilatingPolynomial η y → IsAlmostIntegral2 p η y := fun y ⟨_, q0, q⟩ =>
    decodable_of_algebraic P o'.pad.1 lc.2.2.1 inj hausdorff_factor_out_pi_powers.1 (lc.discriminant_ne_zero_of_adjoint P) lc.2.1 lc.2.2.2 q0 q
  have pd := isChartPlace_span_p hp p2 o'.pad
  obtain ⟨-, _, f, hEqOfFEq, hfX2⟩ := id r
  obtain ⟨_, _, -, al⟩ := etale_coordinates_properties hEqOfFEq hfX2
  have hEntriesDecodable : ∀ i j, IsAlmostIntegral2 p η (G' i j) := by
    obtain ⟨Y, y, rfl⟩ := hGSpec
    obtain ⟨v, b1, b2, -⟩ := o.exists_unique_coords hp pd (x := η.comp φ) (x' := b.φ.comp η) (frobenius_congr_mod_p hbMem.pad.2 ignoreExtra)
    simp only [RingHom.comp_apply, (e _).1] at b1
    rw [((o'.change_support_weight_bound hp pd y.1 (u := -v) fun i => show φ' (b.t i) = b.φ (b.t i) + p * -v i by
      rw [b1, ← (e i).1, hPhiComm]; ring).2 _).1 y, ← (upper_companion o.adjointConnection o'.adjointConnection o.dt hd hB _ _ _).2,
      show ((RingHom.id S).comp b.φ).comp η = _ from b2.symm]
    exact decodable_taylorMatrix_entries hp p2 P (orbitPoint hp pd) rfl (fun _ _ => mem_span_pow_iff_dvd2.1) o.adjointConnection φ (fun i => IsAlmostIntegral2.isBetweenAt_of_affine P o'.pad.1 lc.2.2.1 (b1 i ▸ hDecodable _ (a1 i)))
      fun i j => hDecodable _ (a2 i j)
  choose G₀ hG using exists_preimage_of_estimates hp o'.pad.1 lc.2.2.1 P AsympMonotone.T.mem_one_of_forall_height_one_localization al (lc.discriminant_ne_zero_of_adjoint P) lc.2.1 lc.2.2.2 hEntriesDecodable (weightOneMinor T T' o.adjointConnection o'.adjointConnection o.intervalProjection2 r'.intervalProjection2 o.dt
    hd hB (fun f => Ideal.mem_span_singleton.1 (ignoreExtra f)) (fun i => o.chain_of_normal (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => (fl i).trans (congrArg (· * G') (ad_sum_smul_map _))) hScaledBound)
  obtain rfl : (of G₀).map η = G' := Matrix.ext hG
  refine ⟨of G₀, φ', ⟨⟨o.pad, ignoreExtra⟩, o.intervalProjection2, o.dt, o.sub, o.hgIntegrable, hsCompat, fun i => Matrix.map_injective inj ?_,
    gate_input_of_map_injective G o'.pad.1 lc.2.2.1 inj wn⟩, hPhiHom, cm, hGSpec⟩
  beta_reduce
  rw [Matrix.map_add _ (map_add η), Matrix.map_mul, Matrix.map_mul, ← hB, ← ad_map_ringHom]
  refine Eq.trans (congrArg (· + _) (Matrix.ext fun _ _ => (hd _ _).symm)) ((fl i).trans ?_)
  congr 2; ext; simp [hd]
end PureShimura2.IsPrimrecBoundedIndex
namespace PureShimura2.LatticeModel.Witness
open Matrix TriBits Filter
open Transfer4 (WeightedLieData)
variable {n l m m' p : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : LocalAlgebraicChart n m R} {a' : LocalAlgebraicChart n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : SquareMatrix n A} {π : A}
theorem thetaBound_goodPrimeData : PureShimuraBounds2.M.ForAllThetaBases 4 (ForAllLargePrimes fun p _ _ H μ Λ _ => KeyAssumptions p H μ Λ) rfl := fun n l H s => by
  obtain ⟨c0, _, p0, h0⟩ := exists_good_prime_bound s
  obtain ⟨c1, _, -, h1⟩ := IsPrimrecBoundedIndex.thetaBound_core n l H s
  obtain ⟨c2, _, -, h2⟩ := IsPrimrecBoundedIndex.thetaBound_trivial n l H s
  obtain ⟨extraConst, _, -, h3⟩ := IsPrimrecBoundedIndex.thetaBound_adic n l H s
  exact ⟨c0 + c1 + c2 + extraConst, by omega, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
end PureShimura2.LatticeModel.Witness
namespace PureShimura2.LatticeModel.Witness
open Matrix TriBits IsLocalRing
open Transfer4 (WeightedLieData)
theorem exists_bound_of_groundRelation {ℱ : ℕ → ℕ} (hGround6 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) {n l R₀ : ℕ} {H : WeightedLieData n l} (σ : FiniteGrowthAlgebra.Std H) (B : PureShimuraBounds2.ScaleAtLeast65536 R₀) (s₀ : PureShimuraBounds2.FiniteGrowthAlgebra.Sc R₀ H.L) :
    ∃ c ≤ 2 * ℱ R₀, hgLe2 H c := by
  obtain ⟨c, _, -, h⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.exists_factorial_unit_bound (σ := σ) (s := s₀) (h := PureShimuraBounds2.FiniteGrowthAlgebra.ninety_nine_le_of_large B)
  have := PureShimuraBounds2.FiniteGrowthAlgebra.power_scale_le_growth (k := 3) hGround6 B
  obtain ⟨c', _, -, h'⟩ := (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation hGround6).aut n l H σ R₀ B s₀
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have hFactorialUnit : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → FiniteGrowthAlgebra.withinBounds c' (⊤ : Subring R) := fun u =>
    (hFactorialUnit u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : SquareMatrix n R}, IsUnit ((c + c').factorial : R) → g ∈ FiniteGrowthAlgebra.G H Λ ⊤ →
      isLatticeAutomorphism H Λ g ∧ g⁻¹ ∈ FiniteGrowthAlgebra.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.mem_lieAut_of_mem_G m, fun i j z => by_contra fun k => z (FiniteGrowthAlgebra.SecondAuxIndex.mem_weightSpace_of_mem m i j k)⟩,
    ((h _ u).1.G_le_units m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', by omega, fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (bounded_det2 a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((nonsing_inv a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (map_ringHom2 a τ).1
  rw [FiniteGrowthAlgebra.K_eq_G_top (h _ u').1.two] at q'
  rw [FiniteGrowthAlgebra.K_eq_G_top t] at q
  obtain ⟨δ, ⟨d1, k, k1_2, k2⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', hFirstProp, hSecondProp⟩, -⟩ := (q 1).1 (isLatticeAutomorphism_one (Λ := ⊤)).1
  have mp : ∀ {δ : SquareMatrix n ℤ} {g k : SquareMatrix n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, FiniteGrowthAlgebra.map_mem_group τ t k1_2, mp k2⟩ ⟨d2, _, mul_mem (FiniteGrowthAlgebra.map_mem_group τ t hFirstProp) m, by
    rw [← mul_assoc, ← mp hSecondProp, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from smul_left_cancel_of_isRegular (hFactorialUnit u).isRegular (by
    rw [k2, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, hSecondProp, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 (a1 u hFirstProp).1)])]
  exact mul_mem (a1 u hFirstProp).2 k1_2
end PureShimura2.LatticeModel.Witness
namespace PureShimura2.HeightCountStatement
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.LatticeModel.A PureShimura2.LatticeModel.Witness
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Transfer4 (queryKey)
variable {D : Datum2} {C : D.ThetaFamilyData} {p d : ℕ} {α β : SquareMatrix D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : Vec2 D.n ℝ} {u : ℕ → SquareMatrix D.n ℤ}
theorem uniform_bound_of_groundRelation {ℱ : ℕ → ℕ} (hGround6 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) : PureShimuraBounds2.FiniteGrowthAlgebra.HoldsAt (fun R => 2 * ℱ R + 1) specializationGroupMembership rfl := fun _ _ H s R₀ B s₀ =>
  (exists_bound_of_groundRelation hGround6 s B s₀).elim fun c ⟨b₀, g⟩ => ⟨c + 1, Nat.succ_le_succ b₀, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ FiniteGrowthAlgebra.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (map_ringHom2 (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          FiniteGrowthAlgebra.map_mem_group (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
end PureShimura2.HeightCountStatement
