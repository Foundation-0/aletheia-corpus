/- Reading edition
Transfers implications between leveled family properties, converts leveled weight
statements into family statements, and combines all uniqueness, lift and filtration inputs
into the main assembled result.
-/

import P.PureShimura.A.AdicCompletenessAndTransportUniqueness
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.F.FrobeniusLiftStripStatements
import P.PureShimura.L.LeveledLocalAxiomsFromUniqueness
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix
open Transfer4 (WeightedLieData)
variable {n l p m N : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : LocalAlgebraicChart n m R} {I : Ideal A} {π : A} {x x₁ x₂ : R →+* A} {g Γ Y₁ Y₂ : SquareMatrix n A}
theorem leveled_family_mp {level12 levelTwo : ℕ} {testBounds bounds7 : PureShimuraBounds2.Y.KernelTestBounds} {P Q : LocalPredicate} (a : forAllLargePrimesLoc (degree18 := level12) (Sₜ := testBounds) fun e _ => P e) (b : forAllLargePrimesLoc (degree18 := levelTwo) (Sₜ := bounds7) fun e _ => P e → Q e) : forAllLargePrimesLoc (degree18 := (Nat.mul 30 (Nat.add (Nat.add (PureShimuraBounds2.Y.affineLineGrading 1) level12) levelTwo))) (Sₜ := (testBounds).conj2 (bounds7)) fun e _ => Q e := fun s =>
  let (.intro (b := _) c ⟨h, u⟩) := a s
  let (.intro (b := _) c' ⟨_, v⟩) := b s
  ⟨c + c', by omega, fun p e t l => v p e t (by omega) (u p e t (by omega))⟩
theorem family_of_leveled_statement {level12 : ℕ} {testBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → Prop} (h : forAllLargePrimesWeight (degree18 := level12) (Sₜ := testBounds) fun p _ _ H μ Λ _ => Q p H μ Λ) {P : LocalPredicate}
    (k : ∀ p (e : Loc p), (∀ Λ, Q p e.H e.μ Λ) → P e) : forAllLargePrimesLoc (degree18 := (Nat.mul 30 (Nat.add (PureShimuraBounds2.Y.affineLineGrading 1) level12))) (Sₜ := testBounds) fun e _ => P e := fun s =>
  (h _ _ s.H s.hH.1).imp_of_const fun c u => ⟨u.1, fun p e t l => k p e fun Λ => by
    subst t
    exact u.2 Λ p _ e.v.hp.1 l fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega⟩
namespace AutomorphyHypothesis
variable (W : AutomorphyHypothesis p H μ Λ) (o : a.withinBounds p H μ Λ) (d : isChartPlace p I π) (u : IsRegular Γ.det)
include W o d u
end AutomorphyHypothesis
theorem main_assembly_of_inputs2 (ty : ParallelTransportUnique) (fb : FrobeniusStructureUnique) (hgZero2 : GaugeNormalFormUnique) (hOrderAux : PowerSeriesLiftProperties) (recoversCoordinates_of_inputs : LiftFiltrationProperties) (norm_conj_eq : AlgebraicElementsInFiltration) (ext : FrobeniusEquationDescent) : GradedFamilyLiftExists := PureShimura2.LatticeModel.UniformOverLiftData.up (
  leveled_family_mp recoversCoordinates_of_inputs (leveled_family_mp norm_conj_eq (leveled_family_mp ext (family_of_leveled_statement (leveled_local_axioms_of_uniqueness ty fb hgZero2) fun p e W ext norm_conj_eq recoversCoordinates_of_inputs r m R _ a x G₂ G g o scaleChain gram al hAlg idealUnit wn b c => by
  replace W := W ⊤
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  obtain ⟨-, l', P, -⟩ := hOrderAux p 1 _ _ W.hp.1 r.scale2.1.1 r.scale2.1.2.1
  replace l' := l' _ r.scale2.1
  obtain ⟨primes, hPrimesSpec, hPrimeData, st⟩ := r.of_boundedStrip
  have := PowerSeriesFrobeniusLifts.hermitianDomain2 r
  have inj : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun s h => PowerSeriesFrobeniusLifts.eq_zero_of_infinitely_divisible P.2 (α := {s // r.ι s = 0}) (·.1)
    (fun s => let ⟨s', e⟩ := st s.1 (by rw [s.2]; exact dvd_zero _); ⟨1, ⟨s', primes.1.left.mul_left_eq_zero_iff.1 (by
      rw [← map_natCast r.ι, ← map_mul, ← e, s.2])⟩, by rw [mul_one]; exact e⟩) ⟨s, h⟩
  obtain ⟨y, hy⟩ := branchSelector (Ideal.quotientMap _ r.ι (span_natCast_le_comap (p := p) _)) (Ideal.quotientMap_injective' fun s h =>
    Ideal.mem_span_singleton.2 (st s (Ideal.mem_span_singleton.1 h))) ((Ideal.Quotient.mk _).comp x) fun f =>
      let ⟨s, h⟩ := (r.res.2.2.2 _).1 (gram f); ⟨Ideal.Quotient.mk _ s, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)).symm⟩
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (y (a.t i))
  obtain ⟨x₁, ⟨rfl, -⟩, -⟩ := scaleChain _ _ P.2 (Ideal.mem_span_singleton_self _) y τ hτ
  have m1 : AsympMonotone (Ideal.span {(p : r.O)}) (r.ι.comp x₁) x := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun hy f).symm
  choose w hw using fun i => Ideal.mem_span_singleton.1 (m1 (a.t i))
  choose D J hIndexJ using fun i : Fin m ⊕ Fin e.s.N × Fin e.s.N => (norm_conj_eq r).1 (Sum.elim w (fun q : _ × _ => g q.1 q.2) i) (by
    rcases i with i | q
    · exact IsAlgebraic.of_smul (y := (p : r.ι.range)) (mem_nonZeroDivisors_of_ne_zero fun z => primes.1.ne_zero
        (congrArg Subtype.val z)) ((hw i ▸ (al i).sub (isAlgebraic_algebraMap (⟨_, x₁ (a.t i), rfl⟩ : r.ι.range)) :
          IsAlgebraic r.ι.range (p * w i)))
    · exact hAlg _ _)
  obtain ⟨indexSet, iA, -, ad⟩ := recoversCoordinates_of_inputs r
  obtain ⟨j, d, hTwiceJLeD, hj⟩ : ∃ j d, 2 * j ≤ d ∧ ∀ i, r.τ.1 ^ j * Sum.elim w (fun q : _ × _ => g q.1 q.2) i ∈ r.A d :=
    ⟨∑ i, J i, 2 * ∑ i, J i + ∑ i, D i, by omega, fun i => by
      obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun i _ => (J i).zero_le) (Finset.mem_univ i))
      have := Finset.single_le_sum (fun i _ => (D i).zero_le) (Finset.mem_univ i)
      exact indexSet (show D i ≤ _ by omega) (by rw [e, pow_add, mul_assoc]; exact mul_mem (PowerSeriesFrobeniusLifts.tau_pow_mem r _ _) (hIndexJ i))⟩
  obtain ⟨u, π, hu, hπ, pd', -⟩ := ad d j hTwiceJLeD
  have := pd'.2.2.1
  have hPiMulTauPow : ∀ z : r.O, π.1 * (r.τ.1 ^ j * z) = p * z := fun z => by
    rw [hπ, mul_assoc, ← mul_assoc _ _ z, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨x₂, ⟨hLiftSpec, t2⟩, -⟩ := o.intervalProjection2 _ _ (isAdicComplete_span_of_mem pd'.2.2.2.2.1) (Ideal.mem_span_singleton.2 ⟨⟨_, PowerSeriesFrobeniusLifts.tau_pow_mem r d j⟩, Subtype.ext
    (by simpa using (hPiMulTauPow 1).symm)⟩) ((r.ι.codRestrict _ (iA d)).comp x₁) (fun i => ⟨_, iA d (x₁ (a.t i))⟩ + π * ⟨_, hj (.inl i)⟩)
    fun i => Ideal.mem_span_singleton.2 ⟨_, add_sub_cancel_left _ _⟩
  obtain rfl : (r.A d).subtype.comp x₂ = x := (o.intervalProjection2 _ _ primes.2 (Ideal.mem_span_singleton_self _) _ _ fun i => m1 _).unique
    ⟨fun f => le π _ hπ (hLiftSpec f), fun i => (congrArg Subtype.val (t2 i)).trans ((congrArg (r.ι (x₁ (a.t i)) + ·)
      ((hPiMulTauPow _).trans (hw i).symm)).trans (add_sub_cancel _ _))⟩ ⟨m1, fun _ => rfl⟩
  obtain ⟨⟨Y, t, -⟩, ty2⟩ := ty _ _ π _ x₂ pd' hLiftSpec
  have hTypeSpec := (ty2 Y t).1
  have hCompSpec : IsPrimrecBoundedIndex e.H a _ (r.ι.comp x₁) _ _ := map24 t (r.A d).subtype (le u _ hu)
  obtain ⟨G₁, hGOneSpec, -⟩ := (fb _ r.φ₁ x₁ P l').1
  have hSubtypeSpec := map_ringHom2 hTypeSpec (r.A d).subtype
  have c1 := computable_nat_mul c (commutesWithCalc_symm_inv (((fb _ _ _ primes hPrimesSpec).2 _ (map_of_comp_eq2 hGOneSpec r.ι r.scale2.2.1)).2.2 _ _ _ b hCompSpec) (bounded_det2 hSubtypeSpec))
  obtain ⟨G', hG'⟩ := ((W.fourPermutations P).level_one_of_gauge_input wn).2.1
  obtain ⟨c₀, hc⟩ := ext r _ ((Y.map (r.A d).subtype)⁻¹ * g) G₁ G' d j (fun s t => by
    rw [← inv_map (bounded_det2 hTypeSpec), mul_apply, Finset.mul_sum]
    exact sum_mem fun q _ => mul_left_comm (Y⁻¹ s q).1 _ _ ▸ mul_mem (Y⁻¹ s q).2 (hj (.inr (q, t)))) (by
      rw [c1, mul_assoc, ← Matrix.map_mul, hG']
      ext s t
      simp [mul_apply, one_apply, apply_ite r.ι, mul_comm])
  have a0 : isLatticeAutomorphism e.H ⊤ c₀ := (W.fourPermutations P).automorphism_of_map_injective r.ι inj (hc ▸ bounded_mul4 (nonsing_inv hSubtypeSpec) ⟨idealUnit, fun _ _ _ => trivial⟩)
  have c0 : Intertwining2 r.φ₁ G G₁ c₀ := Matrix.map_injective inj (by
    rw [hc] at c1
    simp only [Matrix.map_mul]
    exact c1.trans (congrArg (· * _) (Matrix.ext fun s t => DFunLike.congr_fun r.scale2.2.1 _)))
  obtain ⟨⟨f, k⟩, ⟨F, Y₁, t1, e1⟩, -⟩ := W.move o P l' (fun s h => st s (Ideal.mem_span_singleton.1 (hPrimeData.isPrime.mem_of_pow_mem p
    (Ideal.mem_span_singleton.2 (by simpa using map_dvd r.ι h))))) hGOneSpec wn (nonsing_inv a0) (commutesWithCalc_symm_inv c0 (bounded_det2 a0))
  have hPrimeBound := posDef_succ_smul_sub_of_form_le W.hp.1 W.hp.2 primes
  have t1 := map24 t1 r.ι (span_natCast_le_comap _)
  have hCongruentModP : AsympMonotone (Ideal.span {(p : r.O)}) (r.ι.comp f) ((r.A d).subtype.comp x₂) := fun s => by
    simpa only [sub_sub_sub_cancel_right] using sub_mem (m1 s) (t1.1 s)
  obtain ⟨Y', t', -⟩ := (ty _ _ _ _ _ hPrimeBound hCongruentModP).1
  obtain ⟨a1, -, -, co⟩ := (ty _ _ _ _ _ hPrimeBound t1.1).2 _ t1
  refine ⟨f, k, F, (a1.1.1.mul_right_cancel ?_ : Y' = g * k.map r.ι) ▸ t'⟩
  rw [(ty _ _ _ _ _ hPrimeBound m1).1.unique (co _ _ hCongruentModP t') hCompSpec, mul_assoc, ← Matrix.map_mul, e1, inv_map (bounded_det2 a0), ← hc, Matrix.mul_inv_rev,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det g).1 idealUnit.1), nonsing_inv_nonsing_inv _ (bounded_det2 hSubtypeSpec)]))))
end PureShimura2.LatticeModel.TriBits
