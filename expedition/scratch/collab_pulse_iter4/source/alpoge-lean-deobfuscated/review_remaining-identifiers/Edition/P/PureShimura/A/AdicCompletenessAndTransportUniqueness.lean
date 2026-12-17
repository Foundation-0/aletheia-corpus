/- Reading edition
Shows adic completeness passes to principal ideals inside a complete ideal, descends
automorphism conditions along injective maps, and proves existence and uniqueness of
transports compatible with exponential normal forms.
-/

import P.PureShimura.A.AugmentationIdealAndChartAxioms
import P.PureShimura.F.FrobeniusIterateDivisibility
import P.PureShimura.L.LevelSubringsOfLocalCoordinateRing

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix
open Transfer4 (WeightedLieData)
variable {n l p m N : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : LocalAlgebraicChart n m R} {I : Ideal A} {π : A} {x x₁ x₂ : R →+* A} {g Γ Y₁ Y₂ : SquareMatrix n A}

abbrev LocalPredicate := ∀ {p : ℕ}, Loc p → Prop
theorem of_imp3 {P Q : LocalPredicate} (a : ForAllPrimes fun e _ => P e) (b : ForAllPrimes fun e _ => P e → Q e) : ForAllPrimes fun e _ => Q e := fun s =>
  let ⟨c, h, u⟩ := a s
  let ⟨c', _, v⟩ := b s
  ⟨c + c', by omega, fun p e t l => v p e t (by omega) (u p e t (by omega))⟩
theorem of_forall_lattice {Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → Prop} (h : ForAllLargePrimes fun p _ _ H μ Λ _ => Q p H μ Λ) {P : LocalPredicate}
    (k : ∀ p (e : Loc p), (∀ Λ, Q p e.H e.μ Λ) → P e) : ForAllPrimes fun e _ => P e := fun s =>
  (h _ _ s.H s.hH.1).imp fun c u => ⟨u.1, fun p e t l => k p e fun Λ => by
    subst t
    exact u.2 Λ p _ e.v.hp.1 l fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega⟩
theorem branchSelector (j : A →+* B) (i : Function.Injective j) (y : R →+* B) (h : ∀ f, ∃ s, j s = y f) : ∃ x, j.comp x = y := by
  choose s hs using h
  exact ⟨⟨⟨⟨s, i (by simp [hs])⟩, fun _ _ => i (by simp [hs])⟩, i (by simp [hs]), fun _ _ => i (by simp [hs])⟩, RingHom.ext hs⟩
theorem isAdicComplete_span_of_mem [IsAdicComplete I A] (h : π ∈ I) : IsAdicComplete (Ideal.span {π}) A := by
  have h1 : IsHausdorff (Ideal.span {π}) A := ⟨fun b c => PureShimura2.IsPrimrecBoundedIndex.eq_zero_of_mem_all_pow (I := I) fun k => by
    obtain ⟨w, e⟩ := (PowerSeriesFrobeniusLifts.smodEq_span_pow_iff_dvd k _ _).1 (c k)
    exact sub_zero b ▸ e ▸ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h k)⟩
  have h2 : IsPrecomplete (Ideal.span {π}) A := ⟨fun f c => by
    choose w hw using fun k => (PowerSeriesFrobeniusLifts.smodEq_span_pow_iff_dvd k _ _).1 (c k.le_succ)
    obtain ⟨v, e, -⟩ := perm_apply_eq_of_fixes_torsion I (fun v k => w k + π * v (k + 1)) fun k v v' e i => by
      rw [add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact Ideal.mul_mem_mul h (e _)
    refine ⟨f 0 - v 0, fun k => (PowerSeriesFrobeniusLifts.smodEq_span_pow_iff_dvd k _ _).2 ⟨v k, ?_⟩⟩
    induction k with
    | zero => simp
    | succ k ih => linear_combination ih - hw k - π ^ k * congrFun e k⟩
  exact ⟨⟩
theorem TaggedIndex.automorphism_of_map_injective (E : TaggedIndex H μ A) (τ : A →+* B) (i : Function.Injective τ) (h : isLatticeAutomorphism H Λ (g.map τ)) : isLatticeAutomorphism H Λ g := by
  have k : gᵀ * killingMatrix2 H.L A * g = killingMatrix2 H.L A := Matrix.map_injective i (by
    simp only [Matrix.map_mul, killingMatrix_map2]; exact L.harm.killingMatrix2 h.1.2 (mul_nonsing_inv _ (bounded_det2 h)))
  refine ⟨⟨isUnit_of_mul_isUnit_right (k.symm ▸ (isUnit_iff_isUnit_det _).2 E.k), fun v => Matrix.map_injective i ?_⟩,
    fun u v c => h.2 u v fun z => c (i (z.trans (map_zero τ).symm))⟩
  simp only [Matrix.map_mul, ← ad_map_ringHom, ← map_mulVec_comp3]
  exact h.1.2 _
namespace AutomorphyHypothesis
variable (W : AutomorphyHypothesis p H μ Λ) (o : a.withinBounds p H μ Λ) (d : isChartPlace p I π) (u : IsRegular Γ.det)
include W o d u
theorem transport_normal_form_unique (m₁ : AsympMonotone (Ideal.span {π}) x x₁) (t₁ : IsPrimrecBoundedIndex H a I x x₁ Y₁) (f₁ : isWeightTriangular H μ (Y₁ * Γ)) (m₂ : AsympMonotone (Ideal.span {π}) x x₂)
    (t₂ : IsPrimrecBoundedIndex H a I x x₂ Y₂) (f₂ : isWeightTriangular H μ (Y₂ * Γ)) : x₁ = x₂ ∧ Y₁ = Y₂ := by
  obtain ⟨a₁, c, -⟩ := ((W.ch _ _ a o).1 A I π x _ d m₁).2 _ t₁
  have a₂ := bounded_det2 (((W.ch _ _ a o).1 A I π x _ d m₂).2 _ t₂).1
  exact Prod.ext_iff.1 ((W.exists_unique_weight_triangular_pair o d x a₁ fun i j h => by
    simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) h.ne), Ideal.mem_span_singleton] using c i j).unique (y₁ := (x₁, Y₁))
      (y₂ := (x₂, Y₂)) ⟨m₁, t₁, (mul_nonsing_inv _ (bounded_det2 a₁)).symm ▸ isWeightTriangular_iff_subFamily.2 (diagonal_weightSupported (nonnegDotSubmonoid μ).zero_mem _)⟩ ⟨m₂, t₂,
        weightLowerTriangular_of_mul_right f₂ (det_mul Y₂ Γ ▸ a₂.isRegular.mul u) (by rwa [mul_assoc, nonsing_inv_mul_cancel_left _ _ a₂])⟩)
omit u in
theorem exists_transport_of_exp_normal_form (x : R →+* A) {Z : Vec2 n A} (z : ActiveKeysBounded H μ Λ Z) (f : isWeightTriangular H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, AsympMonotone (Ideal.span {π}) x x' ∧ IsPrimrecBoundedIndex H a I x x' Y ∧ isWeightTriangular H μ (Y * Γ) := by
  have E := W.hRelation3 A I d.2.2.1 d.2.2.2.1
  have z' := IsIrreducibleClosed.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π
  obtain ⟨x', ⟨m1, Y, t, y⟩, -⟩ := (W.ch _ _ a o).2.2 A I π x d _ (IsIrreducibleClosed.neg2 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z)
  refine ⟨x', Y, m1, t, ?_⟩
  have := isWeightTriangular_mul y f
  rwa [mul_assoc, ← mul_assoc (ex H _), smul_neg, E.ex_neg_mul_ex z', one_mul] at this
end AutomorphyHypothesis

theorem norm_exp_div_two_mul (ty : UniqueFrobeniusLift) (fb : factorization3) (hgZero2 : HasInvariantPlacementSize) (hOrderAux : PowerSeriesLiftProperties) (recoversCoordinates_of_inputs : StripFiltrationProperties) (norm_conj_eq : StripAlgebraicBoundedness) (ext : ResiduePowerLifting) : AlgebraicChartLiftExists :=
  of_imp3 recoversCoordinates_of_inputs (of_imp3 norm_conj_eq (of_imp3 ext (of_forall_lattice (extendedGroupLaw ty fb hgZero2) fun p e W ext norm_conj_eq recoversCoordinates_of_inputs r m R _ a x G₂ G g o scaleChain gram al hAlg idealUnit wn b c => by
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
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det g).1 idealUnit.1), nonsing_inv_nonsing_inv _ (bounded_det2 hSubtypeSpec)])))

end PureShimura2.LatticeModel.TriBits
