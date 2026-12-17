/- Reading edition
Collects lemmas for descending polynomial solutions, including cardinality bounds,
preserved boundedness under Ackermann levels, identity transfer across equivalent points,
and height witnesses in number fields.
-/

import P.SpecialPoints.Q.QuantitativeReductionStatementShapes
import P.SpecialPoints.A.AckermannIterateAndEquivalence
import P.SpecialPoints.P.PolynomialMapBoundsAndPredicateTransfer
import P.PureShimura.M.MatrixPowersAndConductorBounds
import P.PureShimura.S.SmallHeightSolutionsInSmallFields
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction.PolynomialValueDescent
open MvPolynomial PureShimura2 PureShimura2.LatticeModel PureShimura2.TangentSymplecticCorrespondence AlgebraicHeight NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem lexKey_card_le (h : Fintype.card σ ≤ R) : lexKey ℂ (σ → ℂ) ≤ R := (Fintype.card_congr (Equiv.prodPUnit σ)).trans_le h
theorem bounded_A_level (b : ScaleAtLeast65536 R) (k : ℕ) : ScaleAtLeast65536 (A k R) := b.trans (le_ack_iterate2 k R)
theorem algebraic_over_coords_mono3 {x : σ → ℂ} {z : τ → ℂ} (h : firstRadius ℂ R x z) (l : R ≤ R') : firstRadius ℂ R' x z := fun j => (h j).imp fun _ k => ⟨permutation_expansion_mono k.1 l, k.2⟩
theorem polynomial_bound_map_of_coeff_bound {K : Type} [CommRing K] [Algebra K ℂ] {P : MvPolynomial σ K} (d : P.totalDegree ≤ R)
    (h : ∀ m, flagWeightsSatisfy R (algebraMap K ℂ (P.coeff m))) : productCoeff R (map (algebraMap K ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ P)).trans d, fun m => by rw [coeff_map]; exact h m⟩
theorem eval_eq_transfer_of_equiv {a a' : (σ → ℂ) × (τ → ℂ)} {w w'} (e : Eqv complexEquality R w a w' a') {P Q : MvPolynomial (σ ⊕ τ) ℂ} (p : productCoeff R P) (q : productCoeff R Q)
    (h : eval (Sum.elim a.1 a.2) P = eval (Sum.elim a.1 a.2) Q) : eval (Sum.elim a'.1 a'.2) P = eval (Sum.elim a'.1 a'.2) Q := by
  let f : σ ⊕ τ → FiniteCoords.ι ℂ ((σ → ℂ) × (τ → ℂ)) := Sum.map (·, ()) (·, ())
  have i : Function.Injective f := (Prod.mk_left_injective ()).sumMap (Prod.mk_left_injective ())
  have k : ∀ (a : (σ → ℂ) × (τ → ℂ)) P, ev a (rename f P) = eval (Sum.elim a.1 a.2) P := fun a P =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  have := (e _ _ (boundedPoly_rename i p) (boundedPoly_rename i q)).1
  rw [k, k, k, k] at this
  exact this h
theorem exists_field_height_witness (k : IntermediateField ℚ ℂ) (f : FiniteDimensional ℚ k) {x : σ → ℂ} (h : ∀ i, x i ∈ k) : ∃ η, diagonalEqualizer k η x := by
  classical
  have : Algebra.IsAlgebraic ℤ k := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨s, s0, hs⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image fun i => (⟨x i, h i⟩ : k))
  have a : ∀ i : Option σ, IsIntegral ℤ (s * i.elim 1 x) := by
    rintro (_ | i)
    · simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := s)
    · simpa using map_isIntegral_int (algebraMap k ℂ) (hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨η, hη⟩ := ((Set.finite_iUnion fun i : Option σ => (minpoly ℤ (s * i.elim 1 x : ℂ)).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨|η|, f, abs_nonneg _, s, Int.cast_ne_zero.2 s0, fun i => ⟨mul_mem (intCast_mem _ s) (by cases i; exacts [one_mem _, h _]), a i,
    fun t => (hη ⟨_, Set.mem_iUnion.2 ⟨i, (minpoly.monic (a i)).mem_rootSet.2 ?_⟩, rfl⟩).trans (by
      linarith [le_abs_self η, Real.add_one_le_exp |η|])⟩⟩
  exact (Polynomial.aeval_algHom_apply t.toRingHom.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])
theorem mem_and_height_of_witness {k η} {z : τ → ℂ} (h : diagonalEqualizer k η z) (j : τ) : z j ∈ k ∧ HasBoundedDenominator2 η (z j) := by
  obtain ⟨-, -, s, a, b⟩ := h
  have c := b none
  rw [Option.elim_none, mul_one] at c
  exact ⟨inv_mul_cancel_left₀ a (z j) ▸ mul_mem (inv_mem c.1) (b (some j)).1, s, a, c.2, (b (some j)).2⟩

theorem presentedSubmodule (hComplexFibers : K.complexFiberWitnesses) (hg : K.boundedFieldExtensionStatement) (reindexRat : BoundedDescendedSections) : BoundedSolutions := fun κ κ' _ _ R 𝓡 b n n' p x k X f hX h ⟨z, hz⟩ => by
  obtain ⟨z, hTraceBounds, hTopGram⟩ := (hComplexFibers (κ → ℂ) (κ' → ℂ) R b (lexKey_card_le n) (lexKey_card_le n') (fun _ a => ∀ f ∈ 𝓡, aeval (Sum.elim a.1 a.2) f = 0)
    (fun _ a _ a' e h f m => by
      simpa only [eval_map, eval_C, aeval_def] using eval_eq_transfer_of_equiv e (polynomial_bound_map_of_coeff_bound (p f m).1 fun μ => K.P.height_bound_map _ ((p f m).2 μ))
        (boundedPoly_C (bounded_zero3 (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero b))) (by simpa only [eval_map, eval_C, aeval_def] using h f m)) () x z hz).1
  obtain ⟨η, hη⟩ := exists_field_height_witness k f fun i => (h i).1
  obtain ⟨k', k1_2, k2, hLower8⟩ := hg _ _ _ x z k η (bounded_A_level b 2) (n.trans (le_ack_iterate2 _ _)) (n'.trans (le_ack_iterate2 _ _)) hη hTopGram
  have := reindexRat _ _ _ x z X (bounded_A_level b 2) (n.trans (le_ack_iterate2 _ _)) hX (fun i => (h i).2) hTopGram
  rw [A_comp_eq_add] at k2 this
  exact ⟨z, k', k1_2, hLower8.1, k2, fun i => ⟨(mem_and_height_of_witness hLower8 i).1, this i⟩, hTraceBounds⟩

theorem eval2 {D : Datum2} {C : D.ThetaFamilyData} {s K N} (g : normProduct.GlobalChartModel C s K N) [FiniteDimensional ℚ K] (p : Fin (C.r 3) → ℂ) :
    {x : g.R →+* ℂ | x ∘ g.f = p}.Finite := by
  have : NumberField K := {}
  have : Finite (𝓞 K →+* ℂ) := .of_injective _ RingHom.toIntAlgHom_injective
  refine (Set.finite_iUnion fun ι : 𝓞 K →+* ℂ => (?_ : {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}.Finite)).subset
    fun x m => Set.mem_iUnion.2 ⟨_, rfl, m⟩
  obtain e | ⟨x₀, a, b⟩ := Set.eq_empty_or_nonempty {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}
  · exact Set.finite_empty.subset e.le
  obtain ⟨u, u1, hEta⟩ := g.eta
  refine (Db.fin _ hEta x₀).subset fun x m => ?_
  have l : Set.range g.o ∪ Set.range g.f ⊆ x.eqLocus x₀ := Set.union_subset (Set.range_subset_iff.2
    (DFunLike.congr_fun (m.1.trans a.symm))) (Set.range_subset_iff.2 (congrFun (m.2.trans b.symm)))
  exact Subring.closure_le (t := x.eqLocus x₀).2 (Set.insert_subset ((map_units_inv x u).trans
    ((congrArg _ (Subring.closure_le.2 l u1)).trans (map_units_inv x₀ u).symm)) l)

def FrameworkConditions (P : σ → MvPolynomial τ ℤ) (a : σ → ℂ) (b : τ → ℂ) : Prop := a = fun l => aeval b (P l)
theorem invariant_polynomial_graph (b : ScaleAtLeast65536 R) {S : (τ → ℂ) → Prop} (d : coeffBound2 R S) {P : σ → MvPolynomial τ ℤ} (p : ∀ l, SizeAtMost2 R (P l)) :
    coeffBound2 R fun a : (σ → ℂ) × (τ → ℂ) => S a.2 ∧ FrameworkConditions P a.1 a.2 := fun _ a _ a' e h => ⟨d _ _ _ _ (eqv_snd e) h.1, funext fun l => by
  have k : ∀ a : (σ → ℂ) × (τ → ℂ), eval (Sum.elim a.1 a.2) (rename Sum.inr (map (algebraMap ℤ ℂ) (P l))) = aeval a.2 (P l) := fun a => by
    rw [eval_rename, eval_map]; rfl
  have := eval_eq_transfer_of_equiv e (poly_bound_X (K.P.eq_zero_of_zsmul_eq_zero b) (.inl l)) (boundedPoly_rename Sum.inr_injective (polynomial_bound_map_of_coeff_bound (p l).1 fun μ => of_int_cast_abs_le ((p l).2 μ) (K.P.eq_zero_of_zsmul_eq_zero b)))
  rw [eval_X, eval_X, k, k] at this
  exact this (congrFun h.2 l)⟩

theorem exists_bounded_nontrivial_vanishing_poly (x : σ → ℂ) {ζ : ℂ} (h : flagWeightsSatisfy R ζ) : ∃ P : MvPolynomial (FiniteCoords.ι ℂ ((σ → ℂ) × ℂ)) ℂ, productCoeff R P ∧ ev (x, ζ) P = 0 ∧ ∃ t : ℂ, ev (x, t) P ≠ 0 := by
  classical
  have o := one_le_of_bounded h
  obtain ⟨p, p0, p1, p2, hpProp⟩ := h
  let y : FiniteCoords.ι ℂ ((σ → ℂ) × ℂ) := Sum.inr ()
  have k : ∀ t : ℂ, ev (x, t) (∑ i ∈ Finset.range (R + 1), monomial (Finsupp.single y i) (p.coeff i : ℂ)) = Polynomial.aeval t p := fun t => by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le p1), ev, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eval_monomial, zsmul_eq_mul]; exact congrArg _ (Finsupp.prod_single_index (h := fun n e => FiniteCoords.e (x, t) n ^ e) (pow_zero _))
  refine ⟨_, ⟨totalDegree_finsetSum_le fun i m => (totalDegree_monomial_le _ _).trans (by simpa [Nat.lt_succ_iff] using m), fun m => ?_⟩,
    (k ζ).trans hpProp, not_forall.1 fun z => p0 (Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective (Polynomial.funext fun t => ?_))⟩
  · rw [coeff_sum, Finset.sum_eq_ite (m y) fun i _ n => by
      rw [coeff_monomial, if_neg fun e => n (by rw [← e, Finsupp.single_eq_same])], coeff_monomial]
    split_ifs
    exacts [of_int_cast_abs_le (p2 _) o, bounded_zero3 o, bounded_zero3 o]
  · rw [Polynomial.eval_map_algebraMap, ← k, z]; simp

theorem gen (hg : K.boundedFieldExtensionStatement) (pt : DomainPointsHaveHermitianLifts) : PrimeToPTorsionGeneration := fun D C s K N g R fd b r hr ζ ⟨n, υ, _, z, _, _, e, _⟩ a => by
  have nR : n ≤ R := by simpa using z.1
  refine ⟨n, nR, υ, fun S h a => Subring.closure_le.2 (Set.range_subset_iff.2 h) (z.2.1.ge trivial), fun x y E k η o i ⟨hsMem, t, t0, hs⟩ => ?_⟩
  obtain ⟨m, -, f, -⟩ := g.fr x y E o
  obtain ⟨k', k1_2, k2, hLower8⟩ := hg _ _ (A 4 R) (x ∘ g.f) (fun i : Option _ => i.elim ζ (x ∘ υ)) k η (bounded_A_level b 4) (by simpa using r.trans (le_ack_iterate2 4 R))
    (by simpa using (nR.trans_lt (lt_ack_right 6 R)).trans_le (monotone_A (by omega : 1 ≤ 4) R)) ⟨i.2.1, hsMem, t * C.θ 3 y g.i,
    mul_ne_zero t0 fun e => (C.base 3 three_pos dvd_rfl).1.model.ne y m (funext fun j => by rw [← f, e, mul_zero]; rfl),
    Option.forall.2 ⟨by simpa using hs _, fun j => by
      rw [show t * C.θ 3 y g.i * (some j).elim 1 (x ∘ g.f) = t * C.θ 3 y j from (mul_assoc _ _ _).trans
        (congrArg _ ((mul_comm _ _).trans (f j)))]
      exact hs j⟩⟩ (by
      rintro ⟨_ | j, _⟩
      exacts [exists_bounded_nontrivial_vanishing_poly _ (alg_bound_mono a (le_ack_iterate2 4 R)), pt D C s K N g R fd b r hr n υ z e x (j, ())])
  rw [A_comp_eq_add] at k2 hLower8
  exact ⟨k', k1_2, hLower8.1, k2, mem_and_height_of_witness hLower8⟩
end PureShimuraBounds2.QuantitativeReduction.PolynomialValueDescent
