/- Reading edition
Constructs a number-field abelian model and torsion homomorphism matching a given complex
period matrix, expresses the period map on integer vectors via block matrices, and relates
normalized exponential maps to period matrices.
-/

import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints
import P.AdditionalResults.A.AbelianVarietyTorsionTheorem
import P.AdditionalResults.E.EventualTorsionInvariance
import P.AdditionalResults.O.OpenStabilizerFixesRationalTorsion
import P.AdditionalResults.R.RationalConjugateThetaCoordinates
import P.AdditionalResults.F.FiniteSupportOfGeometricPoints
import P.AdditionalResults.E.ExistenceOfComplexUniformization

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M L : ComplexSubfield} [NumberField K] [NumberField M] [NumberField L] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ}
  {ε : ℚ → AlgNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RatCharSpace n →ₗ[ℚ] RatCharSpace (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem exists_ab_presentation_eq_period {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ KernelTestBounds A e} (t : ExplicitRepresentation A Ω j)
    (hε : ∀ t, e (ε t) = ex t) : ∃ (M : ComplexSubfield) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _),
      TorsionUniformization A X π ∧ X.Ω = Ω ∧ ∀ a, CoordinateFamily.map A e rfl (π a) = j (withTensor a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := Hypotheses.CoordinateFamily.map A (i := algebraMap K AlgNumbers) e rfl
  have inj : Function.Injective io := Hypotheses.map_injective_of_field A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : KernelTestBounds A e} (q : n • y = 0) : ∃ P, io P = y :=
    Hypotheses.exists_geometric_torsion_lift (Hypotheses.torsion_card_of_geometric_torsion geometric_divisibility_and_torsion) rfl z q
  have tor : ∀ {n} {a : RatCharSpace (Fin g)}, n • a ∈ intLattice _ → (m * n) • j (withTensor a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (nsmul_cast_mem_lattice_iff.2 ha)
  choose π₀ hπ using fun a : RatCharSpace (Fin g) => show ∃ y, io y = j (rationalToRealAddHom g a) by
    obtain ⟨n, n0, hn⟩ := RationalLattice.exists_int_matrix_multiple a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A := AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (withTensor a) := hπ
  have fx (σ : AbelianVarietyArithmetic.Invariant2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : AbelianVarietyArithmetic.Invariant2 (e '' K) →* Module.End ℤ (KernelTestBounds A e) :=
    { toFun σ := (conjugateMap A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => Hypotheses.CoordinateFamily.ext (by
        change Hypotheses.specMap2 (RingHom.id ℂ) ≫ P.schemeHom = _
        simp [Hypotheses.specMap2])
      map_mul' σ τ := LinearMap.ext fun P => Hypotheses.CoordinateFamily.ext (by
        change Hypotheses.specMap2 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemeHom =
          Hypotheses.specMap2 (σ.1 : ℂ →+* ℂ) ≫ Hypotheses.specMap2 (τ.1 : ℂ →+* ℂ) ≫ P.schemeHom
        simp [Hypotheses.specMap2]) }
  have hGaloisAct2 (σ : AbelianVarietyArithmetic.Invariant2 (e '' K)) (ν : absoluteGaloisGroup K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := Hypotheses.CoordinateFamily.ext (by
    change Hypotheses.specMap2 (σ.1 : ℂ →+* ℂ) ≫ Hypotheses.specMap2 e ≫ _ =
      Hypotheses.specMap2 e ≫ Hypotheses.specMap2 (ν.1 : AlgNumbers →+* AlgNumbers) ≫ _
    rw [← Category.assoc, ← Category.assoc, Hypotheses.PointMorphisms.specMap_comp, Hypotheses.PointMorphisms.specMap_comp]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, hEstimate, lc, hΦ⟩ := J.GaloisUniformization.exists_arithmetic_theta_model (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.jet_block_map_eq_top _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := Hypotheses.exists_finite_support_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_restriction_to_algebraic e (fx σ)
      rw [hGaloisAct2 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.conjugate_compatible (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((hEstimate.ex r).trans (hε r).symm)
  have hGaloisAct (γ : absoluteGaloisGroup M) (σ : absoluteGaloisGroup K) (q : σ.1 = γ.1) (a a' : RatCharSpace (Fin g)) (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := extend_field_aut_to_complex e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, hGaloisAct2 _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := eventual_prime_to_p_invariance K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, J.absolute_value_of_two_power_inertia hEstimate c0 lc ⟨max m' (max m 2), ?_⟩, hEstimate⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, hGaloisAct, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, hIotaCond⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine hGaloisAct γ (upper_companion le γ) rfl a a (Hypotheses.CoordinateFamily.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ hIotaCond (π a).hom ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg Hypotheses.CoordinateFamily.hom (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact cast_mem_lattice_iff.1 (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, hNNeZero7, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.jet_block_map_eq_top (io y)
    obtain ⟨a, rfl⟩ := exists_rational_of_nsmul_mem_lattice hNNeZero7.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem period_map_int_eq_fromCols_mulVec (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    remaining_condition Ω (localShiftPoint (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j => (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, Transcendence.K.remaining_condition]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem period_data_of_normalized_exp {σ : K →+* ℂ} {U} {t : Fin g → _} {u : _ →+ CoordinateFamily A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : Hypotheses.dim A = g) (x : IsNormalizedExponential (U := U) t u) (s : CellAssignment Ω) (hNNeZero7 : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : ComplexSubfield) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), TorsionUniformization A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K AlgNumbers) = σ ∧ ∀ a ∈ Torsion5.intLattice _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : AlgNumbers →+* ℂ, e.comp (algebraMap K AlgNumbers) = σ := by
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : AlgNumbers →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : AlgNumbers →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => mem_range_of_is_algebraic e (x := ex t)
    (let _ := e.toAlgebra; (PiIExponential.isAlgebraic_ex_rat t).tower_top AlgNumbers)
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  let j : V (Fin g) →+ KernelTestBounds A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ remaining_condition Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ standardLattice2 g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := mem_lattice_iff_eq_integral_shift.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← period_map_int_eq_fromCols_mulVec]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := exists_ab_presentation_eq_period (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← period_map_int_eq_fromCols_mulVec, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, hNNeZero7, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => Hypotheses.map_injective_of_field A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (cast_mem_lattice_iff.2 z)]

end diagonalEqualizer.stepFiber

end
