/- Reading edition
Constructs coefficientwise derivations, prime localizations, and evaluation maximal ideals
of the coordinate subalgebra, proving local-to-global membership and divisibility
relations for kernel local units.
-/

module

public import P.Consequences.C.CoordinateAlgebraEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
namespace CoordinateSubalgebraLocalRings

open Polynomial BasisCoordinateAlgebra IntegralBasisEvaluation

section Deriv

variable {k L : Type} [Field k] [Field L] [Algebra k L] (δ : Derivation k L L)

def derivCoeffs (q : L[X]) : L[X] := ∑ n ∈ Finset.range (q.natDegree + 1), monomial n (δ (q.coeff n))

theorem coeff_derivCoeffs (q : L[X]) (n : ℕ) : (derivCoeffs δ q).coeff n = δ (q.coeff n) := by
  rw [derivCoeffs, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun hn => by
    rw [if_pos rfl, coeff_eq_zero_of_natDegree_lt (by simp at hn; omega), map_zero])]
  exact if_pos rfl

theorem natDegree_derivCoeffs_le (q : L[X]) : (derivCoeffs δ q).natDegree ≤ q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [coeff_derivCoeffs, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem derivation_aeval_of_apply_eq_zero {E : Type} [Field E] [Algebra k E] [Algebra L E] (D : Derivation k E E)
    (hD : ∀ c, D (algebraMap L E c) = algebraMap L E (δ c)) (u : E) (hu : D u = 0) (q : L[X]) :
    D (aeval u q) = aeval u (derivCoeffs δ q) := by
  rw [aeval_eq_sum_range, derivCoeffs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [aeval_monomial, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, hu, hD]
  simp [mul_comm]

end Deriv

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P)

theorem partial_derivation_aeval_coord (j : 𝓑.Index2 ⊕ ι) (q : P.L[X]) :
    Y.pd j (aeval (Y.y 𝓑.t) q) = aeval (Y.y 𝓑.t) (derivCoeffs (P.pd j) q) :=
  derivation_aeval_of_apply_eq_zero (P.pd j) (Y.pd j) (Y.pd_algebraMap j) _ (Y.hPdYZero j _) q

theorem pd_eval_basis_poly (j : 𝓑.Index2 ⊕ ι) (a : Fin (𝓑.m + 1) → P.L[X]) :
    Y.pd j (weightedGeneratorSum 𝓑 Y.y a) = weightedGeneratorSum 𝓑 Y.y (fun l => derivCoeffs (P.pd j) (a l)) := by
  simp only [weightedGeneratorSum, map_sum, Derivation.leibniz, Y.hPdYZero, partial_derivation_aeval_coord, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [mul_zero, zero_add, mul_comm]

theorem partial_derivation_mem_coordinate_ring (j : 𝓑.Index2 ⊕ ι) {f : Y.E} (hf : f ∈ coordinateSubalgebra Y) : Y.pd j f ∈ coordinateSubalgebra Y := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨_, (pd_eval_basis_poly Y j a).symm⟩

def localRing2 (𝔭 : Ideal (coordinateSubalgebra Y)) (hPrime : 𝔭.IsPrime) : Subalgebra P.L Y.E where
  carrier := {f | ∃ s : coordinateSubalgebra Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ coordinateSubalgebra Y}
  mul_mem' := by
    rintro f g ⟨s, hs, hOneMul2⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', hPrime.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : coordinateSubalgebra Y) : Y.E) * (f * g) = (s * f) * (s' * g) := by push_cast; ring
    rw [e]
    exact mul_mem hOneMul2 hsg
  add_mem' := by
    rintro f g ⟨s, hs, hOneMul2⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', hPrime.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : coordinateSubalgebra Y) : Y.E) * (f + g) = s' * (s * f) + s * (s' * g) := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem s'.2 hOneMul2) (mul_mem s.2 hsg)
  algebraMap_mem' c := ⟨1, (Ideal.ne_top_iff_one _).1 hPrime.ne_top, by
    simp⟩

theorem mem_local_ring_iff_exists_denominator {𝔭 : Ideal (coordinateSubalgebra Y)} {hPrime : 𝔭.IsPrime} {f : Y.E} :
    f ∈ localRing2 Y 𝔭 hPrime ↔ ∃ s : coordinateSubalgebra Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ coordinateSubalgebra Y := Iff.rfl

theorem mem_local_ring_of_mem {𝔭 : Ideal (coordinateSubalgebra Y)} (hPrime : 𝔭.IsPrime) {f : Y.E} (hf : f ∈ coordinateSubalgebra Y) :
    f ∈ localRing2 Y 𝔭 hPrime :=
  ⟨1, (Ideal.ne_top_iff_one _).1 hPrime.ne_top, by simpa using hf⟩

theorem pd_mem_local_ring (j : 𝓑.Index2 ⊕ ι) {𝔭 : Ideal (coordinateSubalgebra Y)} (hPrime : 𝔭.IsPrime) {f : Y.E}
    (hf : f ∈ localRing2 Y 𝔭 hPrime) : Y.pd j f ∈ localRing2 Y 𝔭 hPrime := by
  obtain ⟨s, hs, hOneMul2⟩ := hf
  refine ⟨s * s, hPrime.mul_notMem hs hs, ?_⟩
  have e : ((s * s : coordinateSubalgebra Y) : Y.E) * Y.pd j f =
      s * Y.pd j (s * f) - Y.pd j (s : Y.E) * (s * f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; push_cast; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (partial_derivation_mem_coordinate_ring Y j hOneMul2)) (mul_mem (partial_derivation_mem_coordinate_ring Y j s.2) hOneMul2)

theorem mem_of_mem_all_local_rings {f : Y.E}
    (h : ∀ (𝔪 : Ideal (coordinateSubalgebra Y)) (hMax14 : 𝔪.IsMaximal), f ∈ localRing2 Y 𝔪 hMax14.isPrime) : f ∈ coordinateSubalgebra Y := by
  let I : Ideal (coordinateSubalgebra Y) :=
    { carrier := {s | (s : Y.E) * f ∈ coordinateSubalgebra Y}
      add_mem' := fun {a b} ha hb => by
        change ((a + b : coordinateSubalgebra Y) : Y.E) * f ∈ coordinateSubalgebra Y
        push_cast; rw [add_mul]; exact add_mem ha hb
      zero_mem' := by change ((0 : coordinateSubalgebra Y) : Y.E) * f ∈ coordinateSubalgebra Y; simp
      smul_mem' := fun c {a} ha => by
        change ((c * a : coordinateSubalgebra Y) : Y.E) * f ∈ coordinateSubalgebra Y
        push_cast; rw [mul_assoc]; exact mul_mem c.2 ha }
  by_cases hI : I = ⊤
  · have : (1 : coordinateSubalgebra Y) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using this
  · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨s, hs, hOneMul2⟩ := h M hM
    exact absurd (hIM hOneMul2) hs

theorem copy_eval_t_ne_of_ne {p q : 𝓑.Index2 ⊕ ι} (h : p ≠ q) : P.x p 𝓑.t ≠ P.x q 𝓑.t := by
  intro he
  have h1 : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s u hUProp
    by_cases hu : u = 0
    · subst hu
      simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at hUProp
      exact ⟨hUProp, rfl⟩
    · refine absurd ?_ 𝓑.transcendental
      have : 𝓑.t = algebraMap k K (-(s / u)) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hUProp
        rw [map_neg, map_div₀, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ ((_root_.map_ne_zero _).2 hu),
          mul_comm, hUProp, zero_div]
      rw [this]
      exact isAlgebraic_algebraMap _
  have hli := P.independent p 2 _ h1
  have hmem : P.x p 𝓑.t ∈ P.sub2 ({p}ᶜ : Set (𝓑.Index2 ⊕ ι)) := he ▸
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion (Set.mem_compl_singleton_iff.2 (Ne.symm h)) ⟨_, rfl⟩)
  have hc : (P.x p ∘ ![(1 : K), 𝓑.t]) = ![P.x p 1, P.x p 𝓑.t] := by
    ext i; fin_cases i <;> rfl
  rw [hc, LinearIndependent.pair_iff] at hli
  have := (hli ⟨_, hmem⟩ (-1) (by
    change P.x p 𝓑.t * P.x p 1 + (-1 : P.L) * P.x p 𝓑.t = 0
    rw [map_one]; ring)).2
  exact absurd (congrArg Subtype.val this) (by simp)

theorem param_value_eq_aeval (p : 𝓑.Index2 ⊕ ι) : Y.chartDisplacement p = aeval (Y.y 𝓑.t) (X - C (P.x p 𝓑.t)) := by
  simp [IndependentDifferentialExtension.chartDisplacement]

theorem paramValue_mem_coord_subalgebra (p : 𝓑.Index2 ⊕ ι) : Y.chartDisplacement p ∈ coordinateSubalgebra Y := param_value_eq_aeval Y p ▸ aeval_mem Y _

theorem eval_paramValue (p q : 𝓑.Index2 ⊕ ι) : coordinateEvaluation Y q ⟨_, paramValue_mem_coord_subalgebra Y p⟩ = P.x q 𝓑.t - P.x p 𝓑.t := by
  have e : (⟨Y.chartDisplacement p, paramValue_mem_coord_subalgebra Y p⟩ : coordinateSubalgebra Y) = ⟨_, aeval_mem Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (param_value_eq_aeval Y p)
  rw [e, coordinateEvaluation, evalPolynomialOverMv_poly]
  simp

def evalIdeal (p : 𝓑.Index2 ⊕ ι) : Ideal (coordinateSubalgebra Y) := RingHom.ker (coordinateEvaluation Y p)

theorem evalIdeal_isMaximal (p : 𝓑.Index2 ⊕ ι) : (evalIdeal Y p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap P.L _ c, by simp⟩

theorem mem_evalIdeal_iff {p : 𝓑.Index2 ⊕ ι} {b : coordinateSubalgebra Y} : b ∈ evalIdeal Y p ↔ coordinateEvaluation Y p b = 0 :=
  RingHom.mem_ker

theorem evalIdeal_injective : Function.Injective (evalIdeal Y) := by
  intro p q hpq
  by_contra h
  have hp : (⟨_, paramValue_mem_coord_subalgebra Y p⟩ : coordinateSubalgebra Y) ∈ evalIdeal Y p := by
    rw [mem_evalIdeal_iff, eval_paramValue, sub_self]
  rw [hpq, mem_evalIdeal_iff, eval_paramValue, sub_eq_zero] at hp
  exact copy_eval_t_ne_of_ne (Ne.symm h) hp

theorem eval_basis_poly_mul_left {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A]
    (φ : K →ₐ[k] A) (r : P.L[X]) (a : Fin (𝓑.m + 1) → P.L[X]) :
    weightedGeneratorSum 𝓑 φ (fun l => r * a l) = aeval (φ 𝓑.t) r * weightedGeneratorSum 𝓑 φ a := by
  simp [weightedGeneratorSum, Finset.mul_sum, mul_assoc]

def localUnitPolynomial (p : 𝓑.Index2 ⊕ ι) : Y.E := weightedGeneratorSum 𝓑 Y.y (fun l => C (P.x p (𝓑.dual l)))

theorem localUnit_mem_coord_subalgebra (p : 𝓑.Index2 ⊕ ι) : localUnitPolynomial Y p ∈ coordinateSubalgebra Y := ⟨_, rfl⟩

theorem kernel_eq_local_unit_div_param_value (p : 𝓑.Index2 ⊕ ι) : Y.kernel p = localUnitPolynomial Y p / Y.chartDisplacement p := by
  simp [IndependentDifferentialExtension.kernel, localUnitPolynomial, weightedGeneratorSum, Algebra.smul_def]

theorem eval_localUnit_eq_one (p : 𝓑.Index2 ⊕ ι) : coordinateEvaluation Y p ⟨_, localUnit_mem_coord_subalgebra Y p⟩ = 1 := by
  refine (evalPolynomialOverMv_mk Y (P.x p) (fun l => C (P.x p (𝓑.dual l))) (localUnit_mem_coord_subalgebra Y p)).trans ?_
  rw [weightedGeneratorSum]
  simp only [aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ← map_mul, ← map_sum]
  rw [← map_one (P.x p), ← sum_basis_mul_dual_eq_one2 𝓑]
  simp only [map_sum, map_mul, mul_comm]

theorem localUnit_mul_sub_eval_dvd (p : 𝓑.Index2 ⊕ ι) (b : coordinateSubalgebra Y) : ∃ c ∈ coordinateSubalgebra Y,
    (b : Y.E) * localUnitPolynomial Y p - algebraMap P.L Y.E (coordinateEvaluation Y p b) * localUnitPolynomial Y p = Y.chartDisplacement p * c := by
  set a := polynomialCoordinates Y b
  set E : Fin (𝓑.m + 1) → P.L[X] := fun l => C (P.x p (𝓑.dual l))
  set v := coordinateEvaluation Y p b
  have hvDef : v = weightedGeneratorSum 𝓑 (P.x p) a := rfl
  set δ : Fin (𝓑.m + 1) → P.L[X] := productCoordinates 𝓑 a E - fun l => C v * E l
  have hRoot : ∀ c, (δ c).IsRoot (P.x p 𝓑.t) := by
    intro c
    have ht : ∀ q : k[X], eval (P.x p 𝓑.t) (q.map (algebraMap k P.L)) = P.x p (aeval 𝓑.t q) := fun q => by
      rw [map_aeval_eq_aeval_map3 𝓑 (L := P.L) (P.x p) q, coe_aeval_eq_eval]
    simp only [IsRoot, δ, Pi.sub_apply, eval_sub, eval_mul, eval_C, productCoordinates, eval_finset_sum, E, hvDef, weightedGeneratorSum,
      coe_aeval_eq_eval, ht]
    rw [sub_eq_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, ← map_mul, basis_mul_dual_expansion, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  refine ⟨weightedGeneratorSum 𝓑 Y.y (fun c => δ c /ₘ (X - C (P.x p 𝓑.t))), ⟨_, rfl⟩, ?_⟩
  rw [param_value_eq_aeval, ← eval_basis_poly_mul_left]
  simp_rw [mul_divByMonic_eq_iff_isRoot.2 (hRoot _)]
  rw [show δ = productCoordinates 𝓑 a E - fun l => C v * E l from rfl, basis_eval_sub, ← basis_eval_mul_basis_eval, weightedGeneratorSum_C_mul,
    show weightedGeneratorSum 𝓑 Y.y a = b from weightedGeneratorSum_restrictCoordinates Y b]
  rfl

end CoordinateSubalgebraLocalRings
end ArithmeticResults.Curves2
