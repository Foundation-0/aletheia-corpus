/- Reading edition
Builds Killing and Hodge pairings with a Cartan involution, proves Hermite-type reduced
bases, Hadamard and Schur bounds and level-three torsion rigidity, and combines these to
bound displacements of nontrivial congruence elements polynomially.
-/

import Mathlib
import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)

open Metric

def quadForm4 {m : ℕ} (Q : SquareMatrix m ℝ) (v : Fin m → ℝ) : ℝ := v ⬝ᵥ Q *ᵥ v
def intVecToReal3 {m : ℕ} (a : Fin m → ℤ) : Fin m → ℝ := fun k => (a k : ℝ)
def matrixColumn {m : ℕ} (P : SquareMatrix m ℤ) (i : Fin m) : Fin m → ℤ := fun k => P k i
def intMatToReal {m : ℕ} (P : SquareMatrix m ℤ) : SquareMatrix m ℝ := P.map (Int.cast : ℤ → ℝ)

theorem int_vec_cast_mulVec {m : ℕ} (P : SquareMatrix m ℤ) (a : Fin m → ℤ) :
    intVecToReal3 (P *ᵥ a) = intMatToReal P *ᵥ intVecToReal3 a := by
  ext k
  simp [intVecToReal3, intMatToReal, Matrix.mulVec, dotProduct]

theorem quad_form_conj {m : ℕ} (Q A : SquareMatrix m ℝ) (v : Fin m → ℝ) :
    quadForm4 (Aᵀ * Q * A) v = quadForm4 Q (A *ᵥ v) := by
  simp only [quadForm4, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem column_mul_eq_mulVec {m : ℕ} (A B : SquareMatrix m ℤ) (j : Fin m) : matrixColumn (A * B) j = A *ᵥ matrixColumn B j := by
  ext k
  simp [matrixColumn, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem gl_det_isUnit {m : ℕ} (P : IntGL m) : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit

theorem cast_det_eq {m : ℕ} (P : SquareMatrix m ℤ) : (intMatToReal P).det = ((P.det : ℤ) : ℝ) := by
  have h := (Int.castRingHom ℝ).map_det P
  simpa [intMatToReal] using h.symm

theorem cast_det_sq_eq_one {m : ℕ} (P : IntGL m) : (intMatToReal P.1).det ^ 2 = 1 := by
  rw [cast_det_eq]
  rcases Int.isUnit_iff.mp (gl_det_isUnit P) with h1 | h1 <;> simp [h1]

theorem det_eq_of_first_column_zero {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h : ∀ i : Fin m, M i.succ 0 = 0) : M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h]

theorem quad_form_eq_double_sum {m : ℕ} (Q : SquareMatrix m ℝ) : quadForm4 Q = fun v => ∑ i, v i * ∑ j, Q i j * v j := by
  funext v
  simp [quadForm4, dotProduct, Matrix.mulVec]

theorem quad_form_coercive {m : ℕ} (Q : SquareMatrix m ℝ) (hQ : Q.PosDef) :
    ∃ c > 0, ∀ v : Fin m → ℝ, c * ‖v‖ ^ 2 ≤ quadForm4 Q v := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · refine ⟨1, one_pos, fun v => ?_⟩
    have : v = 0 := Subsingleton.elim _ _
    simp [this, quadForm4]
  · have hcont : Continuous (quadForm4 Q) := by
      rw [quad_form_eq_double_sum]
      fun_prop
    have hsne : (sphere (0 : Fin m → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u, hu, hMin2⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hsne hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro h
      rw [h] at hu
      simp at hu
    have hpos : 0 < quadForm4 Q u := by
      have := hQ.dotProduct_mulVec_pos hu0
      simpa [quadForm4] using this
    refine ⟨quadForm4 Q u, hpos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hWitness
    · simp [quadForm4]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hWitness
      set w := ‖v‖⁻¹ • v with hwInv
      have hw : w ∈ sphere (0 : Fin m → ℝ) 1 := by
        simp [w, norm_smul, hn.ne']
      have h1 : quadForm4 Q u ≤ quadForm4 Q w := hMin2 hw
      have hvw : v = ‖v‖ • w := by simp [w, smul_smul, hn.ne']
      have h2 : quadForm4 Q v = ‖v‖ ^ 2 * quadForm4 Q w := by
        conv_lhs => rw [hvw]
        simp only [quadForm4, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)]

theorem bounded_lattice_points_finite {m : ℕ} (Q : SquareMatrix m ℝ) (hQ : Q.PosDef) (R : ℝ) :
    {a : Fin m → ℤ | quadForm4 Q (intVecToReal3 a) ≤ R}.Finite := by
  obtain ⟨c, hc, hLower33⟩ := quad_form_coercive Q hQ
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.sqrt (|R| / c))
  apply (Set.finite_Icc (fun _ : Fin m => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro a ha
  have ha' : quadForm4 Q (intVecToReal3 a) ≤ R := ha
  have hn : ‖intVecToReal3 a‖ ≤ N := by
    have h1 : c * ‖intVecToReal3 a‖ ^ 2 ≤ |R| := (hLower33 _).trans (ha'.trans (le_abs_self R))
    have h2 : ‖intVecToReal3 a‖ ^ 2 ≤ |R| / c := by
      rw [le_div_iff₀ hc]
      linarith
    have h3 : ‖intVecToReal3 a‖ ≤ Real.sqrt (|R| / c) := Real.le_sqrt_of_sq_le h2
    linarith
  have hk : ∀ k, |(a k : ℝ)| ≤ N := fun k => by
    have := (norm_le_pi_norm (intVecToReal3 a) k).trans hn
    simpa [intVecToReal3, Real.norm_eq_abs] using this
  rw [Set.mem_Icc]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := (abs_le.mp (hk k)).1
    exact_mod_cast this
  · have := (abs_le.mp (hk k)).2
    exact_mod_cast this

theorem exists_minimal_first_column {m : ℕ} (Q : SquareMatrix (m + 1) ℝ) (hQ : Q.PosDef) : ∃ P₀ : IntGL (m + 1), ∀ P : IntGL (m + 1), ∀ i,
    quadForm4 Q (intVecToReal3 (matrixColumn P₀.1 0)) ≤ quadForm4 Q (intVecToReal3 (matrixColumn P.1 i)) := by
  let f : (Fin (m + 1) → ℤ) → ℝ := fun a => quadForm4 Q (intVecToReal3 a)
  let R := f (matrixColumn (1 : IntGL (m + 1)).1 0)
  let T : Set (Fin (m + 1) → ℤ) := {a | f a ≤ R} ∩ {a | ∃ P : IntGL (m + 1), ∃ i, matrixColumn P.1 i = a}
  have hT : T.Finite := (bounded_lattice_points_finite Q hQ R).subset Set.inter_subset_left
  have hNonzero : T.Nonempty := ⟨matrixColumn (1 : IntGL (m + 1)).1 0, show f _ ≤ R from le_refl _, 1, 0, rfl⟩
  obtain ⟨a, ⟨hMinWitnessMem, P₁, i₁, hP₁⟩, hMin2⟩ := Set.exists_min_image T f hT hNonzero
  let σ := Equiv.swap (0 : Fin (m + 1)) i₁
  have hd : IsUnit (P₁.1.submatrix id σ).det := by
    rw [Matrix.det_permute']
    exact (Units.isUnit _).mul (gl_det_isUnit P₁)
  refine ⟨Matrix.nonsingInvUnit _ hd, fun P i => ?_⟩
  have hc : matrixColumn (Matrix.nonsingInvUnit _ hd).1 0 = a := by
    rw [← hP₁]
    ext k
    simp [matrixColumn, Matrix.nonsingInvUnit, σ]
  rw [hc]
  by_cases h : f (matrixColumn P.1 i) ≤ R
  · exact hMin2 _ ⟨h, P, i, rfl⟩
  · push_neg at h
    exact hMinWitnessMem.trans h.le

theorem exists_reduced_basis_product_bound : ∀ m : ℕ, ∀ Q : SquareMatrix m ℝ, Q.PosDef →
    ∃ P : IntGL m, ∏ i, quadForm4 Q (intVecToReal3 (matrixColumn P.1 i)) ≤ 2 ^ (m * m) * Q.det := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨1, by simp⟩
  | succ m ih =>
    intro Q hQ
    obtain ⟨P₀, hP₀⟩ := exists_minimal_first_column Q hQ
    set A := intMatToReal P₀.1 with hA
    have hDetAUnit : IsUnit A.det := by
      rw [hA, cast_det_eq]
      rcases Int.isUnit_iff.mp (gl_det_isUnit P₀) with h1 | h1 <;> simp [h1]
    have hMulVecInjective : Function.Injective A.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hDetAUnit)
    set Q₁ := Aᵀ * Q * A with hQ₁
    have hQOnePosDef : Q₁.PosDef := by
      have := hQ.conjTranspose_mul_mul_same hMulVecInjective
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have hsym : ∀ i j, Q₁ i j = Q₁ j i := fun i j => by
      have := hQOnePosDef.isHermitian.apply i j
      simpa using this.symm
    have hQOnePos4 : ∀ v, v ≠ 0 → 0 < quadForm4 Q₁ v := fun v hWitness => by
      have := hQOnePosDef.dotProduct_mulVec_pos hWitness
      simpa [quadForm4] using this
    have hQOneNonneg : ∀ v, 0 ≤ quadForm4 Q₁ v := fun v => by
      have := hQOnePosDef.posSemidef.dotProduct_mulVec_nonneg v
      simpa [quadForm4] using this
    set l := Q₁ 0 0 with hl
    have hLEqFirstValue : l = quadForm4 Q (intVecToReal3 (matrixColumn P₀.1 0)) := by
      have e0 : intVecToReal3 (matrixColumn P₀.1 0) = A *ᵥ Pi.single 0 1 := by
        ext k
        simp [intVecToReal3, matrixColumn, A, intMatToReal]
      rw [e0, ← quad_form_conj]
      simp [quadForm4, Q₁, l]
    have hlPos : 0 < l := hQOnePosDef.diag_pos
    set Q' : SquareMatrix m ℝ := Matrix.of fun i j => Q₁ i.succ j.succ - Q₁ i.succ 0 * Q₁ 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q₁ 0 j.succ * w j) / l with hβ
    have hComplete2 : ∀ (t : ℝ) (w : Fin m → ℝ), quadForm4 Q₁ (Fin.cons t w) = l * (t + β w) ^ 2 + quadForm4 Q' w := by
      intro t w
      set S := ∑ j, Q₁ 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q₁ i.succ 0 * t + ∑ j, Q₁ i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j - S * S / l := by
        have hBounds2 : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q₁ i.succ j.succ * w j - (Q₁ 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q₁ i.succ j.succ * w j - Q₁ i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [hBounds2, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [quadForm4, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have hQPrimeHermitian : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have hQPrimePosDef : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hQPrimeHermitian fun w hw => ?_
      have hNonzero : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := hQOnePos4 _ hNonzero
      rw [hComplete2] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [quadForm4] using h1
    have hQPrimeNonneg : ∀ v, 0 ≤ quadForm4 Q' v := fun v => by
      have := hQPrimePosDef.posSemidef.dotProduct_mulVec_nonneg v
      simpa [quadForm4] using this
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    have hDet17 : Q.det = l * Q'.det := by
      have hQOneDet : Q₁.det = Q.det := by
        have hsq := cast_det_sq_eq_one P₀
        rw [← hA] at hsq
        rw [hQ₁, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        calc A.det * Q.det * A.det = Q.det * A.det ^ 2 := by ring
          _ = Q.det := by rw [hsq, mul_one]
      let E : SquareMatrix (m + 1) ℝ := Matrix.of fun i j =>
        if j = 0 then (if i = 0 then 1 else -(Q₁ i 0 / l)) else (if i = j then 1 else 0)
      have hE : E.det = 1 := by
        rw [← Matrix.det_transpose, det_eq_of_first_column_zero _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
        have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
          ext i j
          simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
        rw [hsub]
        simp [E]
      have hDet16 : (E * Q₁).det = l * Q'.det := by
        rw [det_eq_of_first_column_zero]
        · congr 1
          · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
          · congr 1
            ext i j
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
            ring
        · intro i
          simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
          field_simp
          ring
      rw [← hQOneDet, ← hDet16, Matrix.det_mul E Q₁, hE, one_mul]
    obtain ⟨P', hP'⟩ := ih Q' hQPrimePosDef
    set r : Fin m → ℤ := fun j => round (-(β (intVecToReal3 (matrixColumn P'.1 j)))) with hr
    let B : SquareMatrix (m + 1) ℤ := Matrix.of (Fin.cons (Fin.cons 1 r) (fun i => Fin.cons 0 (P'.1 i)))
    have hDetBUnit : IsUnit B.det := by
      rw [det_eq_of_first_column_zero B (fun i => by simp [B])]
      have hsub : B.submatrix Fin.succ Fin.succ = P'.1 := by
        ext i j
        simp [B]
      rw [hsub]
      simpa [B] using gl_det_isUnit P'
    let inverseUnit : IntGL (m + 1) := Matrix.nonsingInvUnit B hDetBUnit
    refine ⟨P₀ * inverseUnit, ?_⟩
    have hcol : ∀ j, quadForm4 Q (intVecToReal3 (matrixColumn (P₀ * inverseUnit).1 j)) = quadForm4 Q₁ (intVecToReal3 (matrixColumn B j)) := by
      intro j
      show quadForm4 Q (intVecToReal3 (matrixColumn (P₀.1 * B) j)) = _
      rw [column_mul_eq_mulVec, int_vec_cast_mulVec, hQ₁, quad_form_conj]
    have hColLower : ∀ j, l ≤ quadForm4 Q₁ (intVecToReal3 (matrixColumn B j)) := fun j => by
      rw [← hcol, hLEqFirstValue]
      exact hP₀ _ j
    have hc0 : quadForm4 Q₁ (intVecToReal3 (matrixColumn B 0)) = l := by
      have e : intVecToReal3 (matrixColumn B 0) = Fin.cons (1 : ℝ) 0 := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, intVecToReal3, matrixColumn]
      rw [e, hComplete2]
      simp [hβ, quadForm4]
    have hcs : ∀ j, quadForm4 Q₁ (intVecToReal3 (matrixColumn B j.succ)) =
        l * ((r j : ℝ) + β (intVecToReal3 (matrixColumn P'.1 j))) ^ 2 + quadForm4 Q' (intVecToReal3 (matrixColumn P'.1 j)) := by
      intro j
      have e : intVecToReal3 (matrixColumn B j.succ) = Fin.cons (r j : ℝ) (intVecToReal3 (matrixColumn P'.1 j)) := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, intVecToReal3, matrixColumn]
      rw [e, hComplete2]
    have hb : ∀ j, quadForm4 Q₁ (intVecToReal3 (matrixColumn B j.succ)) ≤ 2 * quadForm4 Q' (intVecToReal3 (matrixColumn P'.1 j)) := by
      intro j
      have hs : |(r j : ℝ) + β (intVecToReal3 (matrixColumn P'.1 j))| ≤ 1 / 2 := by
        have := abs_sub_round (-(β (intVecToReal3 (matrixColumn P'.1 j))))
        rw [abs_sub_comm] at this
        simpa [hr, sub_neg_eq_add] using this
      have hShiftSqLeQuarter : ((r j : ℝ) + β (intVecToReal3 (matrixColumn P'.1 j))) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hs
        nlinarith
      have h1 := hColLower j.succ
      have h2 := hcs j
      have h3 := mul_le_mul_of_nonneg_left hShiftSqLeQuarter hlPos.le
      have h4 := hQPrimeNonneg (intVecToReal3 (matrixColumn P'.1 j))
      linarith
    rw [Fin.prod_univ_succ]
    simp only [hcol]
    rw [hc0]
    have hPowProductLeSuccSq : (2 : ℝ) ^ m * 2 ^ (m * m) ≤ 2 ^ ((m + 1) * (m + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have hDetPos := hQPrimePosDef.det_pos
    calc l * ∏ j : Fin m, quadForm4 Q₁ (intVecToReal3 (matrixColumn B j.succ))
        ≤ l * ∏ j : Fin m, (2 * quadForm4 Q' (intVecToReal3 (matrixColumn P'.1 j))) := by
          apply mul_le_mul_of_nonneg_left _ hlPos.le
          exact Finset.prod_le_prod₀ (fun j _ => hQOneNonneg _) (fun j _ => hb j)
      _ = l * (2 ^ m * ∏ j : Fin m, quadForm4 Q' (intVecToReal3 (matrixColumn P'.1 j))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ l * (2 ^ m * (2 ^ (m * m) * Q'.det)) := by gcongr
      _ = (2 ^ m * 2 ^ (m * m)) * (l * Q'.det) := by ring
      _ ≤ 2 ^ ((m + 1) * (m + 1)) * (l * Q'.det) := by gcongr
      _ = 2 ^ ((m + 1) * (m + 1)) * Q.det := by rw [hDet17]

theorem dim_pos_of_irreducible (D : Datum2) (hS : isIrreducibleDatum D) : 0 < D.n := by
  rcases Nat.eq_zero_or_pos D.n with h | h
  · exfalso
    apply hS.1
    funext i
    have := i.2
    exact absurd this (by omega)
  · exact h

theorem hodge_form_pos_def_of_mem (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : (D.twistedKillingForm y).PosDef := by
  have h1 : y ∈ periodPoints2 D.L := connectedComponentIn_subset (periodPoints2 D.L) D.y₀ hy
  simp only [periodPoints2, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem hodge_form_det_eq_killing_det (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) :
    (D.twistedKillingForm y).det = |(((killingMatrix2 D.L ℤ).det : ℤ) : ℝ)| := by
  have hpos := (hodge_form_pos_def_of_mem D hy).det_pos
  have h1 : y ∈ periodPoints2 D.L := connectedComponentIn_subset (periodPoints2 D.L) D.y₀ hy
  simp only [periodPoints2, Set.mem_ofPred_eq] at h1
  obtain ⟨h3, -⟩ := h1
  set A := ad D.L ℝ y with hA
  have hSqSq : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  have hT : (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 := by
    calc (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
          module
      _ = 1 := by rw [hSqSq, add_neg_cancel, smul_zero, add_zero]
  have hDetMulSelfEqOne : (1 + (2 : ℝ) • A ^ 2).det * (1 + (2 : ℝ) • A ^ 2).det = 1 := by
    rw [← Matrix.det_mul, hT, Matrix.det_one]
  have hAbsDetOne : |(1 + (2 : ℝ) • A ^ 2).det| = 1 := by
    have h := abs_mul_abs_self (1 + (2 : ℝ) • A ^ 2).det
    rw [hDetMulSelfEqOne] at h
    rcases mul_self_eq_one_iff.mp h with h' | h'
    · exact h'
    · have := abs_nonneg (1 + (2 : ℝ) • A ^ 2).det
      linarith
  have hK : killingMatrix2 D.L ℝ = intMatToReal (killingMatrix2 D.L ℤ) := by
    ext i j
    simp [killingMatrix2, intMatToReal]
  rw [← abs_of_pos hpos]
  show |(-(killingMatrix2 D.L ℝ * (1 + (2 : ℝ) • A ^ 2))).det| = _
  rw [Matrix.det_neg, Matrix.det_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hAbsDetOne,
    mul_one, hK, cast_det_eq]

theorem entry_mul_pow_le_prod {n : ℕ} (f : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) (hf : ∀ i, μ ≤ f i) (j : Fin n) :
    f j * μ ^ (n - 1) ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  apply mul_le_mul_of_nonneg_left _ (hμ.le.trans (hf j))
  have hc : (Finset.univ.erase j).card = n - 1 := by simp [Finset.card_erase_of_mem]
  calc μ ^ (n - 1) = ∏ _i ∈ Finset.univ.erase j, μ := by rw [Finset.prod_const, hc]
    _ ≤ ∏ i ∈ Finset.univ.erase j, f i := Finset.prod_le_prod₀ (fun i _ => hμ.le) (fun i _ => hf i)

theorem cast_cast_eq_int_vec {m : ℕ} (a : Fin m → ℤ) : countable_algebraicClosure_rat (matrixCentralizer a) = intVecToReal3 a := by
  ext k
  simp [countable_algebraicClosure_rat, matrixCentralizer, intVecToReal3]

theorem exists_reduced_basis_hodge_bound (N : ℕ) (D : Datum2) (X : ℕ) (hn : D.n ≤ N) (hS : isIrreducibleDatum D) (hX : |(killingMatrix2 D.L ℤ).det| ≤ X)
    (Z : ℕ) (y : Vec2 D.n ℝ) (hT : IsReduced2 D Z y) :
      ∃ P : IntGL D.n, ∀ i, hPolar D y (countable_algebraicClosure_rat (matrixCentralizer (P.1ᵀ i))) ≤ (X + Z + 2) ^ (N * N + N + 1) := by
  obtain ⟨hy, hTCondition⟩ := hT
  have hQ := hodge_form_pos_def_of_mem D hy
  obtain ⟨P, hP⟩ := exists_reduced_basis_product_bound D.n (D.twistedKillingForm y) hQ
  refine ⟨P, fun i => ?_⟩
  have hnpos := dim_pos_of_irreducible D hS
  have e : ∀ i, hPolar D y (countable_algebraicClosure_rat (matrixCentralizer (P.1ᵀ i))) = quadForm4 (D.twistedKillingForm y) (intVecToReal3 (matrixColumn P.1 i)) := by
    intro i
    rw [cast_cast_eq_int_vec]
    rfl
  have hLattice8 : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * quadForm4 (D.twistedKillingForm y) (intVecToReal3 a) := by
    intro a ha
    have := hTCondition a ha
    rw [cast_cast_eq_int_vec] at this
    exact this
  have hOneLeZ : (1 : ℝ) ≤ Z := by
    have hNonzero : (Pi.single (⟨0, hnpos⟩ : Fin D.n) (1 : ℤ) : Fin D.n → ℤ) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hnpos⟩
      simp at this
    have h1 := hLattice8 _ hNonzero
    rcases Nat.eq_zero_or_pos Z with hz | hz
    · rw [hz] at h1
      simp at h1
      linarith
    · exact_mod_cast hz
  have hZPos2 : (0 : ℝ) < Z := by linarith
  have hcol : ∀ i, matrixColumn P.1 i ≠ 0 := by
    intro i h
    have hc : matrixColumn P.1 i = P.1 *ᵥ Pi.single i 1 := by
      ext k
      simp [matrixColumn, Matrix.mulVec_single_one]
    have h2 : (P⁻¹).1 *ᵥ (P.1 *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← hc, h, Matrix.mulVec_zero] at h2
    have := congrFun h2 i
    simp at this
  have hColLower : ∀ i, 1 / (Z : ℝ) ≤ quadForm4 (D.twistedKillingForm y) (intVecToReal3 (matrixColumn P.1 i)) := by
    intro i
    rw [div_le_iff₀ hZPos2]
    have := hLattice8 _ (hcol i)
    linarith
  have hDet17 : (D.twistedKillingForm y).det ≤ X := by
    rw [hodge_form_det_eq_killing_det D hy]
    have : |(((killingMatrix2 D.L ℤ).det : ℤ) : ℝ)| = ((|(killingMatrix2 D.L ℤ).det| : ℤ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hX
  have hb := (entry_mul_pow_le_prod _ (by positivity) hColLower i).trans
    (hP.trans (mul_le_mul_of_nonneg_left hDet17 (by positivity)))
  rw [e]
  set q := quadForm4 (D.twistedKillingForm y) (intVecToReal3 (matrixColumn P.1 i))
  set n := D.n
  have hq : q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := by
    have hZPowPos : (0 : ℝ) < (Z : ℝ) ^ (n - 1) := by positivity
    rw [one_div, inv_pow] at hb
    have := mul_le_mul_of_nonneg_right hb hZPowPos.le
    rwa [mul_assoc, inv_mul_cancel₀ hZPowPos.ne', mul_one] at this
  set b : ℝ := X + Z + 2
  have hXNonneg16 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hZNonneg10 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have hXLeB : (X : ℝ) ≤ b := by show (X : ℝ) ≤ X + Z + 2; linarith
  have hZLe7 : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  calc q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := hq
    _ ≤ b ^ (n * n) * b ^ 1 * b ^ (n - 1) := by gcongr; rw [pow_one]; exact hXLeB
    _ = b ^ (n * n + 1 + (n - 1)) := by rw [pow_add, pow_add]
    _ ≤ b ^ (N * N + N + 1) := by
        apply pow_le_pow_right₀ h1b
        have : n * n ≤ N * N := Nat.mul_le_mul hn hn
        omega

theorem exists_uniform_reduced_basis_bound (N : ℕ) : ∃ c : ℕ, ∀ (D : Datum2) (X : ℕ), D.n ≤ N → isIrreducibleDatum D → |(killingMatrix2 D.L ℤ).det| ≤ X →
    ∀ (Z : ℕ) (y : Vec2 D.n ℝ), IsReduced2 D Z y →
      ∃ P : IntGL D.n, ∀ i, hPolar D y (countable_algebraicClosure_rat (matrixCentralizer (P.1ᵀ i))) ≤ (X + Z + 2) ^ c :=
  ⟨N * N + N + 1, fun D X hn hS hX Z y hT => exists_reduced_basis_hodge_bound N D X hn hS hX Z y hT⟩

def structureMatrix2 (D : Datum2) (i : Fin D.n) : SquareMatrix D.n ℝ := (D.L.c i).map (Int.cast : ℤ → ℝ)
def killingPairing2 (D : Datum2) (a b : Vec2 D.n ℝ) : ℝ := a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ b

theorem ad_eq_sum_structure (D : Datum2) (x : Vec2 D.n ℝ) : ad D.L ℝ x = ∑ i, x i • structureMatrix2 D i := rfl

theorem structure_matrix_commutator (D : Datum2) (i j : Fin D.n) :
    structureMatrix2 D i * structureMatrix2 D j - structureMatrix2 D j * structureMatrix2 D i = ∑ k, ((D.L.c i k j : ℤ) : ℝ) • structureMatrix2 D k := by
  ext p q
  have h := congrFun (congrFun (D.L.jac i j) p) q
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [structureMatrix2, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact_mod_cast h

theorem ad_bracket_eq_commutator4 (D : Datum2) (v w : Vec2 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ v *ᵥ w) = ad D.L ℝ v * ad D.L ℝ w - ad D.L ℝ w * ad D.L ℝ v := by
  have e1 : ad D.L ℝ v * ad D.L ℝ w = ∑ i, ∑ j, (v i * w j) • (structureMatrix2 D i * structureMatrix2 D j) := by
    rw [ad_eq_sum_structure, ad_eq_sum_structure, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have e2 : ad D.L ℝ w * ad D.L ℝ v = ∑ i, ∑ j, (v i * w j) • (structureMatrix2 D j * structureMatrix2 D i) := by
    rw [ad_eq_sum_structure, ad_eq_sum_structure, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (w _) (v _)]
  have hSkew2 : ∑ i, ∑ j, (v i * w j) • (structureMatrix2 D i * structureMatrix2 D j - structureMatrix2 D j * structureMatrix2 D i) =
      ∑ k, (∑ i, ∑ j, v i * w j * (D.L.c i k j : ℝ)) • structureMatrix2 D k := by
    simp only [structure_matrix_commutator, Finset.smul_sum, smul_smul, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  rw [hSkew2, ad_eq_sum_structure]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp only [Matrix.mulVec, dotProduct, ad_eq_sum_structure, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, structureMatrix2,
    Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem killing_pairing_eq_trace (D : Datum2) (a b : Vec2 D.n ℝ) : killingPairing2 D a b = (ad D.L ℝ a * ad D.L ℝ b).trace := by
  rw [ad_eq_sum_structure, ad_eq_sum_structure, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp only [killingPairing2, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : (killingMatrix2 D.L ℝ) i j = (structureMatrix2 D i * structureMatrix2 D j).trace := by
    simp only [killingMatrix2, Matrix.of_apply, structureMatrix2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
    push_cast
    rfl
  rw [this]
  ring

theorem killing_pairing_symm (D : Datum2) (a b : Vec2 D.n ℝ) : killingPairing2 D a b = killingPairing2 D b a := by
  rw [killing_pairing_eq_trace, killing_pairing_eq_trace, Matrix.trace_mul_comm]

theorem killing_pairing_ad_invariant (D : Datum2) (v a b : Vec2 D.n ℝ) :
    killingPairing2 D (ad D.L ℝ v *ᵥ a) b = -killingPairing2 D a (ad D.L ℝ v *ᵥ b) := by
  rw [killing_pairing_eq_trace, killing_pairing_eq_trace, ad_bracket_eq_commutator4, ad_bracket_eq_commutator4]
  simp only [sub_mul, mul_sub, Matrix.trace_sub]
  have h1 := Matrix.trace_mul_cycle (ad D.L ℝ a) (ad D.L ℝ b) (ad D.L ℝ v)
  simp only [mul_assoc] at h1 ⊢
  rw [← h1]
  ring

theorem ad_add5 (D : Datum2) (x z : Vec2 D.n ℝ) : ad D.L ℝ (x + z) = ad D.L ℝ x + ad D.L ℝ z := by
  simp only [ad_eq_sum_structure, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ad_sub3 (D : Datum2) (x z : Vec2 D.n ℝ) : ad D.L ℝ (x - z) = ad D.L ℝ x - ad D.L ℝ z := by
  simp only [ad_eq_sum_structure, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem ad_mulVec_antisymm6 (D : Datum2) (x z : Vec2 D.n ℝ) : ad D.L ℝ x *ᵥ z = -(ad D.L ℝ z *ᵥ x) := by
  ext k
  simp only [ad_eq_sum_structure, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, structureMatrix2, Matrix.map_apply,
    smul_eq_mul, Pi.neg_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.L.alt j i k]
  push_cast
  ring

theorem ad_derivation (D : Datum2) (y u w : Vec2 D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ w + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ w) := by
  rw [ad_bracket_eq_commutator4, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

def cartanInvolution (D : Datum2) (y : Vec2 D.n ℝ) : SquareMatrix D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2

theorem ad_cube_eq_neg_of_mem (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := by
  have h1 : y ∈ periodPoints2 D.L := connectedComponentIn_subset (periodPoints2 D.L) D.y₀ hy
  simp only [periodPoints2, Set.mem_ofPred_eq] at h1
  exact h1.1

theorem cartan_involution_sq (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : cartanInvolution D y * cartanInvolution D y = 1 := by
  have h3 := ad_cube_eq_neg_of_mem D hy
  set A := ad D.L ℝ y
  have hSqSq : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  calc cartanInvolution D y * cartanInvolution D y = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
        simp only [cartanInvolution, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
        module
    _ = 1 := by rw [hSqSq, add_neg_cancel, smul_zero, add_zero]

theorem hodge_form_eq_neg_killing_mul (D : Datum2) (y : Vec2 D.n ℝ) : D.twistedKillingForm y = -(killingMatrix2 D.L ℝ * cartanInvolution D y) := rfl

theorem ad_cube_mulVec (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (v : Vec2 D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ v)) = -(ad D.L ℝ y *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← ad_cube_eq_neg_of_mem D hy]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem ad_neg3 (D : Datum2) (x : Vec2 D.n ℝ) : ad D.L ℝ (-x) = -ad D.L ℝ x := by
  simp only [ad_eq_sum_structure, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem ad_smul8 (D : Datum2) (t : ℝ) (x : Vec2 D.n ℝ) : ad D.L ℝ (t • x) = t • ad D.L ℝ x := by
  simp only [ad_eq_sum_structure, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem ad_square_cross_sum_zero (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (u w : Vec2 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) = 0 := by
  have d : ∀ a b, ad D.L ℝ y *ᵥ (ad D.L ℝ a *ᵥ b) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ a) *ᵥ b + ad D.L ℝ a *ᵥ (ad D.L ℝ y *ᵥ b) := fun a b => ad_derivation D y a b
  have finiteness_branch_of_auxiliary_results := ad_cube_mulVec D hy
  have e1 := d u w
  have e2 := d (ad D.L ℝ y *ᵥ u) w
  have hSkew2 := d u (ad D.L ℝ y *ᵥ w)
  have hAdSqLeft := d (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) w
  have hAdBoth := d (ad D.L ℝ y *ᵥ u) (ad D.L ℝ y *ᵥ w)
  have hAdSqRight := d u (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  have hAdSqBracket : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [e1, Matrix.mulVec_add, e2, hSkew2]
    module
  have hIteratedAdEq : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w))) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u))) *ᵥ w
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w))
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) := by
    rw [hAdSqBracket, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hAdSqLeft, hAdBoth, hAdSqRight]
    module
  have h := finiteness_branch_of_auxiliary_results (ad D.L ℝ u *ᵥ w)
  rw [hIteratedAdEq, e1, finiteness_branch_of_auxiliary_results u, finiteness_branch_of_auxiliary_results w, ad_neg3, Matrix.neg_mulVec, Matrix.mulVec_neg] at h
  have h3 : (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) = 0 := by
    linear_combination (norm := module) h
  have hScaled12 := congrArg (fun z => (3 : ℝ)⁻¹ • z) h3
  simpa [smul_smul] using hScaled12

theorem ad_bracket_eq_ad_square_bracket (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (u w : Vec2 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  have h := ad_square_cross_sum_zero D hy (ad D.L ℝ y *ᵥ u) w
  rw [ad_cube_mulVec D hy, ad_neg3, Matrix.neg_mulVec] at h
  linear_combination (norm := module) -h

theorem smul_mulVec_real {m : ℕ} (t : ℝ) (M : SquareMatrix m ℝ) (v : Fin m → ℝ) : (t • M) *ᵥ v = t • (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem cartan_involution_mulVec (D : Datum2) (y z : Vec2 D.n ℝ) :
    cartanInvolution D y *ᵥ z = z + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ z)) := by
  rw [cartanInvolution, Matrix.add_mulVec, Matrix.one_mulVec, smul_mulVec_real, pow_two, ← Matrix.mulVec_mulVec]

theorem ad_sq_mulVec_bracket (D : Datum2) (y u w : Vec2 D.n ℝ) : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
      + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  rw [ad_derivation D y u w, Matrix.mulVec_add, ad_derivation D y (ad D.L ℝ y *ᵥ u) w, ad_derivation D y u (ad D.L ℝ y *ᵥ w)]
  module

theorem cartan_involution_bracket_hom (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (u w : Vec2 D.n ℝ) :
    cartanInvolution D y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (cartanInvolution D y *ᵥ u) *ᵥ (cartanInvolution D y *ᵥ w) := by
  rw [cartan_involution_mulVec, cartan_involution_mulVec, cartan_involution_mulVec, ad_sq_mulVec_bracket, ad_add5, ad_smul8, Matrix.add_mulVec, smul_mulVec_real, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← ad_bracket_eq_ad_square_bracket D hy]
  module

theorem ad_cartan_conj (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (v : Vec2 D.n ℝ) :
    ad D.L ℝ (cartanInvolution D y *ᵥ v) = cartanInvolution D y * ad D.L ℝ v * cartanInvolution D y := by
  have H : ∀ w, (cartanInvolution D y * ad D.L ℝ v * cartanInvolution D y) *ᵥ w = ad D.L ℝ (cartanInvolution D y *ᵥ v) *ᵥ w := by
    intro w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cartan_involution_bracket_hom D hy, Matrix.mulVec_mulVec w (cartanInvolution D y) (cartanInvolution D y),
      cartan_involution_sq D hy, Matrix.one_mulVec]
  ext i j
  have := congrFun (H (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this.symm

theorem killing_pairing_cartan_invariant (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (a b : Vec2 D.n ℝ) :
    killingPairing2 D (cartanInvolution D y *ᵥ a) (cartanInvolution D y *ᵥ b) = killingPairing2 D a b := by
  rw [killing_pairing_eq_trace, killing_pairing_eq_trace, ad_cartan_conj D hy, ad_cartan_conj D hy]
  have hθ := cartan_involution_sq D hy
  set θ := cartanInvolution D y
  have e : θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by
    calc θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * ad D.L ℝ a * (θ * θ) * ad D.L ℝ b * θ := by
          simp only [mul_assoc]
      _ = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by rw [hθ, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, hθ, one_mul]

def hodgePairing (D : Datum2) (y a b : Vec2 D.n ℝ) : ℝ := a ⬝ᵥ D.twistedKillingForm y *ᵥ b

theorem hodge_pairing_eq_neg_killing (D : Datum2) (y a b : Vec2 D.n ℝ) : hodgePairing D y a b = -killingPairing2 D a (cartanInvolution D y *ᵥ b) := by
  simp only [hodgePairing, hodge_form_eq_neg_killing_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, killingPairing2]

theorem hodge_pairing_symm (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (a b : Vec2 D.n ℝ) :
    hodgePairing D y a b = hodgePairing D y b a := by
  rw [hodge_pairing_eq_neg_killing, hodge_pairing_eq_neg_killing, ← killing_pairing_cartan_invariant D hy a, Matrix.mulVec_mulVec, cartan_involution_sq D hy, Matrix.one_mulVec,
    killing_pairing_symm]

theorem hodge_pairing_ad_adjoint (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (v a b : Vec2 D.n ℝ) :
    hodgePairing D y (ad D.L ℝ v *ᵥ a) b = -hodgePairing D y a (ad D.L ℝ (cartanInvolution D y *ᵥ v) *ᵥ b) := by
  rw [hodge_pairing_eq_neg_killing, hodge_pairing_eq_neg_killing, killing_pairing_ad_invariant, ad_cartan_conj D hy]
  have e : cartanInvolution D y *ᵥ ((cartanInvolution D y * ad D.L ℝ v * cartanInvolution D y) *ᵥ b) = ad D.L ℝ v *ᵥ (cartanInvolution D y *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, cartan_involution_sq D hy, one_mul, ← Matrix.mulVec_mulVec]
  rw [e]

theorem cauchy_schwarz_of_psd {m : ℕ} (M : SquareMatrix m ℝ) (hs : ∀ a b, a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a) (hp : ∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v)
    (a b : Fin m → ℝ) : (a ⬝ᵥ M *ᵥ b) ^ 2 ≤ (a ⬝ᵥ M *ᵥ a) * (b ⬝ᵥ M *ᵥ b) := by
  set A := a ⬝ᵥ M *ᵥ a
  set B := a ⬝ᵥ M *ᵥ b
  set C := b ⬝ᵥ M *ᵥ b
  have hq : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have h := hp (a + t • b)
    have e : (a + t • b) ⬝ᵥ M *ᵥ (a + t • b) = A + 2 * t * B + t ^ 2 * C := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, A, B, C, hs b a]
      ring
    linarith
  have hC : 0 ≤ C := hp b
  rcases eq_or_lt_of_le hC with hCEq | hDegZero
  · by_cases hB : B = 0
    · rw [hB, ← hCEq]; simp
    · exfalso
      have h := hq (-(A + 1) / (2 * B))
      have e : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← hCEq]; field_simp; ring
      linarith
  · have h := hq (-B / C)
    have e : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp; ring
    rw [e] at h
    have : B ^ 2 / C ≤ A := by linarith
    rw [div_le_iff₀ hDegZero] at this
    linarith

theorem hodge_pairing_self_nonneg (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (v : Vec2 D.n ℝ) : 0 ≤ hodgePairing D y v v := by
  have := (hodge_form_pos_def_of_mem D hy).posSemidef.dotProduct_mulVec_nonneg v
  simpa [hodgePairing] using this

theorem killing_sq_le_hodge_product2 (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (a b : Vec2 D.n ℝ) :
    killingPairing2 D a b ^ 2 ≤ hodgePairing D y a a * hodgePairing D y b b := by
  have h := cauchy_schwarz_of_psd (D.twistedKillingForm y) (fun a b => hodge_pairing_symm D hy a b) (fun v => hodge_pairing_self_nonneg D hy v) a (cartanInvolution D y *ᵥ b)
  have e1 : a ⬝ᵥ D.twistedKillingForm y *ᵥ (cartanInvolution D y *ᵥ b) = -killingPairing2 D a b := by
    rw [← hodgePairing, hodge_pairing_eq_neg_killing, Matrix.mulVec_mulVec, cartan_involution_sq D hy, Matrix.one_mulVec]
  have e2 : (cartanInvolution D y *ᵥ b) ⬝ᵥ D.twistedKillingForm y *ᵥ (cartanInvolution D y *ᵥ b) = hodgePairing D y b b := by
    rw [← hodgePairing, hodge_pairing_eq_neg_killing, hodge_pairing_eq_neg_killing, Matrix.mulVec_mulVec, cartan_involution_sq D hy, Matrix.one_mulVec, killing_pairing_symm]
  rw [e1, e2, neg_sq] at h
  simpa [hodgePairing] using h

theorem pos_def_eq_transpose_mul_self : ∀ m : ℕ, ∀ Q : SquareMatrix m ℝ, Q.PosDef → ∃ R : SquareMatrix m ℝ, Q = Rᵀ * R := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨0, by ext i; exact i.elim0⟩
  | succ m ih =>
    intro Q hQ
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have hPos50 : ∀ v, v ≠ 0 → 0 < quadForm4 Q v := fun v hWitness => by
      have := hQ.dotProduct_mulVec_pos hWitness
      simpa [quadForm4] using this
    set l := Q 0 0 with hl
    have hlPos : 0 < l := hQ.diag_pos
    set Q' : SquareMatrix m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have hComplete2 : ∀ (t : ℝ) (w : Fin m → ℝ), quadForm4 Q (Fin.cons t w) = l * (t + β w) ^ 2 + quadForm4 Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have hBounds2 : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [hBounds2, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [quadForm4, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have hQPrimeHermitian : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have hQPrimePosDef : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hQPrimeHermitian fun w hw => ?_
      have hNonzero : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := hPos50 _ hNonzero
      rw [hComplete2] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [quadForm4] using h1
    obtain ⟨S, hS⟩ := ih Q' hQPrimePosDef
    have hSqrtLMulSelf : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hlPos.le
    have hSqrtLNeZero : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr hlPos).ne'
    let R : SquareMatrix (m + 1) ℝ := Matrix.of (Fin.cons (Fin.cons (Real.sqrt l) (fun j => Q 0 j.succ / Real.sqrt l))
      (fun i => Fin.cons 0 (S i)))
    refine ⟨R, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · simp [R, hSqrtLMulSelf, l]
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hsym i.succ 0]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
      have h2 : Q' i j = ∑ k, S k i * S k j := by
        rw [hS]; simp [Matrix.mul_apply]
      rw [← h2]
      simp only [hQ', Matrix.of_apply]
      rw [hsym i.succ 0]
      field_simp
      rw [Real.sq_sqrt hlPos.le]
      ring

theorem mulVec_norm_sq_le_trace {m : ℕ} (N : SquareMatrix m ℝ) (z : Fin m → ℝ) :
    (N *ᵥ z) ⬝ᵥ (N *ᵥ z) ≤ (Nᵀ * N).trace * (z ⬝ᵥ z) := by
  have e : (Nᵀ * N).trace = ∑ i, ∑ j, N i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp [sq]
  rw [e, Finset.sum_mul]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (N i) z
  simpa [sq] using h

theorem ad_transpose_hodge (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (v : Vec2 D.n ℝ) :
    (ad D.L ℝ v)ᵀ * D.twistedKillingForm y = -(D.twistedKillingForm y * ad D.L ℝ (cartanInvolution D y *ᵥ v)) := by
  ext i j
  have h := hodge_pairing_ad_adjoint D hy v (Pi.single i 1) (Pi.single j 1)
  simp only [hodgePairing, Matrix.mulVec_single_one, Matrix.col_apply] at h
  have e1 : ((ad D.L ℝ v)ᵀ * D.twistedKillingForm y) i j = (ad D.L ℝ v).col i ⬝ᵥ (D.twistedKillingForm y).col j := by
    simp [Matrix.mul_apply, dotProduct]
  have e2 : (D.twistedKillingForm y * ad D.L ℝ (cartanInvolution D y *ᵥ v)) i j =
      Pi.single i 1 ⬝ᵥ D.twistedKillingForm y *ᵥ (ad D.L ℝ (cartanInvolution D y *ᵥ v)).col j := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Matrix.neg_apply, e1, e2]
  exact h

theorem hodge_ad_bound (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (v w : Vec2 D.n ℝ) :
    hodgePairing D y (ad D.L ℝ v *ᵥ w) (ad D.L ℝ v *ᵥ w) ≤ hodgePairing D y v v * hodgePairing D y w w := by
  have hpd := hodge_form_pos_def_of_mem D hy
  obtain ⟨R, hR⟩ := pos_def_eq_transpose_mul_self D.n (D.twistedKillingForm y) hpd
  have hDet17 : IsUnit R.det := by
    have h := hpd.det_pos
    rw [hR, Matrix.det_mul, Matrix.det_transpose] at h
    exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h)
  have h1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hDet17
  have h2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hDet17
  set T := ad D.L ℝ v
  set N := R * T * R⁻¹
  have hnq : ∀ z, hodgePairing D y z z = (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := by
    intro z
    have := quad_form_conj 1 R z
    simp only [Matrix.mul_one] at this
    rw [hodgePairing, hR]
    simpa [quadForm4] using this
  have hN : N *ᵥ (R *ᵥ w) = R *ᵥ (T *ᵥ w) := by
    simp only [N, Matrix.mulVec_mulVec, mul_assoc, h2, mul_one]
  have hF := mulVec_norm_sq_le_trace N (R *ᵥ w)
  rw [hN, ← hnq, ← hnq] at hF
  have hTraceGramEq : (Nᵀ * N).trace = hodgePairing D y v v := by
    have hadj := ad_transpose_hodge D hy v
    have e : Nᵀ * N = (R⁻¹)ᵀ * (Tᵀ * D.twistedKillingForm y * T) * R⁻¹ := by
      simp only [N, Matrix.transpose_mul, hR, mul_assoc]
    have hTwistedAdjointIdentity : Tᵀ * D.twistedKillingForm y * T = -(D.twistedKillingForm y * ad D.L ℝ (cartanInvolution D y *ᵥ v) * T) := by
      rw [hadj, Matrix.neg_mul]
    have hInvTransposeMulTranspose : (R⁻¹)ᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    have hSkew2 : (R⁻¹)ᵀ * (Tᵀ * D.twistedKillingForm y * T) * R⁻¹ = -(R * (ad D.L ℝ (cartanInvolution D y *ᵥ v) * T) * R⁻¹) := by
      rw [hTwistedAdjointIdentity, hR]
      calc (R⁻¹)ᵀ * -(Rᵀ * R * ad D.L ℝ (cartanInvolution D y *ᵥ v) * T) * R⁻¹
          = -(((R⁻¹)ᵀ * Rᵀ) * R * (ad D.L ℝ (cartanInvolution D y *ᵥ v) * T) * R⁻¹) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
        _ = -(R * (ad D.L ℝ (cartanInvolution D y *ᵥ v) * T) * R⁻¹) := by rw [hInvTransposeMulTranspose, one_mul]
    rw [e, hSkew2, Matrix.trace_neg, Matrix.trace_mul_cycle, h2, one_mul, ← killing_pairing_eq_trace, killing_pairing_symm, hodge_pairing_eq_neg_killing]
  rw [hTraceGramEq] at hF
  exact hF

theorem killing_pairing_add_right (D : Datum2) (a b c : Vec2 D.n ℝ) : killingPairing2 D a (b + c) = killingPairing2 D a b + killingPairing2 D a c := by
  simp [killingPairing2, Matrix.mulVec_add, dotProduct_add]
theorem killing_pairing_smul_right (D : Datum2) (a b : Vec2 D.n ℝ) (t : ℝ) : killingPairing2 D a (t • b) = t * killingPairing2 D a b := by
  simp [killingPairing2, Matrix.mulVec_smul, dotProduct_smul]
theorem killing_pairing_add_left (D : Datum2) (a b c : Vec2 D.n ℝ) : killingPairing2 D (a + b) c = killingPairing2 D a c + killingPairing2 D b c := by
  simp [killingPairing2, add_dotProduct]

theorem hodge_pairing_self_eq_killing (D : Datum2) (x w : Vec2 D.n ℝ) :
    hodgePairing D x w w = -killingPairing2 D w w + 2 * killingPairing2 D (ad D.L ℝ x *ᵥ w) (ad D.L ℝ x *ᵥ w) := by
  rw [hodge_pairing_eq_neg_killing, cartan_involution_mulVec, killing_pairing_add_right, killing_pairing_smul_right, killing_pairing_symm D w (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w)),
    killing_pairing_ad_invariant]
  ring

theorem ad_self_mulVec_eq_zero2 (D : Datum2) (y : Vec2 D.n ℝ) : ad D.L ℝ y *ᵥ y = 0 := by
  have h := ad_mulVec_antisymm6 D y y
  have : (2 : ℝ) • (ad D.L ℝ y *ᵥ y) = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  have h2 := congrArg (fun z => (2 : ℝ)⁻¹ • z) this
  simpa [smul_smul] using h2

theorem cartan_involution_fixes_self (D : Datum2) (y : Vec2 D.n ℝ) : cartanInvolution D y *ᵥ y = y := by
  rw [cartan_involution_mulVec, ad_self_mulVec_eq_zero2, Matrix.mulVec_zero, smul_zero, add_zero]

theorem hodge_pairing_add_left (D : Datum2) (y a b c : Vec2 D.n ℝ) : hodgePairing D y (a + b) c = hodgePairing D y a c + hodgePairing D y b c := by
  simp [hodgePairing, add_dotProduct]
theorem hodge_pairing_add_right (D : Datum2) (y a b c : Vec2 D.n ℝ) : hodgePairing D y a (b + c) = hodgePairing D y a b + hodgePairing D y a c := by
  simp [hodgePairing, Matrix.mulVec_add, dotProduct_add]
theorem hodge_pairing_sub_left (D : Datum2) (y a b c : Vec2 D.n ℝ) : hodgePairing D y (a - b) c = hodgePairing D y a c - hodgePairing D y b c := by
  simp [hodgePairing, sub_dotProduct]
theorem hodge_pairing_sub_right (D : Datum2) (y a b c : Vec2 D.n ℝ) : hodgePairing D y a (b - c) = hodgePairing D y a b - hodgePairing D y a c := by
  simp [hodgePairing, Matrix.mulVec_sub, dotProduct_sub]

theorem hodge_ad_self_le (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (w : Vec2 D.n ℝ) :
    hodgePairing D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) ≤ hodgePairing D y w w := by
  have hadj : ∀ a b, hodgePairing D y (ad D.L ℝ y *ᵥ a) b = -hodgePairing D y a (ad D.L ℝ y *ᵥ b) := by
    intro a b
    have := hodge_pairing_ad_adjoint D hy y a b
    rwa [cartan_involution_fixes_self] at this
  have finiteness_branch_of_auxiliary_results := ad_cube_mulVec D hy w
  have hneg : ∀ a b, hodgePairing D y a (-b) = -hodgePairing D y a b := fun a b => by simp [hodgePairing, Matrix.mulVec_neg]
  have h1 : hodgePairing D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) =
      -hodgePairing D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := hadj w (ad D.L ℝ y *ᵥ w)
  have h2 : hodgePairing D y (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) =
      -hodgePairing D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [hadj (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)), finiteness_branch_of_auxiliary_results, hneg, neg_neg, h1]
  have h3 := hodge_pairing_self_nonneg D hy (w + ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  rw [hodge_pairing_add_left, hodge_pairing_add_right, hodge_pairing_add_right, h2,
    hodge_pairing_symm D hy (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) w] at h3
  rw [h1]
  linarith

theorem killing_pairing_le_of_product_le (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (a b : Vec2 D.n ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : hodgePairing D y a a * hodgePairing D y b b ≤ s ^ 2) : killingPairing2 D a b ≤ s := by
  have h1 := (killing_sq_le_hodge_product2 D hy a b).trans h
  nlinarith

theorem hodge_pairing_change_point (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (x w : Vec2 D.n ℝ) :
    hodgePairing D x w w ≤ (1 + 4 * √(hodgePairing D y (x - y) (x - y)) + 2 * hodgePairing D y (x - y) (x - y)) * hodgePairing D y w w := by
  set d := hodgePairing D y (x - y) (x - y)
  set s := hodgePairing D y w w
  have hd : 0 ≤ d := hodge_pairing_self_nonneg D hy _
  have hs : 0 ≤ s := hodge_pairing_self_nonneg D hy _
  have hx : ad D.L ℝ x = ad D.L ℝ y + ad D.L ℝ (x - y) := by rw [← ad_add5]; congr 1; abel
  set a := ad D.L ℝ y *ᵥ w
  set b := ad D.L ℝ (x - y) *ᵥ w
  have hxw : ad D.L ℝ x *ᵥ w = a + b := by rw [hx, Matrix.add_mulVec]
  have ha : hodgePairing D y a a ≤ s := hodge_ad_self_le D hy w
  have hb : hodgePairing D y b b ≤ d * s := hodge_ad_bound D hy (x - y) w
  have ha0 : 0 ≤ hodgePairing D y a a := hodge_pairing_self_nonneg D hy _
  have hFormBNonneg : 0 ≤ hodgePairing D y b b := hodge_pairing_self_nonneg D hy _
  have hSqrtDNonneg : 0 ≤ √d := Real.sqrt_nonneg d
  have hsq : √d ^ 2 = d := Real.sq_sqrt hd
  have hab : killingPairing2 D a b ≤ s * √d := by
    apply killing_pairing_le_of_product_le D hy a b (by positivity)
    calc hodgePairing D y a a * hodgePairing D y b b ≤ s * (d * s) := mul_le_mul ha hb hFormBNonneg hs
      _ = (s * √d) ^ 2 := by rw [mul_pow, hsq]; ring
  have hFormBLeDS : killingPairing2 D b b ≤ d * s := by
    apply killing_pairing_le_of_product_le D hy b b (by positivity)
    calc hodgePairing D y b b * hodgePairing D y b b ≤ (d * s) * (d * s) := mul_le_mul hb hb hFormBNonneg (by positivity)
      _ = (d * s) ^ 2 := by ring
  have hy' := hodge_pairing_self_eq_killing D y w
  have hx' := hodge_pairing_self_eq_killing D x w
  rw [hxw, killing_pairing_add_left, killing_pairing_add_right, killing_pairing_add_right, killing_pairing_symm D b a] at hx'
  have : hodgePairing D x w w = s + 2 * (2 * killingPairing2 D a b + killingPairing2 D b b) := by
    rw [hx']
    have : s = -killingPairing2 D w w + 2 * killingPairing2 D a a := hy'
    rw [this]
    ring
  rw [this]
  nlinarith

theorem ad_int_cast (D : Datum2) (v : Vec2 D.n ℤ) : ad D.L ℝ (intVecToReal3 v) = intMatToReal (ad D.L ℤ v) := by
  ext p q
  simp only [ad, intVecToReal3, intMatToReal, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

theorem int_mat_cast_mul {m : ℕ} (A B : SquareMatrix m ℤ) : intMatToReal (A * B) = intMatToReal A * intMatToReal B := by
  ext i j
  simp only [intMatToReal, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem conj_ad_of_generators (D : Datum2) (g : SquareMatrix D.n ℝ) (h : ∀ i, g * structureMatrix2 D i = ad D.L ℝ (g *ᵥ Pi.single i 1) * g)
    (x : Vec2 D.n ℝ) : g * ad D.L ℝ x = ad D.L ℝ (g *ᵥ x) * g := by
  have hx : g *ᵥ x = ∑ i, x i • (g *ᵥ Pi.single i 1) := by
    ext k
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]
  have hsum : ∀ (f : Fin D.n → Vec2 D.n ℝ), ad D.L ℝ (∑ i, f i) = ∑ i, ad D.L ℝ (f i) := by
    intro f
    simp only [ad_eq_sum_structure, Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [hx, hsum, ad_eq_sum_structure D x, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, h i, ad_smul8, smul_mul_assoc]

theorem cast_conj_ad_of_int (D : Datum2) (γ : IntGL D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (x : Vec2 D.n ℝ) :
    intMatToReal γ.1 * ad D.L ℝ x = ad D.L ℝ (intMatToReal γ.1 *ᵥ x) * intMatToReal γ.1 := by
  apply conj_ad_of_generators
  intro i
  have hi := congrArg intMatToReal (h (Pi.single i 1))
  have e1 : structureMatrix2 D i = ad D.L ℝ (intVecToReal3 (Pi.single i 1)) := by
    rw [ad_int_cast]
    ext p q
    simp [structureMatrix2, intMatToReal, ad, Pi.single_apply, Matrix.sum_apply]
  have e2 : intMatToReal γ.1 *ᵥ Pi.single i 1 = intVecToReal3 (γ.1 *ᵥ Pi.single i 1) := by
    rw [int_vec_cast_mulVec]
    congr 1
    ext k
    simp [intVecToReal3, Pi.single_apply]
  rw [e1, e2, ad_int_cast, ad_int_cast]
  rw [← int_mat_cast_mul, ← int_mat_cast_mul, hi]

theorem int_mat_cast_inv {m : ℕ} (γ : IntGL m) : intMatToReal γ.1 * intMatToReal (γ⁻¹).1 = 1 ∧ intMatToReal (γ⁻¹).1 * intMatToReal γ.1 = 1 := by
  constructor
  · rw [← int_mat_cast_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; simp [intMatToReal]
  · rw [← int_mat_cast_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp [intMatToReal]

theorem killing_pairing_gamma_invariant (D : Datum2) (γ : IntGL D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (a b : Vec2 D.n ℝ) :
    killingPairing2 D (intMatToReal γ.1 *ᵥ a) (intMatToReal γ.1 *ᵥ b) = killingPairing2 D a b := by
  obtain ⟨h1, h2⟩ := int_mat_cast_inv γ
  set g := intMatToReal γ.1
  set g' := intMatToReal (γ⁻¹).1
  have hc : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g' := by
    intro x
    rw [cast_conj_ad_of_int D γ h x, mul_assoc, h1, mul_one]
  rw [killing_pairing_eq_trace, killing_pairing_eq_trace, hc, hc]
  have e : g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by
    calc g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * ad D.L ℝ a * (g' * g) * ad D.L ℝ b * g' := by
          simp only [mul_assoc]
      _ = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by rw [h2, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, h2, one_mul]

theorem hodge_pairing_gamma_equivariant (D : Datum2) (γ : IntGL D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (y v : Vec2 D.n ℝ) :
    hodgePairing D (intMatToReal γ.1 *ᵥ y) (intMatToReal γ.1 *ᵥ v) (intMatToReal γ.1 *ᵥ v) = hodgePairing D y v v := by
  rw [hodge_pairing_self_eq_killing, hodge_pairing_self_eq_killing]
  have e : ad D.L ℝ (intMatToReal γ.1 *ᵥ y) *ᵥ (intMatToReal γ.1 *ᵥ v) = intMatToReal γ.1 *ᵥ (ad D.L ℝ y *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cast_conj_ad_of_int D γ h y]
  rw [e, killing_pairing_gamma_invariant D γ h, killing_pairing_gamma_invariant D γ h]

theorem hodge_pairing_gamma_comparison (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (γ : IntGL D.n)
    (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (v : Vec2 D.n ℝ) :
    hodgePairing D y v v ≤ (1 + 4 * √(hodgePairing D y (intMatToReal γ.1 *ᵥ y - y) (intMatToReal γ.1 *ᵥ y - y)) +
      2 * hodgePairing D y (intMatToReal γ.1 *ᵥ y - y) (intMatToReal γ.1 *ᵥ y - y)) * hodgePairing D y (intMatToReal γ.1 *ᵥ v) (intMatToReal γ.1 *ᵥ v) := by
  have := hodge_pairing_change_point D hy (intMatToReal γ.1 *ᵥ y) (intMatToReal γ.1 *ᵥ v)
  rwa [hodge_pairing_gamma_equivariant D γ h] at this

theorem congruence_mem_spec (D : Datum2) {M : ℕ} {γ : IntGL D.n} (hγ : γ ∈ D.level2 M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ sameValueAt M γ.1 1 := by
  induction hγ using Subgroup.closure_induction with
  | mem g hg => exact ⟨hg.1.1, hg.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul g k _ _ hg hk =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, mul_assoc, hk.1 x, ← mul_assoc, hg.1, mul_assoc, Matrix.mulVec_mulVec]
    · have e : (g * k).1 - 1 = g.1 * (k.1 - 1) + (g.1 - 1) := by rw [Units.val_mul]; noncomm_ring
      rw [e, Matrix.add_apply, Matrix.mul_apply]
      exact dvd_add (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hk.2 l j) _) (hg.2 i j)
  | inv g _ hg =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · have h1 : g.1 * (g⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hx := hg.1 ((g⁻¹).1 *ᵥ x)
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at hx
      calc (g⁻¹).1 * ad D.L ℤ x = (g⁻¹).1 * (ad D.L ℤ x * g.1) * (g⁻¹).1 := by
            rw [mul_assoc, mul_assoc, h1, mul_one]
        _ = (g⁻¹).1 * (g.1 * ad D.L ℤ ((g⁻¹).1 *ᵥ x)) * (g⁻¹).1 := by rw [hx]
        _ = ad D.L ℤ ((g⁻¹).1 *ᵥ x) * (g⁻¹).1 := by simp only [← mul_assoc]; rw [h2, one_mul]
    · have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have e : (g⁻¹).1 - 1 = -((g⁻¹).1 * (g.1 - 1)) := by rw [mul_sub, h2, mul_one]; abel
      rw [e, Matrix.neg_apply, Matrix.mul_apply, dvd_neg]
      exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hg.2 l j) _

theorem hodge_pairing_smul (D : Datum2) (y v : Vec2 D.n ℝ) (t : ℝ) : hodgePairing D y (t • v) (t • v) = t ^ 2 * hodgePairing D y v v := by
  simp [hodgePairing, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

theorem hodge_pairing_neg (D : Datum2) (y v : Vec2 D.n ℝ) : hodgePairing D y (-v) (-v) = hodgePairing D y v v := by
  simp [hodgePairing, Matrix.mulVec_neg]

theorem hodge_pairing_sub_le (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (a b : Vec2 D.n ℝ) :
    hodgePairing D y (a - b) (a - b) ≤ 2 * hodgePairing D y a a + 2 * hodgePairing D y b b := by
  have h := hodge_pairing_self_nonneg D hy (a + b)
  have e1 : hodgePairing D y (a + b) (a + b) = hodgePairing D y a a + 2 * hodgePairing D y a b + hodgePairing D y b b := by
    rw [hodge_pairing_add_left, hodge_pairing_add_right, hodge_pairing_add_right, hodge_pairing_symm D hy b a]; ring
  have e2 : hodgePairing D y (a - b) (a - b) = hodgePairing D y a a - 2 * hodgePairing D y a b + hodgePairing D y b b := by
    rw [hodge_pairing_sub_left, hodge_pairing_sub_right, hodge_pairing_sub_right, hodge_pairing_symm D hy b a]; ring
  rw [e2]
  rw [e1] at h
  have := hodge_pairing_self_nonneg D hy a
  have := hodge_pairing_self_nonneg D hy b
  linarith

theorem sqrt_linear_bound (d : ℝ) (hd : 0 ≤ d) : 1 + 4 * √d + 2 * d ≤ 3 + 4 * d := by
  have h := Real.sq_sqrt hd
  have h0 := Real.sqrt_nonneg d
  nlinarith [sq_nonneg (√d - 1)]

theorem hodge_pairing_gamma_quartic_bound (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : IntGL D.n} (hγ : γ ∈ D.level2 M)
    (u : Vec2 D.n ℝ) : hodgePairing D y (intMatToReal γ.1 *ᵥ u) (intMatToReal γ.1 *ᵥ u) ≤
      16 * (1 + hodgePairing D y (intMatToReal γ.1 *ᵥ y - y) (intMatToReal γ.1 *ᵥ y - y)) ^ 2 * hodgePairing D y u u := by
  set d := hodgePairing D y (intMatToReal γ.1 *ᵥ y - y) (intMatToReal γ.1 *ᵥ y - y)
  have hd : 0 ≤ d := hodge_pairing_self_nonneg D hy _
  have hA := (congruence_mem_spec D hγ).1
  have hA' := (congruence_mem_spec D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := int_mat_cast_inv γ
  set d' := hodgePairing D y (intMatToReal (γ⁻¹).1 *ᵥ y - y) (intMatToReal (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := hodge_pairing_self_nonneg D hy _
  have hinv := hodge_pairing_gamma_comparison D hy γ hA (intMatToReal (γ⁻¹).1 *ᵥ y - y)
  have e : intMatToReal γ.1 *ᵥ (intMatToReal (γ⁻¹).1 *ᵥ y - y) = -(intMatToReal γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, hodge_pairing_neg] at hinv
  have hF := sqrt_linear_bound d hd
  have hdPrimeBound : d' ≤ (3 + 4 * d) * d := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have hInvSqLe := hodge_pairing_gamma_comparison D hy γ⁻¹ hA' (intMatToReal γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at hInvSqLe
  have hF' := sqrt_linear_bound d' hd'
  have hu := hodge_pairing_self_nonneg D hy u
  have hGammaFormBound : hodgePairing D y (intMatToReal γ.1 *ᵥ u) (intMatToReal γ.1 *ᵥ u) ≤ (3 + 4 * d') * hodgePairing D y u u :=
    hInvSqLe.trans (mul_le_mul_of_nonneg_right hF' hu)
  have : 3 + 4 * d' ≤ 16 * (1 + d) ^ 2 := by nlinarith
  exact hGammaFormBound.trans (mul_le_mul_of_nonneg_right this hu)

theorem int_mat_cast_sub_one {m : ℕ} (A : SquareMatrix m ℤ) : intMatToReal (A - 1) = intMatToReal A - 1 := by
  ext i j
  simp [intMatToReal, Matrix.one_apply]

theorem level_le_displacement_bound (N : ℕ) (D : Datum2) (X : ℕ) (hn : D.n ≤ N) (hS : isIrreducibleDatum D) (hX : |(killingMatrix2 D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : Vec2 D.n ℝ) (hT : IsReduced2 D Z y) (γ : IntGL D.n) (hγ : γ ∈ D.level2 M) (hNonzero : γ ≠ 1) :
    (M : ℝ) ≤ (X + Z + 2) ^ (N * N + N + 8) * (1 + domainSeparation D y (act2 γ y)) ^ (N * N + N + 8) := by
  obtain ⟨P, hP⟩ := exists_reduced_basis_hodge_bound N D X hn hS hX Z y hT
  have hy := hT.1
  have hLattice8 : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * hodgePairing D y (intVecToReal3 a) (intVecToReal3 a) := by
    intro a ha
    have := hT.2 a ha
    rw [cast_cast_eq_int_vec] at this
    exact this
  set b : ℝ := X + Z + 2
  set d := domainSeparation D y (act2 γ y)
  have hDDef : d = hodgePairing D y (intMatToReal γ.1 *ᵥ y - y) (intMatToReal γ.1 *ᵥ y - y) := rfl
  have hd : 0 ≤ d := hodge_pairing_self_nonneg D hy _
  have hXNonneg16 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hZNonneg10 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  have hZLe7 : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  rcases Nat.eq_zero_or_pos M with hMZero | hMPos
  · rw [hMZero, Nat.cast_zero]; positivity
  have hGamma17 := (congruence_mem_spec D hγ).2
  set G : SquareMatrix D.n ℤ := γ.1 - 1
  obtain ⟨i, hi⟩ : ∃ i, G *ᵥ matrixColumn P.1 i ≠ 0 := by
    by_contra hEq40
    push_neg at hEq40
    apply hNonzero
    have hGTimesPZero : G * P.1 = 0 := by
      ext k i
      have := congrFun (hEq40 i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, matrixColumn] using this
    have hG : G = 0 := by
      have : G = G * P.1 * (P⁻¹).1 := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [this, hGTimesPZero, zero_mul]
    apply Units.ext
    rw [Units.val_one]
    exact sub_eq_zero.mp hG
  set v := matrixColumn P.1 i
  set w := G *ᵥ v
  have hMDvdEntries : ∀ k, (M : ℤ) ∣ w k := by
    intro k
    simp only [w, Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hGamma17 k j) _
  set a : Fin D.n → ℤ := fun k => w k / M
  have hwa : intVecToReal3 w = (M : ℝ) • intVecToReal3 a := by
    ext k
    simp only [intVecToReal3, Pi.smul_apply, smul_eq_mul, a]
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.mul_ediv_cancel' (hMDvdEntries k)]
  have ha0 : a ≠ 0 := by
    intro h
    apply hi
    ext k
    have := Int.mul_ediv_cancel' (hMDvdEntries k)
    have hk := congrFun h k
    simp only [a, Pi.zero_apply] at hk
    rw [hk, mul_zero] at this
    simp [w, ← this]
  have hw1 := hLattice8 a ha0
  have hwv : intVecToReal3 w = intMatToReal γ.1 *ᵥ intVecToReal3 v - intVecToReal3 v := by
    rw [int_vec_cast_mulVec, int_mat_cast_sub_one, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hWitness : hodgePairing D y (intVecToReal3 v) (intVecToReal3 v) ≤ b ^ (N * N + N + 1) := by
    have := hP i
    rw [cast_cast_eq_int_vec] at this
    exact this
  have hFormVNonneg := hodge_pairing_self_nonneg D hy (intVecToReal3 v)
  have hGammaFormEstimate := hodge_pairing_gamma_quartic_bound D hy hγ (intVecToReal3 v)
  rw [← hDDef] at hGammaFormEstimate
  have hFormPairEstimate := hodge_pairing_sub_le D hy (intMatToReal γ.1 *ᵥ intVecToReal3 v) (intVecToReal3 v)
  rw [← hwv, hwa, hodge_pairing_smul] at hFormPairEstimate
  set q := hodgePairing D y (intVecToReal3 a) (intVecToReal3 a)
  have hQNonneg : 0 ≤ q := hodge_pairing_self_nonneg D hy _
  have hOneLeM : (1 : ℝ) ≤ M := by exact_mod_cast hMPos
  have hbe : (0 : ℝ) ≤ b ^ (N * N + N + 1) := by positivity
  have hOneLeOneAddDSq : (1 : ℝ) ≤ (1 + d) ^ 2 := by nlinarith
  have hM2 : (M : ℝ) ^ 2 * q ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) := by
    have h1 : hodgePairing D y (intMatToReal γ.1 *ᵥ intVecToReal3 v) (intMatToReal γ.1 *ᵥ intVecToReal3 v) ≤ 16 * (1 + d) ^ 2 * b ^ (N * N + N + 1) :=
      hGammaFormEstimate.trans (mul_le_mul_of_nonneg_left hWitness (by positivity))
    nlinarith
  have hM3 : (M : ℝ) ^ 2 ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := by
    have : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (Z * q) := le_mul_of_one_le_right (by positivity) hw1
    nlinarith
  have hMLeSq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hThirtyFourLeBPowSix : (34 : ℝ) ≤ b ^ 6 := by
    have : (2 : ℝ) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by norm_num) h2b 6
    norm_num at this
    linarith
  have hfin : (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := by
    calc (M : ℝ) ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := hMLeSq.trans hM3
      _ ≤ b ^ 6 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * b := by gcongr
      _ = b ^ (N * N + N + 8) * (1 + d) ^ 2 := by ring
  calc (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := hfin
    _ ≤ b ^ (N * N + N + 8) * (1 + d) ^ (N * N + N + 8) := by
        gcongr
        · linarith
        · omega

def entriesDvd {m : ℕ} (d : ℤ) (A : SquareMatrix m ℤ) : Prop := ∀ i j, d ∣ A i j

theorem entries_dvd_add {m : ℕ} {d : ℤ} {A B : SquareMatrix m ℤ} (hA : entriesDvd d A) (hB : entriesDvd d B) : entriesDvd d (A + B) :=
  fun i j => by rw [Matrix.add_apply]; exact dvd_add (hA i j) (hB i j)
theorem entries_dvd_neg {m : ℕ} {d : ℤ} {A : SquareMatrix m ℤ} (hA : entriesDvd d A) : entriesDvd d (-A) :=
  fun i j => by rw [Matrix.neg_apply]; exact (hA i j).neg_right
theorem entries_dvd_mul {m : ℕ} {d e : ℤ} {A B : SquareMatrix m ℤ} (hA : entriesDvd d A) (hB : entriesDvd e B) : entriesDvd (d * e) (A * B) :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => mul_dvd_mul (hA i k) (hB k j)
theorem entries_dvd_of_dvd {m : ℕ} {d e : ℤ} {A : SquareMatrix m ℤ} (h : d ∣ e) (hA : entriesDvd e A) : entriesDvd d A :=
  fun i j => h.trans (hA i j)
theorem entries_dvd_smul {m : ℕ} {d : ℤ} {A : SquareMatrix m ℤ} (c : ℤ) (hA : entriesDvd d A) : entriesDvd d (c • A) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (hA i j) c

theorem binomial_remainder_dvd_sq {m : ℕ} {d : ℤ} {X : SquareMatrix m ℤ} (hX : entriesDvd d X) (q : ℕ) :
    entriesDvd (d ^ 2) ((1 + X) ^ q - 1 - (q : ℤ) • X) := by
  induction q with
  | zero => intro i j; simp
  | succ q ih =>
    have e : (1 + X) ^ (q + 1) - 1 - ((q + 1 : ℕ) : ℤ) • X =
        (1 + X) * ((1 + X) ^ q - 1 - (q : ℤ) • X) + (q : ℤ) • (X * X) := by
      rw [pow_succ']
      push_cast
      simp only [add_smul, one_smul, mul_sub, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        smul_add]
      abel
    rw [e]
    refine entries_dvd_add ?_ (entries_dvd_smul _ (by rw [sq]; exact entries_dvd_mul hX hX))
    have h1 : entriesDvd (1 : ℤ) (1 + X) := fun i j => one_dvd _
    simpa using entries_dvd_mul h1 ih

theorem eq_zero_of_dvd_all_three_pow {m : ℕ} {X : SquareMatrix m ℤ} (h : ∀ t : ℕ, entriesDvd (3 ^ t) X) : X = 0 := by
  ext i j
  have hd := h (X i j).natAbs i j
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_pow]
  exact Nat.lt_pow_self (by norm_num)

theorem three_pow_dvd_succ_of_torsion {m : ℕ} {X : SquareMatrix m ℤ} {t : ℕ} (ht : 1 ≤ t) (hX : entriesDvd (3 ^ t) X) (q : ℕ)
    (hq : (1 + X) ^ q = 1) (hq3 : q.Coprime 3 ∨ q = 3) : entriesDvd (3 ^ (t + 1)) X := by
  intro i j
  obtain ⟨h, hh⟩ := hX i j
  have hThreeDvdPow : (3 : ℤ) ∣ 3 ^ t := dvd_pow_self 3 (by omega)
  have hThreePowNeZero : (3 : ℤ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  suffices (3 : ℤ) ∣ h by
    obtain ⟨k, hk⟩ := this
    rw [hh, hk, pow_succ]
    exact ⟨k, by ring⟩
  rcases hq3 with hLower33 | rfl
  · have hR := binomial_remainder_dvd_sq hX q i j
    rw [hq] at hR
    have e : ((1 : SquareMatrix m ℤ) - 1 - (q : ℤ) • X) i j = -(q * X i j) := by
      rw [sub_self, zero_sub, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [e, dvd_neg, hh, ← pow_mul, show t * 2 = t + t by ring, pow_add,
      show (q : ℤ) * (3 ^ t * h) = 3 ^ t * (q * h) by ring] at hR
    have h2 := (mul_dvd_mul_iff_left hThreePowNeZero).mp hR
    have h3 : (3 : ℤ) ∣ q * h := hThreeDvdPow.trans h2
    rcases Int.prime_three.dvd_or_dvd h3 with h4 | h4
    · exfalso
      have h5 : (3 : ℕ) ∣ q := by exact_mod_cast h4
      have hCoprimeOfDvd := Nat.Coprime.coprime_dvd_left h5 hLower33
      norm_num at hCoprimeOfDvd
    · exact h4
  · have hSkew2 : (1 + X) ^ 3 = 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X := by
      simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_one]
      module
    rw [hSkew2] at hq
    have hq' : (3 : ℤ) • X = -((3 : ℤ) • (X * X) + X * X * X) := by
      rw [← sub_eq_zero]
      have : 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X - 1 = 0 := by rw [hq, sub_self]
      rw [← this]
      abel
    have hPowDvdSquare : entriesDvd (3 ^ (t + t)) (X * X) := by rw [pow_add]; exact entries_dvd_mul hX hX
    have hPowDvdThreeSmulSquare : entriesDvd (3 ^ (t + 2)) ((3 : ℤ) • (X * X)) := by
      intro a b
      rw [Matrix.smul_apply, smul_eq_mul]
      have : (3 : ℤ) ^ (t + 2) ∣ 3 * 3 ^ (t + t) := by
        rw [← pow_succ']
        exact pow_dvd_pow 3 (by omega)
      exact this.trans (mul_dvd_mul_left 3 (hPowDvdSquare a b))
    have hPowDvdCube : entriesDvd (3 ^ (t + 2)) (X * X * X) := by
      have := entries_dvd_mul hPowDvdSquare hX
      refine entries_dvd_of_dvd ?_ this
      rw [← pow_add]
      exact pow_dvd_pow 3 (by omega)
    have hsum := (entries_dvd_neg (entries_dvd_add hPowDvdThreeSmulSquare hPowDvdCube)) i j
    rw [← hq', Matrix.smul_apply, smul_eq_mul, hh, pow_succ, pow_succ,
      show (3 : ℤ) * (3 ^ t * h) = (3 ^ t * 3) * h by ring] at hsum
    exact (mul_dvd_mul_iff_left (mul_ne_zero hThreePowNeZero (by norm_num))).mp hsum

theorem eq_zero_of_torsion_level_three {m : ℕ} {X : SquareMatrix m ℤ} (hX : entriesDvd 3 X) (q : ℕ) (hq : (1 + X) ^ q = 1)
    (hq3 : q.Coprime 3 ∨ q = 3) : X = 0 := by
  apply eq_zero_of_dvd_all_three_pow
  intro t
  induction t with
  | zero => intro i j; simp
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simpa using hX
    · exact three_pow_dvd_succ_of_torsion h ih q hq hq3

theorem pow_sub_one_dvd_three {m : ℕ} {X : SquareMatrix m ℤ} (hX : entriesDvd 3 X) (k : ℕ) : entriesDvd 3 ((1 + X) ^ k - 1) := by
  have h := binomial_remainder_dvd_sq hX k
  have : (1 + X) ^ k - 1 = ((1 + X) ^ k - 1 - (k : ℤ) • X) + (k : ℤ) • X := by abel
  rw [this]
  exact entries_dvd_add (entries_dvd_of_dvd (dvd_pow_self 3 (by norm_num)) h) (entries_dvd_smul _ hX)

theorem eq_one_of_torsion_level_three {m : ℕ} (g : SquareMatrix m ℤ) (hg : entriesDvd 3 (g - 1)) (k : ℕ) (hk : 0 < k) (hgk : g ^ k = 1) : g = 1 := by
  have hX : ∀ j, entriesDvd 3 ((1 + (g ^ j - 1)) - 1) := by
    intro j
    have e : g ^ j = (1 + (g - 1)) ^ j := by abel_nf
    rw [add_sub_cancel, e]
    exact pow_sub_one_dvd_three hg j
  have hX' : ∀ j, entriesDvd 3 (g ^ j - 1) := fun j => by simpa using hX j
  obtain ⟨s, r, hr, hKFactorization⟩ : ∃ s r, r.Coprime 3 ∧ k = 3 ^ s * r :=
    ⟨k.factorization 3, k / 3 ^ k.factorization 3,
      Nat.coprime_ordCompl Nat.prime_three hk.ne' |>.symm, (Nat.ordProj_mul_ordCompl_eq_self k 3).symm⟩
  subst hKFactorization
  have h1 : g ^ (3 ^ s) = 1 := by
    have hm := eq_zero_of_torsion_level_three (hX' (3 ^ s)) r (by rw [add_sub_cancel, ← pow_mul, hgk]) (Or.inl hr)
    exact sub_eq_zero.mp hm
  clear hgk hk
  induction s with
  | zero => simpa using h1
  | succ s ih =>
    apply ih
    have hm := eq_zero_of_torsion_level_three (hX' (3 ^ s)) 3 (by rw [add_sub_cancel, ← pow_mul, ← pow_succ, h1]) (Or.inr rfl)
    exact sub_eq_zero.mp hm

theorem schur_complement_pos_def2 {m : ℕ} (Q : SquareMatrix (m + 1) ℝ) (hQ : Q.PosDef) :
    (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).PosDef ∧
    Q.det = Q 0 0 * (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).det := by
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have hPos50 : ∀ v, v ≠ 0 → 0 < quadForm4 Q v := fun v hWitness => by
      have := hQ.dotProduct_mulVec_pos hWitness
      simpa [quadForm4] using this
    set l := Q 0 0 with hl
    have hlPos : 0 < l := hQ.diag_pos
    set Q' : SquareMatrix m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have hComplete2 : ∀ (t : ℝ) (w : Fin m → ℝ), quadForm4 Q (Fin.cons t w) = l * (t + β w) ^ 2 + quadForm4 Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have hBounds2 : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [hBounds2, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [quadForm4, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have hQPrimeHermitian : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have hQPrimePosDef : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hQPrimeHermitian fun w hw => ?_
      have hNonzero : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := hPos50 _ hNonzero
      rw [hComplete2] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [quadForm4] using h1
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    refine ⟨hQPrimePosDef, ?_⟩
    have hDet17 : Q.det = l * Q'.det := by
        let E : SquareMatrix (m + 1) ℝ := Matrix.of fun i j =>
          if j = 0 then (if i = 0 then 1 else -(Q i 0 / l)) else (if i = j then 1 else 0)
        have hE : E.det = 1 := by
          rw [← Matrix.det_transpose, det_eq_of_first_column_zero _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
          have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
            ext i j
            simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
          rw [hsub]
          simp [E]
        have hDet16 : (E * Q).det = l * Q'.det := by
          rw [det_eq_of_first_column_zero]
          · congr 1
            · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
            · congr 1
              ext i j
              simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
              ring
          · intro i
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
            field_simp
            ring
        rw [← hDet16, Matrix.det_mul E Q, hE, one_mul]
    exact hDet17

theorem hadamard_det_le_diag_prod : ∀ m : ℕ, ∀ G : SquareMatrix m ℝ, G.PosDef → G.det ≤ ∏ i, G i i := by
  intro m
  induction m with
  | zero => intro G _; simp
  | succ m ih =>
    intro G hG
    obtain ⟨hpd, hDet17⟩ := schur_complement_pos_def2 G hG
    have hsym : ∀ i j, G i j = G j i := fun i j => by
      have := hG.isHermitian.apply i j
      simpa using this.symm
    have hl : 0 < G 0 0 := hG.diag_pos
    rw [hDet17, Fin.prod_univ_succ]
    apply mul_le_mul_of_nonneg_left _ hl.le
    refine (ih _ hpd).trans (Finset.prod_le_prod₀ (fun i _ => hpd.diag_pos.le) (fun i _ => ?_))
    simp only [Matrix.of_apply]
    rw [hsym i.succ 0]
    have : 0 ≤ G 0 i.succ * G 0 i.succ / G 0 0 := div_nonneg (mul_self_nonneg _) hl.le
    linarith

theorem inverse_coordinates_bound (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (hDetOne6 : 1 ≤ (D.twistedKillingForm y).det) (P : IntGL D.n) {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hP : ∀ j, hodgePairing D y (intVecToReal3 (matrixColumn P.1 j)) (intVecToReal3 (matrixColumn P.1 j)) ≤ T)
    (v : Fin D.n → ℤ) (hWitness : hodgePairing D y (intVecToReal3 v) (intVecToReal3 v) ≤ R) (i : Fin D.n) :
    |((((P⁻¹).1 *ᵥ v) i : ℤ) : ℝ)| ≤ (R + T) ^ D.n := by
  set a := (P⁻¹).1 *ᵥ v with ha
  have hPa : P.1 *ᵥ a = v := by
    rw [ha, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  set U := P.1.updateCol i v with hUDef2
  have hU : U.det = P.1.det * a i := by
    rw [hUDef2, ← Matrix.cramer_apply, ← hPa, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul]
    have : (P.1.det • (1 : SquareMatrix D.n ℤ)) *ᵥ a = P.1.det • a := by
      ext k
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    rw [this, Pi.smul_apply, smul_eq_mul]
  have hdP : P.1.det ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (gl_det_isUnit P) with h1 | h1 <;> simp [h1]
  have hai : a i ^ 2 = U.det ^ 2 := by rw [hU, mul_pow, hdP, one_mul]
  have hRT : 0 ≤ R + T := by linarith
  have hbound : ((U.det : ℤ) : ℝ) ^ 2 ≤ (R + T) ^ D.n := by
    by_cases h0 : U.det = 0
    · rw [h0]; simp; positivity
    · set realMatrix := intMatToReal U
      have hdU : realMatrix.det = (U.det : ℝ) := cast_det_eq U
      have hinj : Function.Injective realMatrix.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det realMatrix).mpr (isUnit_iff_ne_zero.mpr (by rw [hdU]; exact_mod_cast h0)))
      have hG := (hodge_form_pos_def_of_mem D hy).conjTranspose_mul_mul_same hinj
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hG
      have hH := hadamard_det_le_diag_prod D.n _ hG
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdU] at hH
      have hdiag : ∀ j, (realMatrixᵀ * D.twistedKillingForm y * realMatrix) j j ≤ R + T := by
        intro j
        have e : (realMatrixᵀ * D.twistedKillingForm y * realMatrix) j j = hodgePairing D y (realMatrix *ᵥ Pi.single j 1) (realMatrix *ᵥ Pi.single j 1) := by
          rw [hodgePairing, ← quadForm4, ← quad_form_conj]
          simp [quadForm4, Matrix.mulVec_single_one]
        have e2 : realMatrix *ᵥ Pi.single j 1 = if j = i then intVecToReal3 v else intVecToReal3 (matrixColumn P.1 j) := by
          ext k
          simp only [realMatrix, Matrix.mulVec_single_one, Matrix.col_apply, intMatToReal, Matrix.map_apply, hUDef2,
            Matrix.updateCol_apply]
          split_ifs <;> simp [intVecToReal3, matrixColumn]
        rw [e, e2]
        split_ifs
        · linarith
        · linarith [hP j]
      have hDiagProductLe : ∏ j, (realMatrixᵀ * D.twistedKillingForm y * realMatrix) j j ≤ (R + T) ^ D.n := by
        calc ∏ j, (realMatrixᵀ * D.twistedKillingForm y * realMatrix) j j ≤ ∏ _j : Fin D.n, (R + T) :=
              Finset.prod_le_prod₀ (fun j _ => hG.diag_pos.le) (fun j _ => hdiag j)
          _ = (R + T) ^ D.n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsq : (0 : ℝ) ≤ (U.det : ℝ) ^ 2 := sq_nonneg _
      nlinarith
  have habs : |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := by
    have h1 : |a i| ≤ |a i| ^ 2 := Int.le_self_sq _
    rw [sq_abs] at h1
    have h2 : ((|a i| : ℤ) : ℝ) ≤ ((a i ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  calc |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := habs
    _ = ((U.det : ℤ) : ℝ) ^ 2 := by exact_mod_cast hai
    _ ≤ (R + T) ^ D.n := hbound

theorem hodge_pairing_near_gamma_bound (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : IntGL D.n} (hγ : γ ∈ D.level2 M)
    {δ : ℝ} (hDeltaNonneg : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : hodgePairing D y (intMatToReal γ.1 *ᵥ y - y) (intMatToReal γ.1 *ᵥ y - y) ≤ δ) (u : Vec2 D.n ℝ) :
    hodgePairing D y (intMatToReal γ.1 *ᵥ u) (intMatToReal γ.1 *ᵥ u) ≤ (1 + 26 * √δ) * hodgePairing D y u u := by
  set d := hodgePairing D y (intMatToReal γ.1 *ᵥ y - y) (intMatToReal γ.1 *ᵥ y - y)
  have hdNonneg : 0 ≤ d := hodge_pairing_self_nonneg D hy _
  have hA := (congruence_mem_spec D hγ).1
  have hA' := (congruence_mem_spec D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := int_mat_cast_inv γ
  set d' := hodgePairing D y (intMatToReal (γ⁻¹).1 *ᵥ y - y) (intMatToReal (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := hodge_pairing_self_nonneg D hy _
  have hinv := hodge_pairing_gamma_comparison D hy γ hA (intMatToReal (γ⁻¹).1 *ᵥ y - y)
  have e : intMatToReal γ.1 *ᵥ (intMatToReal (γ⁻¹).1 *ᵥ y - y) = -(intMatToReal γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, hodge_pairing_neg] at hinv
  have hF := sqrt_linear_bound d hdNonneg
  have hdPrimeBound : d' ≤ 7 * δ := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have hInvSqLe := hodge_pairing_gamma_comparison D hy γ⁻¹ hA' (intMatToReal γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at hInvSqLe
  have hu := hodge_pairing_self_nonneg D hy u
  have hs : √d' ≤ 3 * √δ := by
    rw [show (3 : ℝ) * √δ = √(9 * δ) by rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hDeltaLeSqrt : δ ≤ √δ := by
    have h := Real.sq_sqrt hDeltaNonneg
    have h0 := Real.sqrt_nonneg δ
    have : √δ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1
    nlinarith
  have hfac : 1 + 4 * √d' + 2 * d' ≤ 1 + 26 * √δ := by nlinarith
  exact hInvSqLe.trans (mul_le_mul_of_nonneg_right hfac hu)

theorem hodge_pairing_gamma_pow_bound (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : IntGL D.n} (hγ : γ ∈ D.level2 M)
    {δ : ℝ} (hDeltaNonneg : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : hodgePairing D y (intMatToReal γ.1 *ᵥ y - y) (intMatToReal γ.1 *ᵥ y - y) ≤ δ) (v : Fin D.n → ℤ) (j : ℕ) :
    hodgePairing D y (intVecToReal3 ((γ ^ j).1 *ᵥ v)) (intVecToReal3 ((γ ^ j).1 *ᵥ v)) ≤
      (1 + 26 * √δ) ^ j * hodgePairing D y (intVecToReal3 v) (intVecToReal3 v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : intVecToReal3 ((γ ^ (j + 1)).1 *ᵥ v) = intMatToReal γ.1 *ᵥ intVecToReal3 ((γ ^ j).1 *ᵥ v) := by
      rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, int_vec_cast_mulVec]
    rw [e]
    have h := hodge_pairing_near_gamma_bound D hy hγ hDeltaNonneg hδ1 hd (intVecToReal3 ((γ ^ j).1 *ᵥ v))
    have hpos : 0 ≤ 1 + 26 * √δ := by positivity
    calc _ ≤ (1 + 26 * √δ) * hodgePairing D y (intVecToReal3 ((γ ^ j).1 *ᵥ v)) (intVecToReal3 ((γ ^ j).1 *ᵥ v)) := h
      _ ≤ (1 + 26 * √δ) * ((1 + 26 * √δ) ^ j * hodgePairing D y (intVecToReal3 v) (intVecToReal3 v)) :=
          mul_le_mul_of_nonneg_left ih hpos
      _ = (1 + 26 * √δ) ^ (j + 1) * hodgePairing D y (intVecToReal3 v) (intVecToReal3 v) := by ring

theorem one_add_pow_le_three_of_mul_le_one (ε : ℝ) (hε : 0 ≤ ε) (j : ℕ) (hj : ε * j ≤ 1) : (1 + ε) ^ j ≤ 3 := by
  have h1 : (1 + ε) ^ j ≤ Real.exp ε ^ j := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp ε
    linarith
  have h2 : Real.exp ε ^ j = Real.exp (j * ε) := (Real.exp_nat_mul ε j).symm
  have h3 : Real.exp (j * ε) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h4 := Real.exp_one_lt_d9
  linarith

theorem exists_gamma_pow_fixes_column (D : Datum2) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (hDetOne6 : 1 ≤ (D.twistedKillingForm y).det) (P : IntGL D.n) {T : ℝ}
    (hT : 0 ≤ T) (hP : ∀ j, hodgePairing D y (intVecToReal3 (matrixColumn P.1 j)) (intVecToReal3 (matrixColumn P.1 j)) ≤ T)
    (γ : IntGL D.n) (K J : ℕ) (hK : (4 * T) ^ D.n ≤ K) (hIndexJ : J = (2 * K + 1) ^ D.n)
    (hOrbitBound4 : ∀ j ≤ J, ∀ i, hodgePairing D y (intVecToReal3 ((γ ^ j).1 *ᵥ matrixColumn P.1 i))
      (intVecToReal3 ((γ ^ j).1 *ᵥ matrixColumn P.1 i)) ≤ 3 * T) (i : Fin D.n) :
    ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ matrixColumn P.1 i = matrixColumn P.1 i := by
  set box : Finset (Fin D.n → ℤ) := Finset.Icc (fun _ => -(K : ℤ)) (fun _ => (K : ℤ))
  have hcard : box.card = (2 * K + 1) ^ D.n := by
    rw [Pi.card_Icc]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  let f : ℕ → Fin D.n → ℤ := fun j => (P⁻¹).1 *ᵥ ((γ ^ j).1 *ᵥ matrixColumn P.1 i)
  have hmaps : ∀ j ∈ Finset.range (J + 1), f j ∈ box := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mem_Icc]
    have hc := inverse_coordinates_bound D hy hDetOne6 P hT (by linarith) (hP) _ (hOrbitBound4 j hj' i)
    have hb : ∀ k, |((f j k : ℤ) : ℝ)| ≤ K := fun k => by
      have := hc k
      have e : (3 * T + T) = 4 * T := by ring
      rw [e] at this
      exact this.trans hK
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := (abs_le.mp (hb k)).1; exact_mod_cast this
    · have := (abs_le.mp (hb k)).2; exact_mod_cast this
  have hlt : box.card < (Finset.range (J + 1)).card := by rw [hcard, Finset.card_range, ← hIndexJ]; omega
  obtain ⟨firstIndex, hj1, secondIndex, hj2, hNonzero, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hInvMulVecInjective : ∀ u w : Fin D.n → ℤ, (P⁻¹).1 *ᵥ u = (P⁻¹).1 *ᵥ w → u = w := by
    intro u w h
    have := congrArg (fun z => P.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
  have hfix : ∀ a b, a < b → (γ ^ a).1 *ᵥ matrixColumn P.1 i = (γ ^ b).1 *ᵥ matrixColumn P.1 i →
      (γ ^ (b - a)).1 *ᵥ matrixColumn P.1 i = matrixColumn P.1 i := by
    intro a b hab h
    have e : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [e, Units.val_mul, ← Matrix.mulVec_mulVec] at h
    have := congrArg (fun z => (γ ^ a)⁻¹.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this.symm
  have hJ1 : firstIndex ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
  have hJ2 : secondIndex ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
  have heq' := hInvMulVecInjective _ _ heq
  rcases lt_or_gt_of_ne hNonzero with h | h
  · exact ⟨secondIndex - firstIndex, by omega, by omega, hfix firstIndex secondIndex h heq'⟩
  · exact ⟨firstIndex - secondIndex, by omega, by omega, hfix secondIndex firstIndex h heq'.symm⟩

theorem displacement_lower_bound (N : ℕ) (D : Datum2) (X : ℕ) (hn : D.n ≤ N) (hS : isIrreducibleDatum D) (hX : |(killingMatrix2 D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : Vec2 D.n ℝ) (hT : IsReduced2 D Z y) (γ : IntGL D.n) (hγ : γ ∈ D.level2 M) (hNonzero : γ ≠ 1) (h3 : 3 ∣ M) :
    1 ≤ (X + Z + 2) ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) * domainSeparation D y (act2 γ y) := by
  obtain ⟨P, hP0⟩ := exists_reduced_basis_hodge_bound N D X hn hS hX Z y hT
  have hy := hT.1
  set b : ℝ := X + Z + 2 with hb
  set T : ℝ := b ^ (N * N + N + 1) with hTDef
  have hP : ∀ j, hodgePairing D y (intVecToReal3 (matrixColumn P.1 j)) (intVecToReal3 (matrixColumn P.1 j)) ≤ T := by
    intro j
    have := hP0 j
    rw [cast_cast_eq_int_vec] at this
    exact this
  have hXNonneg16 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hZNonneg10 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by rw [hb]; linarith
  have h2b : (2 : ℝ) ≤ b := by rw [hb]; linarith
  have hTNonneg : 0 ≤ T := by positivity
  have hOneLeT : 1 ≤ T := one_le_pow₀ h1b
  have hDetOne6 : 1 ≤ (D.twistedKillingForm y).det := by
    rw [hodge_form_det_eq_killing_det D hy]
    have hpos := (hodge_form_pos_def_of_mem D hy).det_pos
    rw [hodge_form_det_eq_killing_det D hy] at hpos
    have hKillingDetNeZero : (killingMatrix2 D.L ℤ).det ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    have := Int.one_le_abs hKillingDetNeZero
    have h' : ((1 : ℤ) : ℝ) ≤ ((|(killingMatrix2 D.L ℤ).det| : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h'
  set A : ℝ := (4 * T) ^ D.n
  have hANonneg : 0 ≤ A := by positivity
  set K : ℕ := ⌈A⌉₊
  set J : ℕ := (2 * K + 1) ^ D.n
  have hK : A ≤ K := Nat.le_ceil A
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have hOneLeJ2 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  set B : ℝ := b ^ ((N * N + N + 1 + 2) * N + 3)
  have hFourMulTLePow : 4 * T ≤ b ^ (N * N + N + 1 + 2) := by
    rw [pow_add, hTDef]
    have : (4 : ℝ) ≤ b ^ 2 := by nlinarith
    nlinarith [one_le_pow₀ (n := N * N + N + 1) h1b]
  have hA : A ≤ b ^ ((N * N + N + 1 + 2) * N) := by
    calc A = (4 * T) ^ D.n := rfl
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ D.n := pow_le_pow_left₀ (by positivity) hFourMulTLePow _
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ N := pow_le_pow_right₀ (one_le_pow₀ h1b) hn
      _ = b ^ ((N * N + N + 1 + 2) * N) := by rw [← pow_mul]
  have hKr : (K : ℝ) ≤ 2 * b ^ ((N * N + N + 1 + 2) * N) := by
    have := Nat.ceil_lt_add_one hANonneg
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    linarith
  have h2K : ((2 * K + 1 : ℕ) : ℝ) ≤ B := by
    push_cast
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    have hEightLeBCube : (8 : ℝ) ≤ b ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2b 3
      norm_num at this; linarith
    calc 2 * (K : ℝ) + 1 ≤ 5 * b ^ ((N * N + N + 1 + 2) * N) := by linarith
      _ ≤ b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) := by nlinarith
      _ = B := by
          show b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) = b ^ ((N * N + N + 1 + 2) * N + 3)
          rw [← pow_add, Nat.add_comm 3]
  have hJB : (J : ℝ) ≤ B ^ N := by
    have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ h1b
    calc (J : ℝ) = ((2 * K + 1 : ℕ) : ℝ) ^ D.n := by rw [show J = (2 * K + 1) ^ D.n from rfl]; push_cast; ring
      _ ≤ B ^ D.n := pow_le_pow_left₀ (by positivity) h2K _
      _ ≤ B ^ N := pow_le_pow_right₀ hB1 hn
  have hc : (26 * (J : ℝ)) ^ 2 ≤ b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
    have hSixSeventySixLeBPowTen : (676 : ℝ) ≤ b ^ 10 := by
      have : (2 : ℝ) ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ (by norm_num) h2b 10
      norm_num at this; linarith
    calc (26 * (J : ℝ)) ^ 2 = 676 * (J : ℝ) ^ 2 := by ring
      _ ≤ b ^ 10 * (B ^ N) ^ 2 := by gcongr
      _ = b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  by_contra hlt
  push_neg at hlt
  set d := domainSeparation D y (act2 γ y)
  have hdNonneg : 0 ≤ d := hodge_pairing_self_nonneg D hy _
  set δ : ℝ := (1 / (26 * (J : ℝ))) ^ 2
  have hDeltaNonneg : 0 ≤ δ := by positivity
  have hTwentySixMulJPos : (0 : ℝ) < 26 * J := by positivity
  have hδ1 : δ ≤ 1 := by
    have : 1 / (26 * (J : ℝ)) ≤ 1 := by rw [div_le_one hTwentySixMulJPos]; linarith
    have h0 : 0 ≤ 1 / (26 * (J : ℝ)) := by positivity
    nlinarith
  have hDLeDelta : d ≤ δ := by
    have hbc : 0 < b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by positivity
    have h1 : d * (26 * (J : ℝ)) ^ 2 ≤ 1 := by
      calc d * (26 * (J : ℝ)) ^ 2 ≤ d * b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) :=
            mul_le_mul_of_nonneg_left hc hdNonneg
        _ ≤ 1 := by linarith
    rw [show δ = 1 / (26 * (J : ℝ)) ^ 2 by show (1 / (26 * (J : ℝ))) ^ 2 = 1 / (26 * (J : ℝ)) ^ 2; rw [div_pow, one_pow]]
    rw [le_div_iff₀ (by positivity)]
    exact h1
  have hsq : √δ = 1 / (26 * (J : ℝ)) := Real.sqrt_sq (by positivity)
  have hOrbitBound4 : ∀ j ≤ J, ∀ i, hodgePairing D y (intVecToReal3 ((γ ^ j).1 *ᵥ matrixColumn P.1 i))
      (intVecToReal3 ((γ ^ j).1 *ᵥ matrixColumn P.1 i)) ≤ 3 * T := by
    intro j hj i
    have h := hodge_pairing_gamma_pow_bound D hy hγ hDeltaNonneg hδ1 hDLeDelta (matrixColumn P.1 i) j
    have hε : 26 * √δ * j ≤ 1 := by
      rw [hsq]
      have : (j : ℝ) ≤ J := by exact_mod_cast hj
      rw [show 26 * (1 / (26 * (J : ℝ))) * j = j / J by field_simp]
      rw [div_le_one (by linarith)]
      exact this
    have hScaled12 := one_add_pow_le_three_of_mul_le_one (26 * √δ) (by positivity) j hε
    have hColumnFormNonneg := hodge_pairing_self_nonneg D hy (intVecToReal3 (matrixColumn P.1 i))
    calc _ ≤ (1 + 26 * √δ) ^ j * hodgePairing D y (intVecToReal3 (matrixColumn P.1 i)) (intVecToReal3 (matrixColumn P.1 i)) := h
      _ ≤ 3 * T := mul_le_mul hScaled12 (hP i) hColumnFormNonneg (by norm_num)
  have hfix : ∀ i, ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ matrixColumn P.1 i = matrixColumn P.1 i :=
    fun i => exists_gamma_pow_fixes_column D hy hDetOne6 P hTNonneg hP γ K J hK rfl hOrbitBound4 i
  have hFactorialFixes : ∀ i, (γ ^ J.factorial).1 *ᵥ matrixColumn P.1 i = matrixColumn P.1 i := by
    intro i
    obtain ⟨k, hKPos, hKLeBound, hk⟩ := hfix i
    obtain ⟨m, hm⟩ := Nat.dvd_factorial hKPos hKLeBound
    rw [hm, pow_mul]
    clear hm
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Units.val_mul, ← Matrix.mulVec_mulVec, hk, ih]
  have hL : (γ ^ J.factorial).1 = 1 := by
    have h1 : (γ ^ J.factorial).1 * P.1 = P.1 := by
      ext k i
      have := congrFun (hFactorialFixes i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, matrixColumn] using this
    calc (γ ^ J.factorial).1 = (γ ^ J.factorial).1 * P.1 * (P⁻¹).1 := by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = 1 := by rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hGamma17 := (congruence_mem_spec D hγ).2
  have hThreeDvdGammaSubOne : entriesDvd 3 (γ.1 - 1) := by
    intro i j
    have := hGamma17 i j
    exact (Int.natCast_dvd_natCast.mpr h3).trans this
  have hg := eq_one_of_torsion_level_three γ.1 hThreeDvdGammaSubOne J.factorial (Nat.factorial_pos J) (by rw [← Units.val_pow_eq_pow_val, hL])
  exact hNonzero (Units.ext (by rw [hg, Units.val_one]))

theorem bounded_basis_and_displacement_holds : boundedBasisAndDisplacement := by
  unfold boundedBasisAndDisplacement forAllPeriodPoints
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have hXNonneg16 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hZNonneg10 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := exists_reduced_basis_hodge_bound N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ hNonzero h3
    have hdNonneg : 0 ≤ domainSeparation D y (act2 γ y) := hodge_pairing_self_nonneg D hT.1 _
    constructor
    · have h := displacement_lower_bound N D X hn hS hX M Z y hT γ hγ hNonzero h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) hdNonneg)
    · have h := level_le_displacement_bound N D X hn hS hX M Z y hT γ hγ hNonzero
      refine h.trans ?_
      have hOneLeOneAddDisplacement : (1 : ℝ) ≤ 1 + domainSeparation D y (act2 γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ hOneLeOneAddDisplacement (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)

end PureShimura2.SubdataAndModularForms
