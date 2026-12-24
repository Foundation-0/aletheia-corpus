/- Reading edition
Builds bordered determinant polynomials and a homogenised monic relation for tangent
direction coordinates, tracks their size through a power-tower level scale, and combines
these estimates to show the integral equation condition is definable.
-/

module
public import P.Arithmetic.F.FourPointDefinabilityInterfacesPart2
public import P.Arithmetic.L.LogDerivativeLinearityAndSizePart2
public import P.Arithmetic.H.HomogeneousSubstitutionSizeBounds
public import P.Arithmetic.B.BorderedDeterminantsAndSurjectivity
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
namespace IntegralEquation
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PolynomialSizeArithmetic ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PositivelyHomogeneous
open Fintype (card)

section TranscendenceBasisAlgSize
variable {τ : Type} {w : ℕ}

def sizedAtLevel (w e : ℕ) (F : Polynomial (MvPolynomial τ ℤ)) : Prop := Sized2 (w ^ e) (w ^ e) F

private theorem four_mul_pow_le_pow_succ (hw : 4 ≤ w) (e : ℕ) : 4 * w ^ e ≤ w ^ (e + 1) := by
  rw [pow_succ, mul_comm 4]
  exact Nat.mul_le_mul_left _ hw

private theorem one_le_pow_of_four_le (hw : 4 ≤ w) (e : ℕ) : 1 ≤ w ^ e := Nat.one_le_pow _ _ (by omega)

theorem sizedAtLevel_mono (hw : 4 ≤ w) {e e' : ℕ} (h : e ≤ e') {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : sizedAtLevel w e F) : sizedAtLevel w e' F :=
  sized_mono hF (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right (by omega) h)

theorem sizedAtLevel_of_sized {e d b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : Sized2 d b F)
    (hd : d ≤ w ^ e) (hb : b ≤ w ^ e) : sizedAtLevel w e F :=
  sized_mono hF hd hb

theorem sizedAtLevel_add (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : sizedAtLevel w e F)
    (hG : sizedAtLevel w e G) : sizedAtLevel w (e + 1) (F + G) := by
  have h4 := four_mul_pow_le_pow_succ hw e
  have h1 := one_le_pow_of_four_le hw e
  exact sized_mono (sized_add hF hG) (by omega) (by omega)

theorem sizedAtLevel_mul (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : sizedAtLevel w e F)
    (hG : sizedAtLevel w e G) : sizedAtLevel w (e + 1) (F * G) := by
  have h4 := four_mul_pow_le_pow_succ hw e
  have h1 := one_le_pow_of_four_le hw e
  exact sized_mono (sized_mul hF hG) (by omega) (by omega)

theorem sizedAtLevel_of_param_bound (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : ScaledSizeBound (w ^ e) (w ^ e) k F) (hk : k ≤ w) : sizedAtLevel w (e + 3) F := by
  have h1 := one_le_pow_of_four_le hw e
  have hPowAddThree : w ^ (e + 3) = w * (w * (w * w ^ e)) := by ring
  have hKMulPowLe := Nat.mul_le_mul_right (w ^ e) hk
  have hWMulPowLe := Nat.mul_le_mul_right (w * w ^ e) hw
  have hA : w ^ e ≤ w * w ^ e := Nat.le_mul_of_pos_left _ (by omega)
  have hB : w * w ^ e ≤ w * (w * w ^ e) := Nat.le_mul_of_pos_left _ (by omega)
  refine sized_mono hF ?_ ?_
  · rw [hPowAddThree]
    exact hKMulPowLe.trans (hB.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · rw [hPowAddThree]
    refine Nat.mul_le_mul hk ?_
    nlinarith

theorem sizedAtLevel_pow (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : sizedAtLevel w e F)
    (hk : k ≤ w) : sizedAtLevel w (e + 3) (F ^ k) := by
  have h := product_size_mul_pow (product_size_one (τ := τ) (w ^ e) (w ^ e)) hF k
  rw [zero_add, one_mul] at h
  exact sizedAtLevel_of_param_bound hw h hk

theorem sizedAtLevel_sum {ι : Type} (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (u : Finset ι)
    (f : ι → Polynomial (MvPolynomial τ ℤ)) (hu : u.card ≤ 2 ^ (w ^ 2)) (hf : ∀ i ∈ u, sizedAtLevel w e (f i)) :
    sizedAtLevel w (e + 1) (∑ i ∈ u, f i) := by
  have h := sized_sum_int_smul u (fun _ => (1 : ℤ)) (e := w ^ 2) (by simpa using hu) f hf
  simp only [one_smul] at h
  have h2 : w ^ 2 ≤ w ^ e := Nat.pow_le_pow_right (by omega) he
  have h4 := four_mul_pow_le_pow_succ hw e
  exact sized_mono h (by omega) (by omega)

private theorem factorial_le_two_pow_sq (hw : 4 ≤ w) {k : ℕ} (hk : k ≤ w) : k.factorial ≤ 2 ^ (w ^ 2) :=
  calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ w ^ w := (Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk)
    _ ≤ (2 ^ w) ^ w := Nat.pow_le_pow_left Nat.lt_two_pow_self.le w
    _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]

theorem sizedAtLevel_det {κ : Type} [Fintype κ] [DecidableEq κ] (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (hκ : card κ ≤ w)
    (M : Matrix κ κ (Polynomial (MvPolynomial τ ℤ))) (hM : ∀ i j, sizedAtLevel w e (M i j)) :
    sizedAtLevel w (e + 4) M.det := by
  rw [Matrix.det_apply]
  have hPermProductBound : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), Sized2 (w ^ (e + 3)) (w ^ (e + 3)) (∏ i, M (p i) i) := by
    intro p _
    have h := product_size_prod_pow (fun i => M (p i) i) (fun i => hM (p i) i) (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact sizedAtLevel_of_param_bound hw h hκ
  have hc : ∑ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), ((Equiv.Perm.sign p : ℤˣ) : ℤ).natAbs ≤ 2 ^ (w ^ 2) := by
    simp only [Int.isUnit_iff_natAbs_eq.mp (Units.isUnit _), Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_perm]
    exact factorial_le_two_pow_sq hw hκ
  have h := sized_sum_int_smul Finset.univ (fun p => ((Equiv.Perm.sign p : ℤˣ) : ℤ)) hc _ hPermProductBound
  simp only [Units.smul_def]
  have h2 : w ^ 2 ≤ w ^ (e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := four_mul_pow_le_pow_succ hw (e + 3)
  rw [show e + 3 + 1 = e + 4 by ring] at h3
  exact sized_mono h (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)

end TranscendenceBasisAlgSize

section MinorExpansion
variable {γ σ ι : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))

def liftedNumeratorProdExcept (l : σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  ∏ l' ∈ Finset.univ.erase l, SumLift.lift Sum.inl (𝒮.A l')

def liftedRegularityGuard : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  SumLift.lift Sum.inl (Polynomial.derivative 𝒮.W) * SumLift.lift Sum.inl 𝒮.B * ∏ l, SumLift.lift Sum.inl (𝒮.A l)

def scaledDirection (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  SumLift.liftedLogDerivNumerator 𝒮 Sum.inl Z l * liftedNumeratorProdExcept 𝒮 l

def unitDirection (j : Fin s) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ := Sum.elim 0 (Pi.single j 1)

def unitDirectionMatrix (I : Fin s → σ ⊕ Fin r) : Matrix (Fin s) (Fin s) (Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :=
  Matrix.of fun j i => scaledDirection 𝒮 (unitDirection j) (I i)

def borderedDet (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  (BorderedMatrixIdentities.borderedMatrix (unitDirectionMatrix 𝒮 I) (fun i => scaledDirection 𝒮 Z (I i)) (fun j => scaledDirection 𝒮 (unitDirection j) l)
    (scaledDirection 𝒮 Z l)).det

variable {K : Type} [Field K] (p : γ ⊕ ι → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
private theorem evalCoeffPoly_eq_eval2 (F : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :
    evalCoeffPoly p t θ F = Polynomial.eval₂RingHom (evaluationHom2 p t) θ F := rfl

omit [Fintype γ] [DecidableEq σ] in
theorem evalCoeffPoly_guard : evalCoeffPoly p t θ (liftedRegularityGuard (ι := ι) 𝒮) = evalCoeffPoly (p ∘ Sum.inl) t θ (Polynomial.derivative 𝒮.W) *
    evalCoeffPoly (p ∘ Sum.inl) t θ 𝒮.B * ∏ l, evalCoeffPoly (p ∘ Sum.inl) t θ (𝒮.A l) := by
  simp only [liftedRegularityGuard, evalCoeffPoly_eq_eval2, map_mul, map_prod]
  simp only [← evalCoeffPoly_eq_eval2, SumLift.eval_coeff_poly_lift]

theorem evalCoeffPoly_scaledDirection (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (h : evalCoeffPoly p t θ (liftedRegularityGuard (ι := ι) 𝒮) ≠ 0) :
    evalCoeffPoly p t θ (scaledDirection 𝒮 Z l) =
      𝒮.logDeriv4 (p ∘ Sum.inl) t θ (fun k => evaluationHom2 p t (Z k)) l * evalCoeffPoly p t θ (liftedRegularityGuard (ι := ι) 𝒮) := by
  rw [evalCoeffPoly_guard] at h ⊢
  have hW := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hB := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hA : ∀ l, evalCoeffPoly (p ∘ Sum.inl) t θ (𝒮.A l) ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) l (Finset.mem_univ l)
  have hc : evalCoeffPoly p t θ (liftedNumeratorProdExcept (ι := ι) 𝒮 l) =
      ∏ l' ∈ Finset.univ.erase l, evalCoeffPoly (p ∘ Sum.inl) t θ (𝒮.A l') := by
    simp only [liftedNumeratorProdExcept, evalCoeffPoly_eq_eval2, map_prod]
    simp only [← evalCoeffPoly_eq_eval2, SumLift.eval_coeff_poly_lift]
  rw [scaledDirection, evalCoeffPoly_eq_eval2, map_mul, ← evalCoeffPoly_eq_eval2, ← evalCoeffPoly_eq_eval2, hc,
    SumLift.eval_log_deriv_numerator 𝒮 Sum.inl p t θ Z l hW (hA l) hB,
    ← Finset.mul_prod_erase Finset.univ (fun l => evalCoeffPoly (p ∘ Sum.inl) t θ (𝒮.A l)) (Finset.mem_univ l)]
  ring

omit [Fintype γ] in
theorem evalParams_unitDirection (j : Fin s) : (fun k => evaluationHom2 p t (unitDirection (ι := ι) j k)) = Sum.elim (0 : γ → K) (Pi.single j 1) := by
  funext k
  rcases k with k | k
  · simp [unitDirection]
  · by_cases h : k = j
    · subst h; simp [unitDirection]
    · simp [unitDirection, h]

theorem bordered_smul {R : Type} [CommRing R] {m : ℕ} (x : R) (M : Matrix (Fin m) (Fin m) R) (a c : Fin m → R) (α : R) :
    BorderedMatrixIdentities.borderedMatrix (x • M) (x • a) (x • c) (x * α) = x • BorderedMatrixIdentities.borderedMatrix M a c α := by
  ext (i | i) (j | j) <;> simp [BorderedMatrixIdentities.borderedMatrix]

theorem evalCoeffPoly_unitMatrix_det (I : Fin s → σ ⊕ Fin r) (h : evalCoeffPoly p t θ (liftedRegularityGuard (ι := ι) 𝒮) ≠ 0) :
    evalCoeffPoly p t θ (unitDirectionMatrix (ι := ι) 𝒮 I).det = evalCoeffPoly p t θ (liftedRegularityGuard (ι := ι) 𝒮) ^ s * 𝒮.logDerivMinor (p ∘ Sum.inl) t θ I := by
  rw [evalCoeffPoly_eq_eval2, RingHom.map_det]
  have hM : (Polynomial.eval₂RingHom (evaluationHom2 p t) θ).mapMatrix (unitDirectionMatrix (ι := ι) 𝒮 I) =
      evalCoeffPoly p t θ (liftedRegularityGuard (ι := ι) 𝒮) •
        Matrix.of fun j i => 𝒮.logDeriv4 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i) := by
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, unitDirectionMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      ← evalCoeffPoly_eq_eval2, evalCoeffPoly_scaledDirection 𝒮 p t θ _ _ h, evalParams_unitDirection]
    ring
  rw [hM, Matrix.det_smul, Fintype.card_fin]
  rfl

theorem evalCoeffPoly_borderedDet (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r)
    (l : σ ⊕ Fin r) (h : evalCoeffPoly p t θ (liftedRegularityGuard (ι := ι) 𝒮) ≠ 0) :
    evalCoeffPoly p t θ (borderedDet 𝒮 Z I l) = evalCoeffPoly p t θ (liftedRegularityGuard (ι := ι) 𝒮) ^ (s + 1) *
      (BorderedMatrixIdentities.borderedMatrix (Matrix.of fun j i => 𝒮.logDeriv4 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (fun i => 𝒮.logDeriv4 (p ∘ Sum.inl) t θ (fun k => evaluationHom2 p t (Z k)) (I i))
        (fun j => 𝒮.logDeriv4 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (𝒮.logDeriv4 (p ∘ Sum.inl) t θ (fun k => evaluationHom2 p t (Z k)) l)).det := by
  rw [borderedDet, evalCoeffPoly_eq_eval2, BorderedMatrixIdentities.map_bordered_det]
  set x := evalCoeffPoly p t θ (liftedRegularityGuard (ι := ι) 𝒮)
  have e : BorderedMatrixIdentities.borderedMatrix ((unitDirectionMatrix (ι := ι) 𝒮 I).map (Polynomial.eval₂RingHom (evaluationHom2 p t) θ))
      ((Polynomial.eval₂RingHom (evaluationHom2 p t) θ) ∘ fun i => scaledDirection 𝒮 Z (I i))
      ((Polynomial.eval₂RingHom (evaluationHom2 p t) θ) ∘ fun j => scaledDirection 𝒮 (unitDirection j) l)
      ((Polynomial.eval₂RingHom (evaluationHom2 p t) θ) (scaledDirection 𝒮 Z l)) =
      BorderedMatrixIdentities.borderedMatrix (x • Matrix.of fun j i => 𝒮.logDeriv4 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (x • fun i => 𝒮.logDeriv4 (p ∘ Sum.inl) t θ (fun k => evaluationHom2 p t (Z k)) (I i))
        (x • fun j => 𝒮.logDeriv4 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (x * 𝒮.logDeriv4 (p ∘ Sum.inl) t θ (fun k => evaluationHom2 p t (Z k)) l) := by
    congr 1
    · ext j i
      simp only [Matrix.map_apply, unitDirectionMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← evalCoeffPoly_eq_eval2,
        evalCoeffPoly_scaledDirection 𝒮 p t θ _ _ h, evalParams_unitDirection, x]
      ring
    · funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← evalCoeffPoly_eq_eval2,
        evalCoeffPoly_scaledDirection 𝒮 p t θ _ _ h, x]
      ring
    · funext j
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← evalCoeffPoly_eq_eval2,
        evalCoeffPoly_scaledDirection 𝒮 p t θ _ _ h, evalParams_unitDirection, x]
      ring
    · rw [← evalCoeffPoly_eq_eval2, evalCoeffPoly_scaledDirection 𝒮 p t θ _ _ h]
      ring
  rw [e, bordered_smul, Matrix.det_smul]
  simp

omit [Fintype γ] [DecidableEq σ] in
theorem regular_iff_prod_ne_zero_of_eval_zero (c : γ → K) (l : σ ⊕ Fin r) (hW : evalCoeffPoly c t θ 𝒮.W = 0) :
    𝒮.Regular2 c t θ ↔ evalCoeffPoly c t θ (Polynomial.derivative 𝒮.W) * evalCoeffPoly c t θ 𝒮.B *
      ∏ l, evalCoeffPoly c t θ (𝒮.A l) ≠ 0 := by
  simp only [ScaledEmbedding.Regular2, ScaledEmbedding.coord2, hW, true_and, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, (h2 l).2⟩, fun l => (h2 l).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun l => ⟨h3 l, h2⟩⟩

end MinorExpansion

section Values
variable {S S' V : Type} [Field S] [Field S'] [Algebra S S'] [Fintype V] [DecidableEq V]

theorem scaled_aeval_bounded_degree_sum {n : ℕ} (Y : (V → Fin (n + 1)) → S) (x : V → S') (m : S') (hm : m ≠ 0) :
    m ^ n * aeval (fun v => x v / m) (∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      monomial (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) (Y μ)) =
    ∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      algebraMap S S' (Y μ) * ((∏ v, x v ^ (μ v : ℕ)) * m ^ (n - ∑ v, (μ v : ℕ))) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ' : ∑ v, (μ v : ℕ) ≤ n := (Finset.mem_filter.mp hμ).2
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hm hμ']
  field_simp

end Values

theorem homogenized_monic_identity {K : Type} [Field K] {n : ℕ} (N d m : K) (hd : d ≠ 0) (q : Fin n → K) :
    N ^ n * m ^ n + ∑ k : Fin n, m ^ n * q k * N ^ (k : ℕ) * d ^ (n - k) =
      d ^ n * m ^ n * ((N / d) ^ n + ∑ k : Fin n, q k * (N / d) ^ (k : ℕ)) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [div_pow]
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : d ^ n = d ^ (k : ℕ) * d ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' k.2.le]
    rw [e, div_pow]
    field_simp

section Main
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))

def freeDirection (n : ℕ) (b : Fin (card σ)) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ IntegralVars γ σ s r n) ⊕ Fin s) ℤ :=
  Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0

def coefficientTerm {n : ℕ} (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) :
    Polynomial (MvPolynomial ((γ ⊕ IntegralVars γ σ s r n) ⊕ Fin s) ℤ) :=
  ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m)))))) *
      ((∏ I', (unitDirectionMatrix 𝒮 I').det ^ (m I' : ℕ)) * (unitDirectionMatrix 𝒮 I).det ^ (n - ∑ I', (m I' : ℕ)))

def denomScale (n : ℕ) (I : Fin s → σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ IntegralVars γ σ s r n) ⊕ Fin s) ℤ) :=
  liftedRegularityGuard 𝒮 * (unitDirectionMatrix 𝒮 I).det

def integralEquationPoly (n : ℕ) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ IntegralVars γ σ s r n) ⊕ Fin s) ℤ) :=
  borderedDet 𝒮 (freeDirection n b) I l ^ n * (unitDirectionMatrix 𝒮 I).det ^ n +
    ∑ k : Fin n, coefficientTerm 𝒮 b I l k * borderedDet 𝒮 (freeDirection n b) I l ^ (k : ℕ) * denomScale 𝒮 n I ^ (n - k)

variable {n : ℕ} {S S' : Type} [Field S] [Field S'] [Algebra S S'] (c : γ → S) (u : IntegralVars γ σ s r n → S)
  (t : Fin s → S') (ϑ : S')

theorem evalCoeffPoly_integralEquation (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hΔ : evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (liftedRegularityGuard (ι := IntegralVars γ σ s r n) 𝒮) ≠ 0)
    (hBelowFind : 𝒮.logDerivMinor (algebraMap S S' ∘ c) t ϑ I ≠ 0) (y : Fin s → S')
    (hy : ∀ j, 𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) y) (I j) = 0) :
    evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (integralEquationPoly 𝒮 n b I l) =
      evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (denomScale 𝒮 n I) ^ n *
        evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (unitDirectionMatrix (ι := IntegralVars γ σ s r n) 𝒮 I).det ^ n *
      (𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) y) l ^ n +
        ∑ k, aeval (fun I' => 𝒮.logDerivMinor (algebraMap S S' ∘ c) t ϑ I' / 𝒮.logDerivMinor (algebraMap S S' ∘ c) t ϑ I)
          (coeffPolys u b I l k) * 𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) y) l ^ (k : ℕ)) := by
  set p := algebraMap S S' ∘ Sum.elim c u with hp
  have hpc : p ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  set Δ := evalCoeffPoly p t ϑ (liftedRegularityGuard (ι := IntegralVars γ σ s r n) 𝒮) with hDeltaDef2
  have hmm : ∀ I', evalCoeffPoly p t ϑ (unitDirectionMatrix (ι := IntegralVars γ σ s r n) 𝒮 I').det =
      Δ ^ s * 𝒮.logDerivMinor (algebraMap S S' ∘ c) t ϑ I' := fun I' => evalCoeffPoly_unitMatrix_det 𝒮 p t ϑ I' hΔ
  set detEval := evalCoeffPoly p t ϑ (unitDirectionMatrix (ι := IntegralVars γ σ s r n) 𝒮 I).det with hFactorEq7
  have hFactorNeZero6 : detEval ≠ 0 := by rw [hFactorEq7, hmm]; exact mul_ne_zero (pow_ne_zero _ hΔ) hBelowFind
  have hdir : (fun k => evaluationHom2 p t (freeDirection (s := s) (r := r) n b k)) = Sum.elim (algebraMap S S' ∘ directionVectors u b) 0 := by
    funext k
    rcases k with k | k <;> simp [freeDirection, evaluationHom2, p, directionVectors]
  have hN := evalCoeffPoly_borderedDet 𝒮 p t ϑ (freeDirection n b) I l hΔ
  rw [hdir, hpc] at hN
  have hy' : ∀ j, 𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) 0) (I j) +
      ∑ j', y j' * 𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j' 1)) (I j) = 0 := fun j => by
    rw [← SumLift.log_deriv_direction_sum_elim_eq_add_sum]
    exact hy j
  have hMatrixSpec := BorderedMatrixIdentities.bordered_det_of_solution (Matrix.of fun j i =>
    𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) hBelowFind
    (fun i => 𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) 0) (I i))
    (fun j => 𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) l)
    (𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) 0) l) y hy'
  have hx : evalCoeffPoly p t ϑ (borderedDet 𝒮 (freeDirection n b) I l) / (Δ * detEval) =
      𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) y) l := by
    rw [hN, ← hMatrixSpec, hFactorEq7, hmm, SumLift.log_deriv_direction_sum_elim_eq_add_sum 𝒮 (algebraMap S S' ∘ c) t ϑ (algebraMap S S' ∘ directionVectors u b) y l]
    have hm' : (Matrix.of fun j i =>
        𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det ≠ 0 := hBelowFind
    field_simp
    simp only [ScaledEmbedding.logDerivMinor, ← hDeltaDef2]
    ring
  have hD : evalCoeffPoly p t ϑ (denomScale 𝒮 n I) = Δ * detEval := Polynomial.eval₂_mul _ _
  have hH : ∀ k : Fin n, evalCoeffPoly p t ϑ (coefficientTerm 𝒮 b I l k) =
      detEval ^ n * aeval (fun I' => 𝒮.logDerivMinor (algebraMap S S' ∘ c) t ϑ I' / 𝒮.logDerivMinor (algebraMap S S' ∘ c) t ϑ I)
        (coeffPolys u b I l k) := by
    intro k
    have hRatioFunEq : (fun I' => 𝒮.logDerivMinor (algebraMap S S' ∘ c) t ϑ I' / 𝒮.logDerivMinor (algebraMap S S' ∘ c) t ϑ I) =
        fun I' => evalCoeffPoly p t ϑ (unitDirectionMatrix (ι := IntegralVars γ σ s r n) 𝒮 I').det / detEval := by
      funext I'
      rw [hFactorEq7, hmm, hmm, mul_div_mul_left _ _ (pow_ne_zero _ hΔ)]
    rw [hRatioFunEq, show coeffPolys u b I l k = ∑ m ∈ Finset.univ.filter
      (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
        monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m)))) from rfl,
      scaled_aeval_bounded_degree_sum (fun m => u (.inr (.inl (b, I, l, k, m))))
        (fun I' => evalCoeffPoly p t ϑ (unitDirectionMatrix (ι := IntegralVars γ σ s r n) 𝒮 I').det) detEval hFactorNeZero6]
    simp only [coefficientTerm, evalCoeffPoly_eq_eval2, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp [evaluationHom2, p]
  rw [evalCoeffPoly_eq_eval2, integralEquationPoly]
  simp only [map_add, map_mul, map_pow, map_sum, ← evalCoeffPoly_eq_eval2, hH, hD]
  rw [homogenized_monic_identity _ _ _ (mul_ne_zero hΔ hFactorNeZero6), hx]

end Main

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) {w g : ℕ}

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem sizedAtLevel_two_lift {ι : Type} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : Sized2 g (g + g) h)
    (hg : g + g ≤ w ^ 2) : sizedAtLevel w 2 (SumLift.lift (π := γ ⊕ ι) (s := s) Sum.inl h) :=
  sizedAtLevel_of_sized (SumLift.sized_lift Sum.inl_injective hh) (by omega) hg

omit [Fintype γ] in
theorem sizedAtLevel_complementAProduct {ι : Type} (hw : 4 ≤ w) (hA : ∀ l, Sized2 g g (𝒮.A l)) (hg : g + g ≤ w ^ 2)
    (hι : card (σ ⊕ Fin r) ≤ w) (l : σ ⊕ Fin r) : sizedAtLevel w 5 (liftedNumeratorProdExcept (ι := ι) 𝒮 l) := by
  have h := product_size_prod_pow (fun l' => SumLift.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l'))
    (fun l' => sizedAtLevel_two_lift (sized_mono (hA l') le_rfl (by omega)) hg) (fun _ => 1) (Finset.univ.erase l)
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact sizedAtLevel_of_param_bound hw h ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hι))

omit [Fintype γ] [DecidableEq σ] in
theorem sizedAtLevel_guard {ι : Type} (hw : 4 ≤ w) (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B)
    (hA : ∀ l, Sized2 g g (𝒮.A l)) (hg : g + g ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w) :
    sizedAtLevel w 6 (liftedRegularityGuard (ι := ι) 𝒮) := by
  have hW' := sizedAtLevel_two_lift (ι := ι) (sized_derivative hW) hg
  have hB' := sizedAtLevel_two_lift (ι := ι) (sized_mono hB le_rfl (by omega)) hg
  have h := product_size_prod_pow (fun l => SumLift.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l))
    (fun l => sizedAtLevel_two_lift (sized_mono (hA l) le_rfl (by omega)) hg) (fun _ => 1) Finset.univ
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  exact sizedAtLevel_mul hw (sizedAtLevel_mono hw (by norm_num) (sizedAtLevel_mul hw hW' hB')) (sizedAtLevel_of_param_bound hw h hι)

theorem sizedAtLevel_scaledDirection {ι : Type} (hw : 4 ≤ w) (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B)
    (hA : ∀ l, Sized2 g g (𝒮.A l)) (hg : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w)
    (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (hDataZ : ∀ k, Bounded2 (g + 1) (Z k)) (l : σ ⊕ Fin r) :
    sizedAtLevel w 6 (scaledDirection 𝒮 Z l) := by
  have h := SumLift.sized_log_deriv_numerator 𝒮 Sum.inl_injective hDataZ (sized_mono hW (by omega) (by omega))
    (sized_mono hB (by omega) (by omega)) l (sized_mono (hA l) (by omega) (by omega))
  have h2 : sizedAtLevel w 2 (SumLift.liftedLogDerivNumerator 𝒮 Sum.inl Z l) := sizedAtLevel_of_sized h (by omega) hg
  exact sizedAtLevel_mul hw (sizedAtLevel_mono hw (by norm_num) h2) (sizedAtLevel_complementAProduct 𝒮 hw hA (by omega) hι l)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem sizedAtLevel_bordered_entries {τ : Type} {m e : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial (MvPolynomial τ ℤ)))
    (a c : Fin m → Polynomial (MvPolynomial τ ℤ)) (α : Polynomial (MvPolynomial τ ℤ))
    (hM : ∀ i j, sizedAtLevel w e (M i j)) (ha : ∀ i, sizedAtLevel w e (a i)) (hc : ∀ j, sizedAtLevel w e (c j))
    (hα : sizedAtLevel w e α) : ∀ i j, sizedAtLevel w e (BorderedMatrixIdentities.borderedMatrix M a c α i j) := by
  rintro (i | i) (j | j)
  · exact hM i j
  · exact hc i
  · exact ha j
  · exact hα

omit [Fintype γ] in
theorem bounded_unitDirection {ι : Type} (j : Fin s) (k : γ ⊕ Fin s) :
    Bounded2 (g + 1) (unitDirection (γ := γ) (ι := ι) j k) := by
  rcases k with k | k
  · exact bounded_mono133 (PolynomialBoundProperties.bounded_zero 0) (Nat.zero_le _)
  · by_cases h : k = j
    · subst h
      simpa [unitDirection] using bounded_mono133 (ArithmeticCore.Heights6.ExplicitInequalities2.Sized2.ProductBoundFromSubmultiplicativity.bounded_one) (Nat.zero_le (g + 1))
    · simpa [unitDirection, h] using PolynomialBoundProperties.bounded_zero (σ := (γ ⊕ ι) ⊕ Fin s) (g + 1)

omit [Fintype γ] [DecidableEq σ] in
theorem bounded_freeDirection {n : ℕ} (b : Fin (card σ)) (k : γ ⊕ Fin s) :
    Bounded2 (g + 1) (freeDirection (s := s) (r := r) n b k) := by
  rcases k with k | k
  · exact bounded_mono133 (PolynomialBoundProperties.bounded_X _) (by omega)
  · exact PolynomialBoundProperties.bounded_zero _

theorem sizedAtLevel_coefficient_sum {n : ℕ} (hw : 4 ≤ w)
    (hDetOne5 : ∀ I', sizedAtLevel w 10 (unitDirectionMatrix (ι := IntegralVars γ σ s r n) 𝒮 I').det) (hn : n ≤ w)
    (hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2)) (b : Fin (card σ))
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) : sizedAtLevel w 15 (coefficientTerm 𝒮 b I l k) := by
  refine sizedAtLevel_sum hw (by norm_num) _ _
    ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]; exact hcard)) fun m hm => ?_
  have hm' := (Finset.mem_filter.mp hm).2
  have h := product_size_mul_pow (product_size_prod_pow (fun I' => (unitDirectionMatrix (ι := IntegralVars γ σ s r n) 𝒮 I').det) hDetOne5
    (fun I' => (m I' : ℕ)) Finset.univ) (hDetOne5 I) (n - ∑ I', (m I' : ℕ))
  rw [Nat.add_sub_cancel' hm'] at h
  have hC : sizedAtLevel w 13 (Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m))))) :
      MvPolynomial ((γ ⊕ IntegralVars γ σ s r n) ⊕ Fin s) ℤ)) :=
    sizedAtLevel_of_sized (sized_C (PolynomialBoundProperties.bounded_X _)) (Nat.zero_le _) (one_le_pow_of_four_le hw 13)
  exact sizedAtLevel_mul hw hC (sizedAtLevel_of_param_bound hw h hn)

theorem sizedAtLevel_integralEquation {n : ℕ} (hw : 4 ≤ w) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hN : sizedAtLevel w 10 (borderedDet 𝒮 (freeDirection (s := s) (r := r) n b) I l))
    (hm : sizedAtLevel w 10 (unitDirectionMatrix (ι := IntegralVars γ σ s r n) 𝒮 I).det)
    (hH : ∀ k : Fin n, sizedAtLevel w 15 (coefficientTerm 𝒮 b I l k)) (hD : sizedAtLevel w 11 (denomScale 𝒮 n I)) (hn : n ≤ w) :
    sizedAtLevel w 19 (integralEquationPoly 𝒮 n b I l) := by
  unfold integralEquationPoly
  have h1 := sizedAtLevel_mul hw (sizedAtLevel_pow hw hN hn) (sizedAtLevel_pow hw hm hn)
  have h2 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      sizedAtLevel w 17 (coefficientTerm 𝒮 b I l k * borderedDet 𝒮 (freeDirection n b) I l ^ (k : ℕ) * denomScale 𝒮 n I ^ (n - k)) := by
    intro k _
    exact sizedAtLevel_mul hw (sizedAtLevel_mul hw (hH k)
      (sizedAtLevel_mono hw (by norm_num) (sizedAtLevel_pow hw hN (k.2.le.trans hn))))
      (sizedAtLevel_mono hw (by norm_num) (sizedAtLevel_pow hw hD ((Nat.sub_le _ _).trans hn)))
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ 2 ^ (w ^ 2) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hn.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) w)))
  exact sizedAtLevel_add hw (sizedAtLevel_mono hw (by norm_num) h1) (sizedAtLevel_sum hw (by norm_num) _ _ hcard h2)

end Bounds

end IntegralEquation

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PolynomialSizeArithmetic IntegralEquation
open Fintype (card)

theorem integral_equation_definable : integralEquationDefinable := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b I l
  set w := a + g + 4 with hwDef
  have hw : 4 ≤ w := by omega
  have hσ : 0 < card σ := Fin.pos b
  have hN : card σ + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hι : card (σ ⊕ Fin r) ≤ w := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hSLeW : s ≤ w := by omega
  have hNLeW : n ≤ w := by omega
  have hγ : card γ ≤ g := hS.1
  have hg2 : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2 := by nlinarith
  have hV : card (Fin s → σ ⊕ Fin r) ≤ w := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    calc (card σ + r) ^ s ≤ (card σ + r + 1) ^ (card σ + 1) :=
          (Nat.pow_le_pow_left (Nat.le_succ _) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ w := by omega
  have hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ (2 ^ w) ^ w :=
          (Nat.pow_le_pow_left ((by omega : n + 1 ≤ w).trans Nat.lt_two_pow_self.le) _).trans
            (Nat.pow_le_pow_right (Nat.one_le_two_pow) hV)
      _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]
  have hfin : w ^ 19 ≤ G g := by
    have hf := hG.2 g
    unfold baseGrowth at hf
    calc w ^ 19 ≤ ((a + g + 2) ^ 2) ^ 19 := Nat.pow_le_pow_left (by nlinarith) 19
      _ = (a + g + 2) ^ 38 := by rw [← pow_mul]
      _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ G g := hf
  have hW : Sized2 g g 𝒮.W := hS.2.1
  have hB : Sized2 g g 𝒮.B := hS.2.2.1
  have hA : ∀ l, Sized2 g g (𝒮.A l) := hS.2.2.2.1
  have hMatrixBound := sizedAtLevel_guard (ι := IntegralVars γ σ s r n) 𝒮 hw hW hB hA (by omega) hι
  have hT : ∀ j l', sizedAtLevel w 6 (scaledDirection 𝒮 (unitDirection (ι := IntegralVars γ σ s r n) j) l') := fun j l' =>
    sizedAtLevel_scaledDirection 𝒮 hw hW hB hA hg2 hι _ (fun k => bounded_unitDirection j k) l'
  have hL : ∀ l', sizedAtLevel w 6 (scaledDirection 𝒮 (freeDirection (s := s) (r := r) n b) l') := fun l' =>
    sizedAtLevel_scaledDirection 𝒮 hw hW hB hA hg2 hι _ (fun k => bounded_freeDirection (r := r) b k) l'
  have hDetOne5 : ∀ I', sizedAtLevel w 10 (unitDirectionMatrix (ι := IntegralVars γ σ s r n) 𝒮 I').det := fun I' =>
    sizedAtLevel_det hw (by norm_num) (by rw [Fintype.card_fin]; exact hSLeW) _ fun j i => hT j (I' i)
  have hEntryBound : sizedAtLevel w 10 (borderedDet 𝒮 (freeDirection (s := s) (r := r) n b) I l) :=
    sizedAtLevel_det hw (by norm_num) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]; omega) _
      (sizedAtLevel_bordered_entries _ _ _ _ (fun j i => hT j (I i)) (fun i => hL (I i)) (fun j => hT j l) (hL l))
  have hDs : sizedAtLevel w 11 (denomScale 𝒮 n I) :=
    sizedAtLevel_mul hw (sizedAtLevel_mono hw (by norm_num) hMatrixBound) (hDetOne5 I)
  have hPs := sizedAtLevel_integralEquation 𝒮 hw b I l hEntryBound (hDetOne5 I) (sizedAtLevel_coefficient_sum 𝒮 hw hDetOne5 hNLeW hcard b I l) hDs hNLeW
  refine ⟨denomScale 𝒮 n I, integralEquationPoly 𝒮 n b I l, ?_, ?_, ?_⟩
  · have hPowElevenLeNineteen : w ^ 11 ≤ w ^ 19 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact sized_mono hDs (hPowElevenLeNineteen.trans hfin) (hPowElevenLeNineteen.trans hfin)
  · exact sized_mono hPs hfin hfin
  intro S _ S' _ _ c u t ϑ
  dsimp only
  have hpc : (algebraMap S S' ∘ Sum.elim c u) ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  have hVanishIff : evalCoeffPoly (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → (𝒮.Regular2 (algebraMap S S' ∘ c) t ϑ ↔
      evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (liftedRegularityGuard (ι := IntegralVars γ σ s r n) 𝒮) ≠ 0) := fun hDetNe27 => by
    rw [evalCoeffPoly_guard, hpc]
    exact regular_iff_prod_ne_zero_of_eval_zero 𝒮 t ϑ _ l hDetNe27
  have hEvalEq : evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (denomScale 𝒮 n I) =
      evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (liftedRegularityGuard (ι := IntegralVars γ σ s r n) 𝒮) *
        evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (unitDirectionMatrix (ι := IntegralVars γ σ s r n) 𝒮 I).det :=
    Polynomial.eval₂_mul _ _
  constructor
  · intro hWSpec3 hDetNe27 hD
    rw [hEvalEq] at hD
    have hΔ := left_ne_zero_of_mul hD
    have hFactorNeZero6 := right_ne_zero_of_mul hD
    rw [evalCoeffPoly_unitMatrix_det 𝒮 _ t ϑ I hΔ] at hFactorNeZero6
    have hBelowFind : 𝒮.logDerivMinor (algebraMap S S' ∘ c) t ϑ I ≠ 0 := right_ne_zero_of_mul hFactorNeZero6
    have hreg := (hVanishIff hDetNe27).mpr hΔ
    obtain ⟨y, hy⟩ := BorderedMatrixIdentities.exists_jacobian_solution (Matrix.of fun j i =>
      𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) hBelowFind
      (fun i => 𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) 0) (I i))
    have hWitness : ∀ j, 𝒮.logDeriv4 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ directionVectors u b) y) (I j) = 0 :=
      fun j => by rw [SumLift.log_deriv_direction_sum_elim_eq_add_sum]; exact hy j
    rw [evalCoeffPoly_integralEquation 𝒮 c u t ϑ b I l hΔ hBelowFind y hWitness, hWSpec3 hreg y hBelowFind hWitness, mul_zero]
  · intro hRegularApply hreg y hBelowFind hWitness
    have hΔ := (hVanishIff hreg.1).mp hreg
    have hm0 : evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (unitDirectionMatrix (ι := IntegralVars γ σ s r n) 𝒮 I).det ≠ 0 := by
      rw [evalCoeffPoly_unitMatrix_det 𝒮 _ t ϑ I hΔ]
      exact mul_ne_zero (pow_ne_zero _ hΔ) hBelowFind
    have hP := hRegularApply hreg.1 (by rw [hEvalEq]; exact mul_ne_zero hΔ hm0)
    rw [evalCoeffPoly_integralEquation 𝒮 c u t ϑ b I l hΔ hBelowFind y hWitness] at hP
    refine (mul_eq_zero.mp hP).resolve_left ?_
    rw [hEvalEq]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hΔ hm0)) (pow_ne_zero _ hm0)

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
