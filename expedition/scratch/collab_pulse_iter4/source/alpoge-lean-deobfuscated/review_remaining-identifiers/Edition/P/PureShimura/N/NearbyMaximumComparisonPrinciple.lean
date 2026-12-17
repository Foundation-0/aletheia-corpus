/- Reading edition
Collects matrix cast, commutation and intertwining lemmas for rational matrices and
centralizer spans, then defines a nearby maximum comparison property and assembles it from
base configuration and transition inputs.
-/

import Mathlib
import P.PureShimura.M.ModularFunctionBoundStatements
import P.PureShimura.Z.ZilberPinkInputStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix Complex
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer

abbrev rebasedDomain (D : Datum2) (y : Vec2 D.n ℝ) (hy : y ∈ D.X) : Datum2 := ⟨D.n, D.L, y, connectedComponentIn_subset _ _ hy⟩

theorem rebasedDomain_X (D : Datum2) (y : Vec2 D.n ℝ) (hy : y ∈ D.X) : (rebasedDomain D y hy).X = D.X := by
  show connectedComponentIn (periodPoints2 D.L) y = connectedComponentIn (periodPoints2 D.L) D.y₀
  exact (connectedComponentIn_eq hy).symm

theorem isHolomorphic_mul_fun (D : Datum2) (f g : Vec2 D.n ℝ → ℂ) (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) :
    D.IsHolomorphicAtIdentity (fun x => f x * g x) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  obtain ⟨ψ, hψ, hPsiEq⟩ := hg
  exact ⟨fun z => φ z * ψ z, hφ.mul hψ, fun y hy => by simp only [hfφ y hy, hPsiEq y hy]⟩

theorem isHolomorphic_pow (D : Datum2) (f : Vec2 D.n ℝ → ℂ) (hf : D.IsHolomorphicAtIdentity f) (k : ℕ) : D.IsHolomorphicAtIdentity (fun x => f x ^ k) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  exact ⟨fun z => φ z ^ k, hφ.pow k, fun y hy => by simp only [hfφ y hy]⟩

theorem realSquareMatrix_mul {n : ℕ} (A B : SquareMatrix n ℚ) : realSquareMatrix (A * B) = realSquareMatrix A * realSquareMatrix B := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa [realSquareMatrix] using h

theorem ratCast_matrix_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (B : Matrix (Fin b) (Fin c) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa using h

theorem ratCast_mulVec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (x : Vec2 b ℚ) :
    countable_algebraicClosure_rat (A *ᵥ x) = A.map (Rat.cast : ℚ → ℝ) *ᵥ countable_algebraicClosure_rat x := by
  ext i
  simp [countable_algebraicClosure_rat, Matrix.mulVec, dotProduct]

theorem centralizer_commutes_ad (D : Datum2) (ω : SquareMatrix D.n ℚ) (hω : ω ∈ boundedIntegralGeneratorData D) (x : Vec2 D.n ℝ) :
    realSquareMatrix ω * ad D.L ℝ x = ad D.L ℝ x * realSquareMatrix ω := by
  have key : ∀ i, realSquareMatrix ω * (D.L.c i).map (Int.cast : ℤ → ℝ) = (D.L.c i).map (Int.cast : ℤ → ℝ) * realSquareMatrix ω := by
    intro i
    have h := hω (Pi.single i 1)
    have hs : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
      simp [ad, Pi.single_apply]
    rw [hs] at h
    have h2 := congrArg (fun M : SquareMatrix D.n ℚ => M.map (Rat.cast : ℚ → ℝ)) h
    simp only [ratCast_matrix_mul, Matrix.map_map] at h2
    have hc : ((Rat.cast : ℚ → ℝ) ∘ (Int.cast : ℤ → ℚ)) = (Int.cast : ℤ → ℝ) := by
      funext z; simp
    rw [hc] at h2
    exact h2
  simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, key]

theorem span_commutes_ad (D : Datum2) (P : SquareMatrix D.n ℝ) (hP : P ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D)) (x : Vec2 D.n ℝ) :
    P * ad D.L ℝ x = ad D.L ℝ x * P := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact centralizer_commutes_ad D ω hω x
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem span_commutes_of_generators (D : Datum2) (T : SquareMatrix D.n ℝ) (hT : ∀ ω ∈ boundedIntegralGeneratorData D, realSquareMatrix ω * T = T * realSquareMatrix ω) (Q : SquareMatrix D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D)) : Q * T = T * Q := by
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hT ω hω
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem intertwiner_span_transport (D D' : Datum2) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (hg : ∀ ω ∈ boundedIntegralGeneratorData D', ∃ ω' ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D), g * realSquareMatrix ω = ω' * g) (P : SquareMatrix D'.n ℝ)
    (hP : P ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D')) : ∃ Q ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D), g * P = Q * g := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hg ω hω
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨matA, hQa, haEq5⟩ := ha
    obtain ⟨AlgNumbers, hQb, hbEq5⟩ := hb
    exact ⟨matA + AlgNumbers, Submodule.add_mem _ hQa hQb, by rw [Matrix.mul_add, haEq5, hbEq5, Matrix.add_mul]⟩
  | smul r a _ ha =>
    obtain ⟨matA, hQa, haEq5⟩ := ha
    exact ⟨r • matA, Submodule.smul_mem _ r hQa, by rw [Matrix.mul_smul, haEq5, Matrix.smul_mul]⟩

theorem cancel_right_of_full_rank {m p q : ℕ} (g : Matrix (Fin m) (Fin p) ℝ) (hg : g.rank = m) (A B : Matrix (Fin q) (Fin m) ℝ)
    (h : A * g = B * g) : A = B := by
  have htop : LinearMap.range g.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hg
  have hWitness : ∀ y, A *ᵥ y = B *ᵥ y := by
    intro y
    have hy : y ∈ LinearMap.range g.mulVecLin := by rw [htop]; exact Submodule.mem_top
    obtain ⟨x, rfl⟩ := hy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]
  ext i k
  have := congrFun (hWitness (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem exists_denomBound {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : ∃ B, hasBoundedDenominator B α := by
  refine ⟨∏ i, ∏ j, (α i j).den, ∏ i, ∏ j, (α i j).den, ?_, le_refl _, ?_⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _
  · intro i j
    exact (Finset.dvd_prod_of_mem (fun j => (α i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (α i j).den) (Finset.mem_univ i))

theorem intertwiner_conj_involution (D₀ D D' : Datum2) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ)
    (t₀ : SquareMatrix D₀.n ℚ) (t : SquareMatrix D.n ℚ) (t' : SquareMatrix D'.n ℚ) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (ht : t * ι = ι * t₀) (htc : ∀ ω ∈ boundedIntegralGeneratorData D, ω * t = t * ω)
    (ht' : t' * ι' = ι' * t₀) (hTC : ∀ ω ∈ boundedIntegralGeneratorData D', ω * t' = t' * ω)
    (hIndexEq15 : g * ι'.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ))
    (hg : ∀ ω ∈ boundedIntegralGeneratorData D', ∃ ω' ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D), g * realSquareMatrix ω = ω' * g)
    (hSpanTop9 : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : SquareMatrix D'.n ℚ) (x : Vec2 D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x}) : g * realSquareMatrix t' = realSquareMatrix t * g := by
  have hComm : ∀ Q ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D), Q * realSquareMatrix t = realSquareMatrix t * Q := by
    intro Q hQ
    exact span_commutes_of_generators D (realSquareMatrix t) (fun ω hω => by rw [← realSquareMatrix_mul, ← realSquareMatrix_mul, htc ω hω]) Q hQ
  have hι : realSquareMatrix t * ι.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ) * realSquareMatrix t₀ := by
    simp only [realSquareMatrix]; rw [← ratCast_matrix_mul, ← ratCast_matrix_mul, ht]
  have hι' : realSquareMatrix t' * ι'.map (Rat.cast : ℚ → ℝ) = ι'.map (Rat.cast : ℚ → ℝ) * realSquareMatrix t₀ := by
    simp only [realSquareMatrix]; rw [← ratCast_matrix_mul, ← ratCast_matrix_mul, ht']
  have hgen : ∀ v : Vec2 D'.n ℚ, g *ᵥ (realSquareMatrix t' *ᵥ countable_algebraicClosure_rat v) = realSquareMatrix t *ᵥ (g *ᵥ countable_algebraicClosure_rat v) := by
    intro v
    have hWitness : v ∈ Submodule.span ℚ {v | ∃ (ω : SquareMatrix D'.n ℚ) (x : Vec2 D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x} := hSpanTop9 Submodule.mem_top
    induction hWitness using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ω, x, hω, rfl⟩ := hy
      obtain ⟨ω', hOmegaMem, e⟩ := hg ω hω
      have h1 : countable_algebraicClosure_rat (ω *ᵥ ι' *ᵥ x) = realSquareMatrix ω *ᵥ (ι'.map (Rat.cast : ℚ → ℝ) *ᵥ countable_algebraicClosure_rat x) := by
        rw [ratCast_mulVec, ratCast_mulVec] <;> rfl
      have hc : realSquareMatrix t' * realSquareMatrix ω = realSquareMatrix ω * realSquareMatrix t' := by rw [← realSquareMatrix_mul, ← realSquareMatrix_mul, hTC ω hω]
      have key : g * (realSquareMatrix t' * (realSquareMatrix ω * ι'.map (Rat.cast : ℚ → ℝ))) =
          realSquareMatrix t * (g * (realSquareMatrix ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
        calc g * (realSquareMatrix t' * (realSquareMatrix ω * ι'.map (Rat.cast : ℚ → ℝ)))
            = g * (realSquareMatrix ω * (realSquareMatrix t' * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← Matrix.mul_assoc (realSquareMatrix t'), hc, Matrix.mul_assoc]
          _ = ω' * (g * ι'.map (Rat.cast : ℚ → ℝ) * realSquareMatrix t₀) := by
              rw [hι', ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = ω' * (realSquareMatrix t * ι.map (Rat.cast : ℚ → ℝ)) := by rw [hIndexEq15, ← hι]
          _ = realSquareMatrix t * (ω' * ι.map (Rat.cast : ℚ → ℝ)) := by
              rw [← Matrix.mul_assoc, hComm ω' hOmegaMem, Matrix.mul_assoc]
          _ = realSquareMatrix t * (g * (realSquareMatrix ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← hIndexEq15, ← Matrix.mul_assoc ω', ← e, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.mulVec_mulVec]
      rw [key]
    | zero =>
      have hLinear13 : countable_algebraicClosure_rat (0 : Vec2 D'.n ℚ) = 0 := by ext i; simp [countable_algebraicClosure_rat]
      simp [hLinear13]
    | add a b _ _ ha hb =>
      have hLinear13 : countable_algebraicClosure_rat (a + b) = countable_algebraicClosure_rat a + countable_algebraicClosure_rat b := by ext i; simp [countable_algebraicClosure_rat]
      simp only [hLinear13, Matrix.mulVec_add, ha, hb]
    | smul r a _ ha =>
      have hLinear13 : countable_algebraicClosure_rat (r • a) = (r : ℝ) • countable_algebraicClosure_rat a := by ext i; simp [countable_algebraicClosure_rat]
      simp only [hLinear13, Matrix.mulVec_smul, ha]
  ext a b
  have h := congrFun (hgen (Pi.single b 1)) a
  have hs : countable_algebraicClosure_rat (Pi.single b (1 : ℚ)) = Pi.single b (1 : ℝ) := by
    ext i; by_cases h : i = b <;> simp [countable_algebraicClosure_rat, Pi.single_apply, h]
  rw [hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single_one] using h


theorem span_conj_by_automorphism (D : Datum2) (α : SquareMatrix D.n ℚ) (hα : D.EquivariantBasisChanges D α) (hDetUnit12 : IsUnit α.det) (Q : SquareMatrix D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D)) : ∃ Q' ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D), Q' * realSquareMatrix α = realSquareMatrix α * Q := by
  have hinv : α * α⁻¹ = 1 := Matrix.mul_nonsing_inv α hDetUnit12
  have hinv' : α⁻¹ * α = 1 := Matrix.nonsing_inv_mul α hDetUnit12
  have hAdIntertwine : ∀ x, α * ad D.L ℚ x = ad D.L ℚ (α *ᵥ x) * α := hα.2.2.1
  have h1 : ∀ z, α * ad D.L ℚ (α⁻¹ *ᵥ z) = ad D.L ℚ z * α := by
    intro z
    have := hAdIntertwine (α⁻¹ *ᵥ z)
    rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at this
  have hk : ∀ z, α⁻¹ * ad D.L ℚ z = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by
    intro z
    calc α⁻¹ * ad D.L ℚ z = α⁻¹ * ad D.L ℚ z * (α * α⁻¹) := by rw [hinv, mul_one]
      _ = α⁻¹ * (ad D.L ℚ z * α) * α⁻¹ := by simp only [mul_assoc]
      _ = α⁻¹ * (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * α⁻¹ := by rw [h1]
      _ = (α⁻¹ * α) * ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by simp only [mul_assoc]
      _ = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by rw [hinv', one_mul]
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq, rfl⟩ := hy
    refine ⟨realSquareMatrix (α * q * α⁻¹), ⟨α * q * α⁻¹, ?_, rfl⟩ |> Submodule.subset_span, ?_⟩
    · intro z
      calc α * q * α⁻¹ * ad D.L ℚ z = α * (q * (α⁻¹ * ad D.L ℚ z)) := by simp only [mul_assoc]
        _ = α * (q * (ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹)) := by rw [hk z]
        _ = α * (ad D.L ℚ (α⁻¹ *ᵥ z) * q * α⁻¹) := by rw [← mul_assoc q, hq]
        _ = (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * (q * α⁻¹) := by simp only [mul_assoc]
        _ = (ad D.L ℚ z * α) * (q * α⁻¹) := by rw [h1]
        _ = ad D.L ℚ z * (α * q * α⁻¹) := by simp only [mul_assoc]
    · rw [← realSquareMatrix_mul, ← realSquareMatrix_mul]
      congr 1
      simp only [mul_assoc, hinv', mul_one]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨matA, hQa, haEq5⟩ := ha
    obtain ⟨AlgNumbers, hQb, hbEq5⟩ := hb
    exact ⟨matA + AlgNumbers, Submodule.add_mem _ hQa hQb, by rw [add_mul, mul_add, haEq5, hbEq5]⟩
  | smul r a _ ha =>
    obtain ⟨matA, hQa, haEq5⟩ := ha
    exact ⟨r • matA, Submodule.smul_mem _ r hQa, by rw [smul_mul_assoc, mul_smul_comm, haEq5]⟩

theorem isUnit_det_of_real (D : Datum2) (α : SquareMatrix D.n ℚ) (hu : IsUnit (realSquareMatrix α).det) : IsUnit α.det := by
  have h : (realSquareMatrix α).det = ((α.det : ℚ) : ℝ) := by
    have h := RingHom.map_det (Rat.castHom ℝ) α
    simpa [realSquareMatrix, RingHom.mapMatrix_apply] using h.symm
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h, h0, Rat.cast_zero] at hu
  exact not_isUnit_zero hu

theorem hasUniformSpreadGain_mono_le (D : Datum2) (Z Z' : ℕ) (y : Vec2 D.n ℝ) (h : IsReduced2 D Z y) (hDataZ : Z ≤ Z') : IsReduced2 D Z' y := by
  refine ⟨h.1, fun a ha => ?_⟩
  have h1 := h.2 a ha
  have hq : 0 ≤ countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ D.twistedKillingForm y *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) := by
    by_contra hneg
    push_neg at hneg
    have : (Z : ℝ) * (countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ D.twistedKillingForm y *ᵥ countable_algebraicClosure_rat (matrixCentralizer a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le
    linarith
  calc (1 : ℝ) ≤ Z * (countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ D.twistedKillingForm y *ᵥ countable_algebraicClosure_rat (matrixCentralizer a)) := h1
    _ ≤ Z' * (countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ D.twistedKillingForm y *ᵥ countable_algebraicClosure_rat (matrixCentralizer a)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hDataZ) hq

def NearbyMaximumComparison (c : ℕ) (D : Datum2) (X : ℕ) (t : Fin 2 → SquareMatrix D.n ℚ) (i : Fin 2) : Prop :=
  ∀ B (Z k : ℕ) (f : Vec2 D.n ℝ → ℂ), 0 < k → D.IsHolomorphicAtIdentity f → ∀ l, HasCompatibleGaloisLift D B (t i) l → ∀ x ∈ IsTrivialOn D (realSquareMatrix l),
    (∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D k f y ≤ 1) → IsReduced2 D Z x →
      ∃ y ∈ IsTrivialOn D (realSquareMatrix l), IsReduced2 D ((X + 2) ^ c) y ∧ norm2 D k f x ≤ (X + Z + 2) ^ (c * k) * norm2 D k f y

theorem nearbyMaximumComparison_mono (c c' : ℕ) (hc : c ≤ c') (D : Datum2) (X : ℕ) (t : Fin 2 → SquareMatrix D.n ℚ) (i : Fin 2)
    (h : NearbyMaximumComparison c D X t i) : NearbyMaximumComparison c' D X t i := by
  intro B Z k f hk hf l hl x hx hBound67 hProd
  obtain ⟨y, hy, hY1Spec, hBounds2⟩ := h B Z k f hk hf l hl x hx hBound67 hProd
  refine ⟨y, hy, hasUniformSpreadGain_mono_le D _ _ y hY1Spec (Nat.pow_le_pow_right (by omega) hc), hBounds2.trans ?_⟩
  have h0 : 0 ≤ norm2 D k f y := by unfold norm2; positivity
  apply mul_le_mul_of_nonneg_right _ h0
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hDataZ : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right k hc)

theorem nearbyMaximum_of_base_config (hTR : HasPairedFlagTransfer) (hStep59 : ModelDimensionFormula) (hFI : EmbeddingConjugacy) (hGenericPair : IsGenericPair)
    (D₀ : Datum2) (t₀ : Fin 2 → SquareMatrix D₀.n ℚ) (hBaseS : isIrreducibleDatum D₀)
    (D' : Datum2) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → SquareMatrix D'.n ℚ) (hS' : isIrreducibleDatum D')
    (hbc' : AdmissibleExtension D₀ D' ι' X' X') (hex' : ExponentVector D' ι' t₀ t') (i : Fin 2) (y' : Vec2 D'.n ℝ) (hy' : y' ∈ D'.X)
    (hRA : hasFamilySizeWithAdvice D' (realSquareMatrix (t' i))) (hInvol6 : t' i * t' i = 1) (hFix18 : reindexRat (t' i) y' = y')
    (P : SquareMatrix D'.n ℝ) (hPs : P ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D')) (hP0 : P ≠ 0) (hIdem10 : P * P = P)
    (hW : ∀ W : Submodule ℝ (Vec2 D'.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ killingMatrix2 D'.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D'.pp y', reindexRat (t' i) v = v → ad D'.L ℝ v *ᵥ x ∈ W) → W = ⊥) :
    ∃ c, ∀ D ι X t, isIrreducibleDatum D → D'.n = D.n → AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → NearbyMaximumComparison c D X t i := by
  have hX₁ : (rebasedDomain D' y' hy').X = D'.X := rebasedDomain_X D' y' hy'
  have hFamilyT : hasFamilySizeWithAdvice (rebasedDomain D' y' hy') (realSquareMatrix (t' i)) := ⟨hRA.1, by rw [hX₁]; exact hRA.2⟩
  have hInvolution : realSquareMatrix (t' i) * realSquareMatrix (t' i) = 1 := by
    rw [← realSquareMatrix_mul, hInvol6]
    ext a b
    by_cases h : a = b <;> simp [realSquareMatrix, Matrix.one_apply, h]
  obtain ⟨c, hc⟩ := hGenericPair (rebasedDomain D' y' hy') (realSquareMatrix (t' i)) P hFamilyT hInvolution hFix18 hW hP0 hIdem10
    (fun x => span_commutes_ad D' P hPs x)
  refine ⟨c, fun D ι X t hS hdim hbc hex => ?_⟩
  intro B Z k f hk hf l hl x hx hBound67 hProd
  obtain ⟨g, hGSpec7, hIndexEq15, hGLast2⟩ := hFI D₀ D' ι' D ι X' X' X X hBaseS hS' hS hbc' hbc hdim
  obtain ⟨hGBij, -⟩ := hTR D' D g hGSpec7
  obtain ⟨hgr, hgn, hGTwist, -⟩ := hGSpec7
  obtain ⟨α, ⟨hAlphaAd, hAlphaMem5, -⟩, hAlphaSpec⟩ := hl
  have hAlphaFamily : hasFamilySizeWithAdvice D (realSquareMatrix α) := connectedComponentIn_subset {g : SquareMatrix D.n ℝ | hasFamilySizeWithAdvice D g} 1 hAlphaMem5
  have hAlphaUnit : IsUnit (realSquareMatrix α) := (Matrix.isUnit_iff_isUnit_det _).2 hAlphaFamily.1.1
  have hconj : g * realSquareMatrix (t' i) = realSquareMatrix (t i) * g :=
    intertwiner_conj_involution D₀ D D' ι ι' (t₀ i) (t i) (t' i) g (hex i).1 (hex i).2 (hex' i).1 (hex' i).2 hIndexEq15 hGLast2
      hbc'.2.2.2.2.2
  have hCommute9 : realSquareMatrix l * realSquareMatrix α = realSquareMatrix α * realSquareMatrix (t i) := by rw [← realSquareMatrix_mul, ← realSquareMatrix_mul, hAlphaSpec]
  have hConjEq : (realSquareMatrix α * g) * realSquareMatrix (t' i) = realSquareMatrix l * (realSquareMatrix α * g) := by
    rw [Matrix.mul_assoc, hconj, ← Matrix.mul_assoc, ← hCommute9, Matrix.mul_assoc]
  have hRI' : isLieEmbeddingWithBasepoint (rebasedDomain D' y' hy') D (realSquareMatrix α * g) := by
    refine ⟨?_, hgn, ?_, ?_⟩
    · rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hAlphaFamily.1.1]
      exact hgr
    · intro z
      show realSquareMatrix α * g * ad D'.L ℝ z = ad D.L ℝ ((realSquareMatrix α * g) *ᵥ z) * (realSquareMatrix α * g)
      rw [Matrix.mul_assoc, hGTwist z, ← Matrix.mul_assoc, hAlphaFamily.1.2, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · show (realSquareMatrix α * g) *ᵥ y' ∈ D.X
      rw [← Matrix.mulVec_mulVec]
      exact hAlphaFamily.2 _ (hGBij.1 hy')
  obtain ⟨hbij, -, -, hRelProp, j, hjm, hJSpec6, hjSpec, -⟩ := hTR (rebasedDomain D' y' hy') D (realSquareMatrix α * g) hRI'
  have hWeightNe : ∀ z ∈ (rebasedDomain D' y' hy').X, blockMinGram (rebasedDomain D' y' hy') z ≠ 0 := by
    intro z hz
    have h := ((hStep59 (rebasedDomain D' y' hy') z hz).2.2.1 z hz).2.1
    exact norm_ne_zero_iff.2 h
  set f₁ : Vec2 D'.n ℝ → ℂ := fun z => f ((realSquareMatrix α * g) *ᵥ z) * (j z)⁻¹ ^ k with hf₁
  have hNormFormEq : ∀ z ∈ (rebasedDomain D' y' hy').X, norm2 (rebasedDomain D' y' hy') k f₁ z = norm2 D k f ((realSquareMatrix α * g) *ᵥ z) := by
    intro z hz
    have hjzSpec := (hjSpec z hz).1
    have hj0 : j z ≠ 0 := by
      intro h0
      apply hWeightNe z hz
      rw [← hjzSpec, h0]
      simp
    have ha : 0 < ‖j z‖ := norm_pos_iff.2 hj0
    have hG : 0 ≤ blockMinGram D ((realSquareMatrix α * g) *ᵥ z) := norm_nonneg _
    simp only [norm2, hf₁]
    rw [← hjzSpec, show (‖j z‖ ^ 2 * blockMinGram D ((realSquareMatrix α * g) *ᵥ z)) ^ k = (‖j z‖ ^ k) ^ 2 * blockMinGram D ((realSquareMatrix α * g) *ᵥ z) ^ k by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), norm_mul, norm_pow, norm_inv, inv_pow]
    field_simp
  have hF1Mem : (rebasedDomain D' y' hy').IsHolomorphicAtIdentity f₁ :=
    isHolomorphic_mul_fun _ _ _ ((hRelProp f).1 hf) (isHolomorphic_pow _ _ hJSpec6.1 k)
  have hMapsTrivial : ∀ z ∈ IsTrivialOn (rebasedDomain D' y' hy') (realSquareMatrix (t' i)), (realSquareMatrix α * g) *ᵥ z ∈ IsTrivialOn D (realSquareMatrix l) := by
    intro z hz
    refine ⟨hbij.1 hz.1, ?_⟩
    rw [Matrix.mulVec_mulVec, ← hConjEq, ← Matrix.mulVec_mulVec, hz.2]
  have hNormLeOne : ∀ z ∈ IsTrivialOn (rebasedDomain D' y' hy') (realSquareMatrix (t' i)), norm2 (rebasedDomain D' y' hy') k f₁ z ≤ 1 := by
    intro z hz
    rw [hNormFormEq z hz.1]
    exact hBound67 _ (hMapsTrivial z hz)
  have hCommSpan : ∀ ω : SquareMatrix D.n ℝ, ω * (realSquareMatrix α * g) = (realSquareMatrix α * g) * P → ω ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D) := by
    intro ω hω
    obtain ⟨Q, hQ, hQSpec⟩ := intertwiner_span_transport D D' g hGLast2 P hPs
    obtain ⟨Q', hQ', hQPrimeSpec⟩ := span_conj_by_automorphism D α hAlphaAd (isUnit_det_of_real D α hAlphaFamily.1.1) Q hQ
    have e1 : (ω * realSquareMatrix α) * g = (Q' * realSquareMatrix α) * g := by
      calc (ω * realSquareMatrix α) * g = ω * (realSquareMatrix α * g) := Matrix.mul_assoc _ _ _
        _ = realSquareMatrix α * g * P := hω
        _ = realSquareMatrix α * (g * P) := Matrix.mul_assoc _ _ _
        _ = realSquareMatrix α * (Q * g) := by rw [hQSpec]
        _ = (realSquareMatrix α * Q) * g := (Matrix.mul_assoc _ _ _).symm
        _ = (Q' * realSquareMatrix α) * g := by rw [hQPrimeSpec]
    have e2 := cancel_right_of_full_rank g (hgr.trans hgn) _ _ e1
    have hAlphaRank : (realSquareMatrix α).rank = D.n := by
      rw [Matrix.rank_of_isUnit _ hAlphaUnit, Fintype.card_fin]
    have hRankEq := cancel_right_of_full_rank (realSquareMatrix α) hAlphaRank _ _ e2
    rw [hRankEq]
    exact hQ'
  obtain ⟨x₁, hx₁, hgx⟩ := hbij.2.2 hx.1
  have hgx' : (realSquareMatrix α * g) *ᵥ x₁ = x := hgx
  have hX1Mem : x₁ ∈ IsTrivialOn (rebasedDomain D' y' hy') (realSquareMatrix (t' i)) := by
    refine ⟨hx₁, ?_⟩
    apply hbij.2.1 (hFamilyT.2 x₁ hx₁) hx₁
    show (realSquareMatrix α * g) *ᵥ (realSquareMatrix (t' i) *ᵥ x₁) = (realSquareMatrix α * g) *ᵥ x₁
    rw [Matrix.mulVec_mulVec, hConjEq, ← Matrix.mulVec_mulVec, hgx', hx.2]
  obtain ⟨y₁, hy₁, hY1Spec, hBounds2⟩ := hc D (realSquareMatrix α * g) X Z k f₁ hS hRI' hCommSpan hbc.2.2.2.2.1 hk hF1Mem hNormLeOne x₁ hX1Mem
    ((congrArg (IsReduced2 D Z) hgx').mpr hProd)
  refine ⟨(realSquareMatrix α * g) *ᵥ y₁, hMapsTrivial y₁ hy₁, hY1Spec, ?_⟩
  have e1 := hNormFormEq x₁ hx₁
  have e2 := hNormFormEq y₁ hy₁.1
  rw [hgx'] at e1
  rw [← e1]
  exact le_of_le_of_eq hBounds2 (congrArg _ e2)

theorem maxComparison_of_inputs (hTR : HasPairedFlagTransfer) (hStep59 : ModelDimensionFormula) (hFI : EmbeddingConjugacy) (hGenericPair : IsGenericPair) (hBC : BoundedCenterConfiguration) (hHK : DomainModelTransitionAndLift) : pointNormComparison := by
  intro D₀ y₀ t₀ hEstimate n
  obtain ⟨boundB, τB, -, hB⟩ := hBC D₀ y₀ t₀ hEstimate n
  obtain ⟨cH, hH⟩ := hHK n
  have hBaseS : isIrreducibleDatum D₀ := hEstimate.chartData2.1
  have hy₀ : y₀ ∈ D₀.X := hEstimate.chartData2.2.2.2
  have hUniformBound : ∀ (m : ℕ) (i : Fin 2), ∃ c, ∀ D ι X t, isIrreducibleDatum D → D.n ≤ n → D.n = m → AdmissibleExtension D₀ D ι X X →
      ExponentVector D ι t₀ t → NearbyMaximumComparison c D X t i := by
    intro m i
    by_cases hm : ∃ (D' : Datum2) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → SquareMatrix D'.n ℚ),
        isIrreducibleDatum D' ∧ D'.n ≤ n ∧ D'.n = m ∧ AdmissibleExtension D₀ D' ι' X' X' ∧ ExponentVector D' ι' t₀ t'
    · obtain ⟨D', ι', X', t', hS', hn', hm', hbc', hex'⟩ := hm
      obtain ⟨-, -, -, hBi⟩ := hB D' ι' X' t' hS' hn' hbc' hex'
      obtain ⟨biWitness, hInvol6, hFix18, ⟨P, hPs, hP0, hIdem10, hW⟩, -⟩ := hBi i
      have hy' : reindexRat ι' y₀ ∈ D'.X := hbc'.2.2.2.1 y₀ hy₀
      obtain ⟨B₀, hB₀⟩ := exists_denomBound (t' i)
      have hRA : hasFamilySizeWithAdvice D' (realSquareMatrix (t' i)) :=
        (hH D' X' hn' hS' hbc'.2.2.2.2.1 B₀ (t' i) (reindexRat ι' y₀) 0 biWitness hB₀).1
      obtain ⟨c, hc⟩ := nearbyMaximum_of_base_config hTR hStep59 hFI hGenericPair D₀ t₀ hBaseS D' ι' X' t' hS' hbc' hex' i (reindexRat ι' y₀) hy' hRA hInvol6 hFix18
        P hPs hP0 hIdem10 hW
      exact ⟨c, fun D ι X t hS _ hD hbc hex => hc D ι X t hS (hm'.trans hD.symm) hbc hex⟩
    · exact ⟨0, fun D ι X t hS hn hD hbc hex => absurd ⟨D, ι, X, t, hS, hn, hD, hbc, hex⟩ hm⟩
  choose cf hcf using hUniformBound
  refine ⟨∑ m ∈ Finset.range (n + 1), ∑ j, cf m j, (), trivial, fun D ι X t hS hn hbc hex => ?_⟩
  intro B Z k f hk hf i l hl x hx hBound67 hProd
  have hle : cf D.n i ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j := by
    calc cf D.n i ≤ ∑ j, cf D.n j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j :=
        Finset.single_le_sum (f := fun m => ∑ j, cf m j) (fun m _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  exact nearbyMaximumComparison_mono _ _ hle D X t i (hcf D.n i D ι X t hS hn rfl hbc hex) B Z k f hk hf l hl x hx hBound67 hProd

end PureShimura2.ModularFunctionBounds
