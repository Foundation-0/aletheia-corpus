/- Reading edition
Relates matrices to flattened column vectors and studies rational subspaces cut out by
idempotent projectors, showing their dimension equals the projector trace and that
nondegenerate subspaces admit compatible projectors.
-/

import P.Siegel.T.TransportedSymplecticProjectors
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def ratCastMatrix2 (K : Type) [Field K] {a b : Type} (X : Matrix a b ℚ) : Matrix a b K := X.map Rat.cast
def baseChangeSubmodule (K : Type) [Field K] {a b : Type} (U : Submodule ℚ (Matrix a b ℚ)) : Submodule K (Matrix a b K) :=
  Submodule.span K (ratCastMatrix2 K '' (U : Set (Matrix a b ℚ)))
def unflatten2 {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : Matrix ι ρ R := Matrix.of fun i j => Y (i, j) ()
theorem flatten_unflatten2 {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : vectorize (unflatten2 Y) = Y := rfl
theorem flatten_sub {ι ρ : Type} (X Y : Matrix ι ρ ℂ) : vectorize (X - Y) = vectorize X - vectorize Y := rfl
theorem flatten_smul2 {ι ρ : Type} (c : ℂ) (X : Matrix ι ρ ℂ) : vectorize (c • X) = c • vectorize X := rfl
theorem ratCastMatrix_mul {K : Type} [Field K] [CharZero K] {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) :
    ratCastMatrix2 K (X * Y) = ratCastMatrix2 K X * ratCastMatrix2 K Y := Matrix.map_mul (f := Rat.castHom K)
theorem ratCast_matrix_injective2 {K : Type} [Field K] [CharZero K] {a b : Type} {X Y : Matrix a b ℚ} (h : ratCastMatrix2 K X = ratCastMatrix2 K Y) : X = Y := by
  ext i j; exact Rat.cast_injective (congrFun (congrFun h i) j)
theorem ratCastMatrix_intCast {a b : Type} (X : Matrix a b ℤ) : ratCastMatrix2 ℂ (X.map Int.cast) = intToComplex3 X := by ext; simp [intToComplex3, ratCastMatrix2]
theorem boundedDenom_ratMatrix_const {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : HasBoundedDenominator4 fun _ => ratCastMatrix2 ℂ X := by
  obtain ⟨N, hN, m, h⟩ := isRational_ratCast fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem HasBoundedDenominator4.embed2 {a b : Type} {X : ℕ → Matrix a b ℂ} (h : HasBoundedDenominator4 X) (K : ℕ) : ∃ Y, X K = ratCastMatrix2 ℂ Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h K
  refine ⟨(D : ℚ)⁻¹ • Z.map Int.cast, ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℂ) ≠ 0 by exact_mod_cast hD.ne') (X K), e]; ext; simp [ratCastMatrix2, intToComplex3]
def projectionFixedSubmodule (π : Matrix (ι × ρ) (ι × ρ) ℚ) : Submodule ℚ (Matrix ι ρ ℚ) where
  carrier := {x | π * vectorize x = vectorize x}
  zero_mem' := Matrix.mul_zero π
  add_mem' h h' := (Matrix.mul_add π _ _).trans (congrArg₂ (· + ·) h h')
  smul_mem' c _ h := (Matrix.mul_smul π c _).trans (congrArg (c • ·) h)
def projectionColumn {ι ρ R : Type} (π : Matrix (ι × ρ) (ι × ρ) R) (q : ι × ρ) : Matrix ι ρ R := Matrix.of fun i j => π (i, j) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem projColumn_mem_fixedSubspace {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) (q : ι × ρ) : projectionColumn π q ∈ projectionFixedSubmodule π := by
  ext p k; exact congrFun (congrFun h p) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem mem_baseChange_iff {K : Type} [Field K] [CharZero K] {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) {X : Matrix ι ρ K} :
    X ∈ baseChangeSubmodule K (projectionFixedSubmodule π) ↔ ratCastMatrix2 K π * vectorize X = vectorize X := by
  refine ⟨fun hX => ?_, fun e => ?_⟩
  · induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact (ratCastMatrix_mul π (vectorize y)).symm.trans (congrArg (ratCastMatrix2 K) hy)
    | zero => exact Matrix.mul_zero _
    | add x y _ _ a b => exact (Matrix.mul_add _ _ _).trans (congrArg₂ (· + ·) a b)
    | smul c x _ a => exact (Matrix.mul_smul _ c _).trans (congrArg (c • ·) a)
  · have : X = ∑ q : ι × ρ, X q.1 q.2 • ratCastMatrix2 K (projectionColumn π q) := by
      ext i j; simpa [Matrix.sum_apply, mul_apply, ratCastMatrix2, projectionColumn, vectorize, mul_comm] using (congrFun (congrFun e (i, j)) ()).symm
    rw [this]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, projColumn_mem_fixedSubspace h q, rfl⟩)
def vecToMatrixEquiv (ι ρ : Type) : (ι × ρ → ℚ) ≃ₗ[ℚ] Matrix ι ρ ℚ where
  toFun y := Matrix.of fun i j => y (i, j)
  invFun X p := X p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem finrank_fixedSubspace_eq_trace {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) : (Module.finrank ℚ (projectionFixedSubmodule π) : ℚ) = π.trace := by
  have : LinearMap.IsProj (projectionFixedSubmodule π) ((vecToMatrixEquiv ι ρ).conj (toLin' π)) :=
    ⟨fun x => show π * (π * vectorize x) = π * vectorize x by rw [← Matrix.mul_assoc, h], fun x hx => congrArg unflatten2 hx⟩
  rw [← this.trace, LinearMap.trace_conj', trace_toLin'_eq]
theorem exists_orthogonal_projection2 (B : Submodule ℚ (Matrix ι ρ ℚ)) {O : Matrix ι ι ℚ} {ε : ℚ} (hO : Oᵀ = ε • O)
    (nd : ∀ x ∈ B, (∀ y ∈ B, (xᵀ * (O * y)).trace = 0) → x = 0) :
    ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, π * π = π ∧ πᵀ * blockDiag ρ O = blockDiag ρ O * π ∧ B = projectionFixedSubmodule π := by
  let β : LinearMap.BilinForm ℚ (Matrix ι ρ ℚ) := LinearMap.mk₂ ℚ (fun x y => (xᵀ * (O * y)).trace)
    (by simp [Matrix.add_mul]) (by simp) (by simp [Matrix.mul_add]) (by simp)
  have hRefl : β.IsRefl := fun x y h => by
    change (yᵀ * (O * x)).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hO, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, show (xᵀ * (O * y)).trace = 0 from h, smul_zero]
  have c : IsCompl B (β.orthogonal B) := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hRefl).2
    (Submodule.disjoint_def.2 fun x a b => nd x a fun y hy => hRefl _ _ (b y hy))
  obtain ⟨f, f1, f2⟩ : ∃ f : Matrix ι ρ ℚ →ₗ[ℚ] Matrix ι ρ ℚ, (∀ x ∈ B, f x = x) ∧ ∀ x ∈ β.orthogonal B, f x = 0 :=
    ⟨LinearMap.ofIsCompl c B.subtype 0, fun x h => LinearMap.ofIsCompl_apply_left c ⟨x, h⟩,
      fun x h => LinearMap.ofIsCompl_apply_right c ⟨x, h⟩⟩
  have hProj : ∀ x, f x ∈ B ∧ x - f x ∈ β.orthogonal B := fun x => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top ▸ Submodule.mem_top (x := x))
    rw [map_add, f1 a ha, f2 b hb, add_zero, add_sub_cancel_left]; exact ⟨ha, hb⟩
  obtain ⟨π, hπ⟩ : ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, ∀ x, π * vectorize x = vectorize (f x) :=
    ⟨LinearMap.toMatrix' ((vecToMatrixEquiv ι ρ).symm.conj f), fun x => by
      ext p k; exact congrFun (LinearMap.toMatrix'_mulVec ((vecToMatrixEquiv ι ρ).symm.conj f) ((vecToMatrixEquiv ι ρ).symm x)) p⟩
  have ext : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℚ, (∀ x y : Matrix ι ρ ℚ, (vectorize x)ᵀ * (X * vectorize y) = (vectorize x)ᵀ * (Y * vectorize y)) →
      X = Y := fun X Y h => by
    ext p q; simpa [mul_apply, vectorize, projectionColumn, one_apply] using congrFun (congrFun (h (projectionColumn 1 p) (projectionColumn 1 q)) ()) ()
  refine ⟨π, ext _ _ fun x y => by rw [Matrix.mul_assoc, hπ, hπ, f1 _ (hProj y).1], ext _ _ fun x y => ?_,
    Submodule.ext fun x => ⟨fun h => (hπ x).trans (by rw [f1 x h]), fun h => ?_⟩⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ πᵀ, ← transpose_mul, hπ, hπ, blockDiag_mul_vectorize, blockDiag_mul_vectorize, vectorize_transpose_mul, vectorize_transpose_mul]
    have a : β _ _ = 0 := (hProj y).2 _ (hProj x).1
    have b : β _ _ = 0 := hRefl _ _ ((hProj x).2 _ (hProj y).1)
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at a b
    ext; exact a.trans b.symm
  · rw [show x = f x from congrArg unflatten2 (h.symm.trans (hπ x))]; exact (hProj x).1
theorem divisible_of_entrywise_divisible {a : Type} [Fintype a] {X : ℕ → Matrix a Unit ℂ}
    (h : ∀ q, IsAsymptoticallyDivisible fun K => (Matrix.of fun _ _ => X K q () : Matrix Unit Unit ℂ)) : IsAsymptoticallyDivisible X := fun N hN => by
  choose K₀ h0 h using fun q => h q N hN
  refine ⟨∏ q, K₀ q, Finset.prod_pos fun q _ => h0 q, fun K a b => ?_⟩
  choose Z e using fun q => h q K a ((Finset.dvd_prod_of_mem _ (Finset.mem_univ q)).trans b)
  exact ⟨Matrix.of fun q _ => Z q () (), by ext q k; exact congrFun (congrFun (e q) ()) ()⟩
omit [DecidableEq ι] [DecidableEq ρ] in
theorem trace_skew_form {O : Matrix ι ι ℂ} (hO : Oᵀ = -O) {μ : Matrix ρ ρ ℂ} (hμ : μ.IsSymm) (x y : Matrix ι ρ ℂ) :
    ((yᵀ * O * x - xᵀ * O * y) * μ).trace = -2 * (xᵀ * (O * (y * μ))).trace := by
  rw [Matrix.sub_mul, trace_sub, ← trace_transpose (yᵀ * O * x * μ), transpose_mul, hμ.eq, trace_mul_comm]
  simp [hO, Matrix.mul_assoc]; ring
def GeometricPointStabilizers (Ω : Matrix ι ι ℤ) (c : ℂ) (a : Matrix ι ι ℂ) (v : Matrix ι ρ ℂ) (S : Matrix ρ ρ ℂ) : BlockMatrix ι ρ ℂ :=
  fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * hMem8 Ω)) 0) (fromBlocks (-c • 1) S 0 (c • 1))
theorem cellsFromWires {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ thetaTwo2 : (ι → ℂ) → ℂ} (D : ActionCompatibilityData Ω χ J Θ) (D' : ActionCompatibilityData Ω χ' J' thetaTwo2)
    (F : ProjectiveThetaEmbedding Ω Θ) (F' : ProjectiveThetaEmbedding Ω thetaTwo2) {v v' : Matrix ι ρ ℝ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → BlockMatrix ι ρ ℤ}
    (M : AffineThetaData Ω σ Θ thetaTwo2 (v.map ofReal) (v'.map ofReal) s s' U) (hSignSq : s.IsSymm) (hSymmPrime : s'.IsSymm) (pos : (-(realSquareMatrix Ω * J)).PosDef)
    {B : Submodule ℚ (Matrix ι ρ ℚ)} {L : Submodule ℚ (Matrix ρ ρ ℚ)} {O : Matrix ι ι ℚ} (hO : O = Ω.map Int.cast)
    (hL : ∀ S ∈ L, S.IsSymm) (hB : ∀ x ∈ B, ∀ y ∈ B, yᵀ * O * x - xᵀ * O * y ∈ L) (hIndexJ : ∀ b ∈ B, J * ratCastMatrix2 ℝ b ∈ baseChangeSubmodule ℝ B)
    (hWitness : v ∈ baseChangeSubmodule ℝ B) (hs : s ∈ baseChangeSubmodule ℂ L) : ∃ (b₀ : Matrix ι ρ ℚ) (c₀ : Matrix ρ ρ ℚ) (B' : Submodule ℚ (Matrix ι ρ ℚ))
      (𝒯 : Set (Matrix ι ι ℚ)) (b : ℕ → Matrix ι ρ ℚ) (c : ℕ → Matrix ρ ρ ℚ) (d : ℕ → BlockMatrix ι ρ ℤ), c₀.IsSymm ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ (∀ X ∈ 𝒯, J' * ratCastMatrix2 ℝ X = ratCastMatrix2 ℝ X * J') ∧
      (∀ a, (∀ X ∈ 𝒯, a * X = X * a) → ∀ x ∈ B', a * x ∈ B') ∧ (∀ x ∈ B', ∀ y ∈ B', yᵀ * O * x - xᵀ * O * y ∈ L) ∧
      v' + ratCastMatrix2 ℝ b₀ ∈ baseChangeSubmodule ℝ B' ∧ s' + (ratCastMatrix2 ℂ c₀ + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * hMem8 Ω * ratCastMatrix2 ℂ b₀ -
        (ratCastMatrix2 ℂ b₀)ᵀ * hMem8 Ω * v'.map ofReal)) ∈ baseChangeSubmodule ℂ L ∧ (∀ K, b K ∈ B' ∧ c K ∈ L) ∧ (HasBoundedDenominator4 fun K => ratCastMatrix2 ℂ (b K)) ∧
      (HasBoundedDenominator4 fun K => ratCastMatrix2 ℂ (c K)) ∧
      (IsAsymptoticallyDivisible fun K => ValuationFieldModels Ω 1 (ratCastMatrix2 ℂ b₀) (ratCastMatrix2 ℂ c₀) * hMem8 (U K) - ValuationFieldModels Ω 1 (ratCastMatrix2 ℂ (b K)) (ratCastMatrix2 ℂ (c K)) * hMem8 (d K)) ∧
      ∀ x ∈ B, ∃ (x' : ℕ → Matrix ι ρ ℚ) (k : ℕ → ℤ), (∀ K, x' K ∈ B') ∧ (HasBoundedDenominator4 fun K => ratCastMatrix2 ℂ (x' K)) ∧
        ∀ (t : ℂ) a (a' : ℕ → Matrix ι ι ℂ) S, (IsAsymptoticallyDivisible fun K => hMem8 (U K).toBlocks₁₁ * a - a' K * hMem8 (U K).toBlocks₁₁) →
          IsAsymptoticallyDivisible fun K => hMem8 (d K) * GeometricPointStabilizers Ω t a (ratCastMatrix2 ℂ x) S - GeometricPointStabilizers Ω t (a' K) (ratCastMatrix2 ℂ (x' K)) ((k K : ℂ) • S) * hMem8 (d K) := by
  have hComplexMat : ratCastMatrix2 ℂ O = hMem8 Ω := hO ▸ ratCastMatrix_intCast Ω
  have hRealMat : ratCastMatrix2 ℝ O = realSquareMatrix Ω := by rw [hO]; ext; simp [ratCastMatrix2, intToReal_apply]
  have hSkew : (hMem8 Ω)ᵀ = -hMem8 Ω := by rw [← intToComplex_transpose, D.form.fiberPerm, map_neg]
  have analyticSubalgebra : blockDiag ρ (hMem8 Ω) * blockDiag ρ (hMem8 Ω) = -1 := by rw [blockDiag_mul2, ← map_mul, D.form.sq, map_neg, map_one, blockDiag_neg_one]
  have can : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℂ, blockDiag ρ (hMem8 Ω) * X = blockDiag ρ (hMem8 Ω) * Y → X = Y := fun X Y h => by
    simpa [← mul_assoc, analyticSubalgebra] using congrArg (blockDiag ρ (hMem8 Ω) * ·) h
  have hFixIff : ∀ {π : Matrix (ι × ρ) (ι × ρ) ℚ} {X : Matrix ι ρ ℝ}, ratCastMatrix2 ℝ π * vectorize X = vectorize X ↔
      ratCastMatrix2 ℂ π * vectorize (X.map ofReal) = vectorize (X.map ofReal) := by
    simp [← Matrix.ext_iff, mul_apply, ratCastMatrix2, vectorize, ← ofReal_inj]
  have hMemIff : ∀ {a : Type} [Fintype a] {π : Matrix (a × ρ) (a × ρ) ℚ} {x : Matrix a ρ ℚ}, x ∈ projectionFixedSubmodule π ↔
      ratCastMatrix2 ℂ π * vectorize (ratCastMatrix2 ℂ x) = vectorize (ratCastMatrix2 ℂ x) := fun {_ _ π x} =>
    ⟨fun h => (ratCastMatrix_mul π (vectorize x)).symm.trans (congrArg (ratCastMatrix2 ℂ) h), fun h => ratCast_matrix_injective2 ((ratCastMatrix_mul π (vectorize x)).trans h)⟩
  have hMapComm : ∀ x y : Matrix ι ρ ℚ, ratCastMatrix2 ℂ (yᵀ * O * x - xᵀ * O * y) =
      (ratCastMatrix2 ℂ y)ᵀ * hMem8 Ω * ratCastMatrix2 ℂ x - (ratCastMatrix2 ℂ x)ᵀ * hMem8 Ω * ratCastMatrix2 ℂ y := fun x y => by rw [← hComplexMat]; ext; simp [ratCastMatrix2, mul_apply]
  obtain ⟨π, p1, p2, rfl⟩ := exists_orthogonal_projection2 B (O := O) (ε := -1) (by rw [hO, ← transpose_map, D.form.fiberPerm]; ext; simp)
    fun x hx h => by
      have h1 : ∀ Y ∈ baseChangeSubmodule ℝ B, ((ratCastMatrix2 ℝ x)ᵀ * (realSquareMatrix Ω * Y)).trace = 0 := fun Y hY => by
        induction hY using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨y, hy, rfl⟩ := hy
          simpa [← hRealMat, trace, mul_apply, ratCastMatrix2] using congrArg (Rat.cast : ℚ → ℝ) (h y hy)
        | zero => simp
        | add x y _ _ a b => simp [Matrix.mul_add, a, b]
        | smul c x _ a => simp [a]
      have h2 := (pos.posSemidef.conjTranspose_mul_mul_same (ratCastMatrix2 ℝ x)).trace_eq_zero_iff.1 (by
        simpa [Matrix.mul_assoc] using h1 _ (hIndexJ x hx))
      ext i j
      by_contra h0
      refine (pos.dotProduct_mulVec_pos (x := (ratCastMatrix2 ℝ x).col j) fun e => h0 (by simpa [ratCastMatrix2] using congrFun e i)).ne' ?_
      rw [Matrix.mul_assoc] at h2; exact congrFun (congrFun h2 j) j
  obtain ⟨p, hpProp, -, rfl⟩ := exists_orthogonal_projection2 L (O := 1) (ε := 1) (by simp) fun x hx h =>
    trace_conjTranspose_mul_self_eq_zero_iff.1 (by simpa using h x hx)
  have hOneLinear : ∀ {a : Type} [Fintype a] [DecidableEq a], HasBoundedDenominator4 fun _ : ℕ => (1 : Matrix a a ℂ) := by
    intro a _ _; simpa using boundedDenom_intMatrixCast fun _ => (1 : Matrix a a ℤ)
  obtain ⟨n, hn, hDataZ⟩ := hOneLinear.sub2 (boundedDenom_ratMatrix_const p)
  obtain ⟨Z, hDataZ⟩ := hDataZ 0
  let μ : ρ × ρ → Matrix ρ ρ ℤ := fun q => projectionColumn Zᵀ q + (projectionColumn Zᵀ q)ᵀ
  have μs : ∀ q, (μ q).IsSymm := fun q => isSymm_add_transpose_self _
  have μ1 : ∀ q (X : Matrix ρ ρ ℂ), (X * intToComplex3 (μ q)).trace = n * ((1 - ratCastMatrix2 ℂ p) * vectorize (X + Xᵀ) : Matrix _ Unit ℂ) q () :=
    fun q X => by
      rw [← smul_eq_mul (n : ℂ), ← Matrix.smul_apply, ← Matrix.smul_mul, show (n : ℂ) • (1 - ratCastMatrix2 ℂ p) = intToComplex3 Z from hDataZ]
      simp only [μ, projectionColumn, intToComplex3, vectorize, trace, diag_apply, mul_apply, map_apply, of_apply, Matrix.add_apply, transpose_apply,
        Fintype.sum_prod_type, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib, mul_comm (X _ _)]
      rw [add_comm, Finset.sum_comm (f := fun i j => (Z q (i, j) : ℂ) * X j i)]
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have μ2 : ∀ {X : Matrix ρ ρ ℂ}, X.IsSymm → ((∀ q, (X * intToComplex3 (μ q)).trace = 0) ↔ ratCastMatrix2 ℂ p * vectorize X = vectorize X) := fun {X} h => by
    simp only [μ1, h.eq, mul_eq_zero_iff_left n0, show vectorize (X + X) = vectorize X + vectorize X from rfl, Matrix.mul_add, Matrix.add_apply,
      add_self_eq_zero, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_eq_zero]
    exact ⟨fun h => by ext q k; exact (h q).symm, fun h q => by rw [h]⟩
  have hSymm : ∀ x y : Matrix ι ρ ℂ, (yᵀ * hMem8 Ω * x - xᵀ * hMem8 Ω * y).IsSymm := fun x y => by
    simp [IsSymm, hSkew, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  have hTrace : ∀ (x y : Matrix ι ρ ℂ) (ν : Matrix ρ ρ ℂ), (xᵀ * (hMem8 Ω * (y * ν))).trace =
      ((vectorize x)ᵀ * (blockDiag ρ (hMem8 Ω) * (transposedBlockMatrix ι ν * vectorize y)) : Matrix Unit Unit ℂ) () () := fun x y ν => by
    rw [← flatten_mul_right_eq_kron_mul, blockDiag_mul_vectorize, vectorize_transpose_mul]; rfl
  have hCommute : (ratCastMatrix2 ℂ π)ᵀ * blockDiag ρ (hMem8 Ω) = blockDiag ρ (hMem8 Ω) * ratCastMatrix2 ℂ π := by
    have := congrArg (ratCastMatrix2 ℂ) p2
    rwa [ratCastMatrix_mul, ratCastMatrix_mul, show ratCastMatrix2 ℂ (blockDiag ρ O) = blockDiag ρ (ratCastMatrix2 ℂ O) from blockDiag_map2 (Rat.castHom ℂ) O, hComplexMat] at this
  obtain ⟨κ, V⟩ := M.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M.integralMatrixAction D' V
  obtain ⟨π', b₀, hDvdPr, hDegBound, r1, r2, hImageEq, e, evalFour, hb, ε, H⟩ := exists_transported_flat_projector D D' ⟨⟨_, _, D⟩, ⟨_, _, D'⟩, h₁, v₁, F, F'⟩ l₁
    (fun _ _ => ofReal_im _) (fun _ _ => ofReal_im _) (boundedDenom_ratMatrix_const π) (by rw [← ratCastMatrix_mul, p1]) hCommute (by
      have a : ratCastMatrix2 ℂ π * (blockDiag ρ (local_rules J) * ratCastMatrix2 ℂ π) = blockDiag ρ (local_rules J) * ratCastMatrix2 ℂ π := by
        ext x y
        have := hFixIff.1 ((mem_baseChange_iff p1).1 (hIndexJ _ (projColumn_mem_fixedSubspace p1 y)))
        rw [show (J * ratCastMatrix2 ℝ (projectionColumn π y)).map ofReal = local_rules J * projectionColumn (ratCastMatrix2 ℂ π) y by ext; simp [mul_apply, ratCastMatrix2, projectionColumn, realToComplex_apply],
          ← blockDiag_mul_vectorize] at this
        exact congrFun (congrFun this x) ()
      have b : (blockDiag ρ (local_rules J))ᵀ * blockDiag ρ (hMem8 Ω) = -(blockDiag ρ (hMem8 Ω) * blockDiag ρ (local_rules J)) := by
        simpa only [map_add, map_mul, realToComplex_transpose, ofReal_realMatrix, realToComplex_blockDiag, intToComplex_blockDiag, map_zero, add_eq_zero_iff_eq_neg] using
          congrArg local_rules (D.pow (ρ := ρ)).sp
      have c := congrArg (fun X => Xᵀ * blockDiag ρ (hMem8 Ω)) a
      simp only [transpose_mul, mul_assoc, hCommute, b] at c
      rw [← mul_assoc _ (blockDiag ρ (hMem8 Ω)), b, neg_mul, mul_neg, mul_neg, neg_inj, mul_assoc, ← mul_assoc, ← mul_assoc _ (blockDiag _ _),
        hCommute, mul_assoc, mul_assoc, a, ← mul_assoc (ratCastMatrix2 ℂ π)ᵀ, hCommute, mul_assoc _ (ratCastMatrix2 ℂ π)] at c
      exact (can _ _ c).symm) (hFixIff.1 ((mem_baseChange_iff p1).1 hWitness))
  replace H := fun q => H (μ q) (μs q) (can _ _ (by
      rw [← mul_assoc, ← mul_assoc, ← hCommute, mul_assoc, mul_assoc, mul_zero]
      ext x y
      have := (μ2 (hSymm _ _)).2 (hMapComm _ _ ▸ hMemIff.1 (hB _ (projColumn_mem_fixedSubspace p1 x) _ (projColumn_mem_fixedSubspace p1 y))) q
      rw [trace_skew_form hSkew (μ := intToComplex3 (μ q)) ((μs q).map _), mul_eq_zero_iff_left (by norm_num), hTrace] at this
      exact this)) ((μ2 hSignSq).2 ((mem_baseChange_iff hpProp).1 hs) q)
  obtain ⟨π', rfl⟩ := hDvdPr.embed2 0
  obtain ⟨b₀, hb₀⟩ := hDegBound.neg2.embed2 0
  obtain rfl := neg_eq_iff_eq_neg.1 hb₀
  have hIdem : π' * π' = π' := ratCast_matrix_injective2 ((ratCastMatrix_mul _ _).trans r1)
  have hMatIdem : ratCastMatrix2 ℂ p * ratCastMatrix2 ℂ p = ratCastMatrix2 ℂ p := by rw [← ratCastMatrix_mul, hpProp]
  choose! k hk using fun K (hK : 0 < K) => exists_galois_root_power σ hK
  obtain ⟨n₁, e₄, f₁⟩ := M.scaleChain D.form hk
  have hOmegaLin := boundedDenom_intMatrixCast fun _ => Ω
  have bu := boundedDenom_intMatrixCast fun K => (U K).toBlocks₁₁
  have hFirstBlock := boundedDenom_of_intMatrix fun K => topRightBlock (U K)
  have hSecondBlock := boundedDenom_of_intMatrix fun K => bottomRightBlock (U K)
  have hBaseLinear := boundedDenom_ratMatrix_const b₀
  have hFlattenApproach : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, HasBoundedDenominator4 X → HasBoundedDenominator4 fun K => vectorize (X K) := fun h =>
    h.scaleChain (fun (p : _ × ρ) (_ : Unit) => p.1) fun p _ => p.2
  have hUnflattenApproach : ∀ {a : Type} {X : ℕ → Matrix (a × ρ) Unit ℂ}, HasBoundedDenominator4 X → HasBoundedDenominator4 fun K => unflatten2 (X K) := fun h =>
    h.scaleChain (fun i j => (i, j)) fun _ _ => ()
  have hBlockOfFlatten : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, (IsAsymptoticallyDivisible fun K => vectorize (X K)) → IsAsymptoticallyDivisible X := fun h =>
    h.scaleChain (fun i j => (i, j)) fun _ _ => ()
  have hSymmetrized := ((hSecondBlock.add hSecondBlock.T).add (((hFirstBlock.T.mul hOmegaLin).mul hBaseLinear).sub2 ((hBaseLinear.T.mul hOmegaLin).mul hFirstBlock))).isBetweenAt_of_affine two_pos
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = s' + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * hMem8 Ω * ratCastMatrix2 ℂ b₀ - (ratCastMatrix2 ℂ b₀)ᵀ * hMem8 Ω * v'.map ofReal) :=
    ⟨_, rfl⟩
  have hApproach : IsAsymptoticallyDivisible fun K => (1 - ratCastMatrix2 ℂ p) * vectorize s₁ - (1 - ratCastMatrix2 ℂ p) * vectorize (((2 : ℕ) : ℂ)⁻¹ • (intToComplex3 (bottomRightBlock (U K)) + (intToComplex3 (bottomRightBlock (U K)))ᵀ +
      ((intToComplex3 (topRightBlock (U K)))ᵀ * hMem8 Ω * ratCastMatrix2 ℂ b₀ - (ratCastMatrix2 ℂ b₀)ᵀ * hMem8 Ω * intToComplex3 (topRightBlock (U K))))) :=
    divisible_of_entrywise_divisible fun q => (((H q).2.isBetweenAt_of_affine hn).isBetweenAt_of_affine two_pos).congr fun K _ => by
      ext
      simp only [traceScalar, of_apply, Matrix.smul_apply, μ1, smul_eq_mul, inv_mul_cancel_left₀ n0]
      rw [← smul_eq_mul, ← Matrix.smul_apply, ← Matrix.mul_smul, ← Matrix.mul_sub, ← flatten_sub, ← flatten_smul2]
      refine congrArg (fun X => ((1 - ratCastMatrix2 ℂ p) * vectorize X : Matrix _ Unit ℂ) q ()) ?_
      simp only [hs₁, transpose_add, transpose_sub, transpose_mul, transpose_neg, transpose_transpose, hSkew, hSymmPrime.eq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Nat.cast_ofNat]
      module
  obtain ⟨c₀, hc₀⟩ := (hUnflattenApproach (boundedDenom_const_of_divisible_sub hApproach ((hOneLinear.sub2 (boundedDenom_ratMatrix_const p)).mul (hFlattenApproach hSymmetrized))).neg2).embed2 0
  replace hc₀ : vectorize (ratCastMatrix2 ℂ c₀) = -((1 - ratCastMatrix2 ℂ p) * vectorize s₁) := (congrArg vectorize hc₀).symm
  have m1 : s₁ + ratCastMatrix2 ℂ c₀ ∈ baseChangeSubmodule ℂ (projectionFixedSubmodule p) := (mem_baseChange_iff hpProp).2 (by
    rw [show vectorize (s₁ + ratCastMatrix2 ℂ c₀) = vectorize s₁ + vectorize (ratCastMatrix2 ℂ c₀) from rfl, hc₀]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, hMatIdem])
  have hFirstUnflat := hUnflattenApproach (hDvdPr.mul (hFlattenApproach hFirstBlock))
  have hSecondUnflat := hUnflattenApproach ((boundedDenom_ratMatrix_const p).mul (hFlattenApproach hSymmetrized))
  choose b hb' using hFirstUnflat.embed2
  choose c hc' using hSecondUnflat.embed2
  have ε' : IsAsymptoticallyDivisible fun K => intToComplex3 (topRightBlock (U K)) + ratCastMatrix2 ℂ b₀ - ratCastMatrix2 ℂ (b K) := hBlockOfFlatten (ε.neg2.congr fun K _ => by
    rw [← hb']; ext; simp [vectorize, unflatten2, Matrix.sub_mul]; ring)
  have hMatrixBlock := hBlockOfFlatten (X := fun K => ((2 : ℕ) : ℂ)⁻¹ • (intToComplex3 (bottomRightBlock (U K)) + (intToComplex3 (bottomRightBlock (U K)))ᵀ +
      ((intToComplex3 (topRightBlock (U K)))ᵀ * hMem8 Ω * ratCastMatrix2 ℂ b₀ - (ratCastMatrix2 ℂ b₀)ᵀ * hMem8 Ω * intToComplex3 (topRightBlock (U K)))) + ratCastMatrix2 ℂ c₀ - ratCastMatrix2 ℂ (c K)) (hApproach.neg2.congr fun K _ => by
    rw [← hc', neg_sub, sub_eq_add_neg _ (_ * vectorize s₁), ← hc₀, Matrix.sub_mul, Matrix.one_mul, sub_add_eq_add_sub]; rfl)
  have hMapBlock : ∀ K, hMem8 (hInitialBound3 (U K).toBlocks₁₁ (0 : Matrix ι ρ ℤ) 0 (k K) 0) = hInitialBound3 (hMem8 (U K).toBlocks₁₁) 0 0 (k K : ℂ) 0 :=
    fun K => by ext (i | i | i) (j | j | j) <;> simp [hInitialBound3, intToComplex_apply, one_apply, -zsmul_eq_mul, smul_one_eq_diagonal, diagonal_apply]
  have s0 : ∀ {a : Type} (X : ℕ → Matrix a a ℂ), IsAsymptoticallyDivisible fun K => X K - X K := fun X N _ =>
    ⟨1, one_pos, fun K _ _ => ⟨0, by ext; simp [intToComplex3]⟩⟩
  simp only [hb', hc'] at hFirstUnflat hSecondUnflat
  refine ⟨b₀, c₀, projectionFixedSubmodule π', Set.range fun j : ρ × ρ => Matrix.of fun i i' => π' (i, j.1) (i', j.2), b, c,
    fun K => hInitialBound3 (U K).toBlocks₁₁ 0 0 (k K) 0, ratCast_matrix_injective2 (K := ℂ) ?_, ?_, ?_, fun a h x hx => ?_, fun x hx y hy => ?_,
    (mem_baseChange_iff hIdem).2 (hFixIff.2 ?_), by rwa [hs₁, add_assoc, add_comm (_ • _)] at m1,
    fun K => ⟨hMemIff.2 (by rw [← hb', flatten_unflatten2, ← Matrix.mul_assoc, r1]), hMemIff.2 (by rw [← hc', flatten_unflatten2, ← Matrix.mul_assoc, hMatIdem])⟩,
    hFirstUnflat, hSecondUnflat, (((affineBlock_boundedDenom hOneLinear hBaseLinear (boundedDenom_ratMatrix_const c₀)).mul_of_divisible n₁).add (blockMatrix_sub_divisible (k := fun K => k K) (s0 _) (ε'.congr fun K _ => ?_)
      (((ε'.T.mul hOmegaLin).mul bu).neg2.congr fun K _ => ?_) ((hMatrixBlock.add (((f₁.sub2 ((ε'.T.mul hOmegaLin).mul (hFirstBlock.add hBaseLinear))).sub2
        ((hFirstUnflat.T.mul hOmegaLin).mul_of_divisible ε')).isBetweenAt_of_affine two_pos)).congr fun K _ => ?_))).congr fun K _ => by
      rw [mul_sub, hMapBlock, ValuationFieldModels, ValuationFieldModels, blockMatrix_mul, blockMatrix_mul, one_mul (k K : ℂ), sub_add_sub_cancel], fun x hx => ?_⟩
  · have : ∀ X ∈ baseChangeSubmodule ℂ (projectionFixedSubmodule p), X.IsSymm := fun X hX => by
      induction hX using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact (hL y hy).map _
      | zero => exact isSymm_zero
      | add x y _ _ a b => exact a.add b
      | smul c x _ a => exact a.smul c
    have := (this _ m1).sub (hs₁ ▸ hSymmPrime.add ((hSymm _ _).smul _) : s₁.IsSymm)
    rwa [add_sub_cancel_left] at this
  · refine Nat.cast_injective (R := ℚ) ?_
    rw [finrank_fixedSubspace_eq_trace hIdem, finrank_fixedSubspace_eq_trace p1]
    exact Rat.cast_injective (α := ℂ) (by simpa [trace, ratCastMatrix2] using evalFour)
  · rintro _ ⟨j, rfl⟩
    ext i i'
    simpa [mul_apply, blockDiag, blockDiagonal_apply, Fintype.sum_prod_type, ratCastMatrix2, realToComplex_apply, ← ofReal_inj] using
      (congrFun (congrFun hImageEq (i, j.1)) (i', j.2)).symm
  · have : π' * blockDiag ρ a = blockDiag ρ a * π' := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simpa [mul_apply, blockDiag, blockDiagonal_apply, Fintype.sum_prod_type] using
        (congrFun (congrFun (h _ ⟨(j, j'), rfl⟩) i) i').symm
    change π' * vectorize _ = vectorize _
    rw [← blockDiag_mul_vectorize, ← Matrix.mul_assoc, this, Matrix.mul_assoc, show π' * vectorize x = vectorize x from hx]
  · rw [hMemIff, hMapComm, ← μ2 (hSymm _ _)]
    intro q
    rw [trace_skew_form hSkew (μ := intToComplex3 (μ q)) ((μs q).map _), hTrace, ← hMemIff.1 hx, ← hMemIff.1 hy, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ratCastMatrix2 ℂ π')ᵀ, r2,
      Matrix.mul_assoc, ← Matrix.mul_assoc (ratCastMatrix2 ℂ π'), ← Matrix.mul_assoc (_ * _) (ratCastMatrix2 ℂ π'), (H q).1]
    simp
  · rw [show vectorize ((v' + ratCastMatrix2 ℝ b₀).map ofReal) = vectorize (v'.map ofReal) - vectorize (-ratCastMatrix2 ℂ b₀) by ext; simp [vectorize, ratCastMatrix2], hb]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, r1]
  · simp
  · simp only [transpose_add, transpose_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_one]
    module
  · simp only [transpose_add, transpose_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_one, Matrix.mul_zero, Nat.cast_ofNat]
    module
  · have hUnflat := hUnflattenApproach (hDvdPr.mul (hFlattenApproach (bu.mul (boundedDenom_ratMatrix_const x))))
    choose x' hx' using hUnflat.embed2
    have ex : IsAsymptoticallyDivisible fun K => hMem8 (U K).toBlocks₁₁ * ratCastMatrix2 ℂ x - ratCastMatrix2 ℂ (x' K) := hBlockOfFlatten ((e.mul (hFlattenApproach (boundedDenom_ratMatrix_const x))).congr fun K _ => by
      rw [← hx', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hMemIff.1 hx, blockDiag_mul_vectorize]; rfl)
    refine ⟨x', k, fun K => hMemIff.2 (by rw [← hx', flatten_unflatten2, ← Matrix.mul_assoc, r1]), by simpa only [hx'] using hUnflat,
      fun t a a' S h => (blockMatrix_sub_divisible (k := fun _ => 0) (q := fun K => (k K : ℂ) • -((ratCastMatrix2 ℂ x)ᵀ * hMem8 Ω))
        (q' := fun K => -((ratCastMatrix2 ℂ (x' K))ᵀ * hMem8 Ω) * hMem8 (U K).toBlocks₁₁) h ex ((((boundedDenom_ratMatrix_const x).T.mul_of_divisible e₄).sub2
          ((ex.T.mul hOmegaLin).mul bu)).congr fun K _ => ?_) (s0 fun _ => 0)).congr fun K _ => ?_⟩
    · simp only [transpose_sub, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      module
    · rw [hMapBlock, GeometricPointStabilizers, GeometricPointStabilizers]
      generalize -((ratCastMatrix2 ℂ x)ᵀ * hMem8 Ω) = q
      generalize -((ratCastMatrix2 ℂ (x' K))ᵀ * hMem8 Ω) = q'
      ext (i | i | i) (j | j | j) <;> simp [hInitialBound3, mul_apply, one_apply, mul_comm]

end Siegel2.GaloisActionOnDomainPoints
