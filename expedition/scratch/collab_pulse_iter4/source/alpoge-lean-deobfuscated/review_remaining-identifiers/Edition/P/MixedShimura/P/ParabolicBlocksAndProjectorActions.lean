/- Reading edition
Defines parabolic block matrices, an alternating pairing and the linear action of a
projector on column blocks, proving functoriality, similitude scaling, fixed-vector
characterizations and a divisibility criterion forcing a rational to vanish.
-/

import P.MixedShimura.S.SymplecticRestrictionAndBlockSubalgebras
import P.Siegel.M.MatrixCongruenceAndThetaOrbitLemmas
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_base_change_iff_forall_linear_map mem_of_cast_mem_span commutator_mem_span lieOfPredicate commutator_mem mem_normalizer_iff3 tailIndicator lowProjection pp IsSymplecticLieWithLowScalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R]
def parabolicElement (c : R) (v : MixedShimura2.IsPowerProductForm g r R) (S : ReducedFourVertexData r R) : MatrixFamily (g + r) R := reindex (e3 g r) (e3 g r)
  (fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)))
def altForm (p q : MixedShimura2.IsPowerProductForm g r R) : ReducedFourVertexData r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def vectorBlock (A : MatrixFamily (g + r) R) : MixedShimura2.IsPowerProductForm g r R := A.submatrix (e3 g r ∘ .inl) (e3 g r ∘ .inr ∘ .inr)
def centralBlock3 (A : MatrixFamily (g + r) R) : ReducedFourVertexData r R := A.submatrix (e3 g r ∘ .inr ∘ .inl) (e3 g r ∘ .inr ∘ .inr)
def blockMatrixAction (P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) R) : MixedShimura2.IsPowerProductForm g r R →ₗ[R] MixedShimura2.IsPowerProductForm g r R where
  toFun w := of fun i j => (P *ᵥ flattenMatrix w) (i, j)
  map_add' a b := Matrix.ext fun i j => congrFun (mulVec_add P (flattenMatrix a) (flattenMatrix b)) (i, j)
  map_smul' c a := Matrix.ext fun i j => congrFun (mulVec_smul P c (flattenMatrix a)) (i, j)
theorem smul_coords (P Q : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) R) (w : MixedShimura2.IsPowerProductForm g r R) : blockMatrixAction (P * Q) w = blockMatrixAction P (blockMatrixAction Q w) :=
  Matrix.ext fun i j => congrFun (mulVec_mulVec (flattenMatrix w) P Q).symm (i, j)
theorem weighted_copies_smul_left (c : R) (P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) R) (w : MixedShimura2.IsPowerProductForm g r R) : blockMatrixAction (c • P) w = c • blockMatrixAction P w :=
  Matrix.ext fun i j => congrFun (smul_mulVec c P (flattenMatrix w)) (i, j)
theorem weighted_copies_block_diagonal (u : MatrixFamily g R) (w : MixedShimura2.IsPowerProductForm g r R) : blockMatrixAction (rowSchedule (Fin r) u) w = u * w := by
  ext i j
  simp [-Fintype.sum_sum_type, blockMatrixAction, rowSchedule, mulVec, dotProduct, flattenMatrix, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
variable {S : Type} [CommRing S] (f : R →+* S)
theorem projectorAction_map (P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) R) (w : MixedShimura2.IsPowerProductForm g r R) : (blockMatrixAction P w).map f = blockMatrixAction (P.map f) (w.map f) :=
  Matrix.ext fun i j => RingHom.map_mulVec f P (flattenMatrix w) (i, j)
theorem altForm_map (p q : MixedShimura2.IsPowerProductForm g r R) : (altForm p q).map f = altForm (p.map f) (q.map f) := by
  rw [altForm, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J]; rfl
theorem map_trace_mul (χ X : ReducedFourVertexData r R) : f (χ * X).trace = (χ.map f * X.map f).trace := by
  simp [trace, mul_apply]
theorem map_matrix_smul {m n : Type} (c : R) (X : Matrix m n R) : (c • X).map f = f c • X.map f := by ext; simp
theorem parabolicElement_map (c : R) (v : MixedShimura2.IsPowerProductForm g r R) (X : ReducedFourVertexData r R) : (parabolicElement c v X).map f = parabolicElement (f c) (v.map f) (X.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e3 g r).surjective x
  obtain ⟨y, rfl⟩ := (e3 g r).surjective y
  simp only [parabolicElement, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite f, J, mul_apply]
theorem altForm_similitude {u : MatrixFamily g R} {k : R} (h : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (p q : MixedShimura2.IsPowerProductForm g r R) :
    altForm (u * p) (u * q) = k • altForm p q := by
  have : ∀ p q : MixedShimura2.IsPowerProductForm g r R, (u * q)ᵀ * J (Fin g) R * (u * p) = k • (qᵀ * J (Fin g) R * p) := fun p q => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h]; simp only [transpose_mul, Matrix.mul_assoc]
  rw [altForm, this, this, altForm, smul_sub]

theorem similitude_block_identities_of_fixed_rows {u u' : MatrixFamily (g + r) R} {k : R} (i : u' * u = 1)
    (row : ∀ j, u (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (m : uᵀ * J (Fin (g + r)) R * u = k • J (Fin (g + r)) R) : (castBlock u)ᵀ * J (Fin g) R * castBlock u = k • J (Fin g) R ∧
      (∃ u₁, castBlock u * u₁ = 1) ∧ ∀ A c v X, u' * parabolicElement c v X = A * u' →
        v - c • vectorBlock u = castBlock u * vectorBlock A ∧ X + altForm v (vectorBlock u) - c • (centralBlock3 u + (centralBlock3 u)ᵀ) = k • centralBlock3 A := by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨n, hSubmatrixEq⟩ : ∃ n, u.submatrix (e3 g r) (e3 g r ∘ .inl) = fromRows (castBlock u) (fromRows n 0) :=
    ⟨u.submatrix (e3 g r ∘ .inr ∘ .inl) (e3 g r ∘ .inl), by
      ext ((x | x) | x | x) (y | y) <;> try rfl
      all_goals exact (congrFun (row x) _).trans (Pi.single_eq_of_ne (by simp [e3, cast_add_ne_nat_add]) _)⟩
  have u0 : u.submatrix (e3 g r) (e3 g r ∘ .inr ∘ .inr) = fromRows (vectorBlock u) (fromRows (centralBlock3 u) 1) := by
    ext (x | x | x) y <;> try rfl
    exact (congrFun (row x) _).trans (by simp [e3, Pi.single_apply, one_apply, eq_comm])
  have j : (J (Fin (g + r)) R).submatrix (e3 g r) (e3 g r) = fromBlocks (J (Fin g) R) 0 0 (fromBlocks 0 (-1) 1 0) := by
    ext ((x | x) | x | x) ((y | y) | y | y) <;> simp [e3, J, one_apply, cast_add_ne_nat_add, fun a b => (cast_add_ne_nat_add (g₀ := g) (g₁ := r) a b).symm]
  have hSubmatrixComm : ∀ {p q : Type} (a : p → SymplecticIndex g ⊕ Fin r ⊕ Fin r) (b : q → SymplecticIndex g ⊕ Fin r ⊕ Fin r) (A' A : MatrixFamily (g + r) R),
      A' * u = u * A → (u.submatrix (e3 g r) (e3 g r ∘ a))ᵀ * ((J (Fin (g + r)) R).submatrix (e3 g r) (e3 g r) *
        (A'.submatrix (e3 g r) (e3 g r) * u.submatrix (e3 g r) (e3 g r ∘ b))) =
      k • ((J (Fin (g + r)) R).submatrix (e3 g r) (e3 g r) * A.submatrix (e3 g r) (e3 g r ∘ b)).submatrix a id :=
    fun a b A' A e => by
      rw [submatrix_mul_equiv A' u _ (e3 g r), submatrix_mul_equiv (J _ R) _ _ (e3 g r),
        submatrix_mul_equiv (J _ R) A _ (e3 g r), transpose_submatrix, submatrix_mul_equiv uᵀ _ _ (e3 g r), e,
        ← mul_assoc, ← mul_assoc, m, smul_mul_assoc]
      rfl
  rw [j] at hSubmatrixComm
  have c0 : ∀ A : MatrixFamily (g + r) R, ∃ x, A.submatrix (e3 g r) (e3 g r ∘ .inr ∘ .inr) = fromRows (vectorBlock A) (fromRows (centralBlock3 A) x) :=
    fun A => ⟨A.submatrix (e3 g r ∘ .inr ∘ .inr) (e3 g r ∘ .inr ∘ .inr), by ext (x | x | x) y <;> rfl⟩
  have s1 : ∀ {q : Type} (a : Matrix (SymplecticIndex g) q R) (b : Matrix (Fin r ⊕ Fin r) q R), (fromRows a b).submatrix .inl id = a :=
    fun _ _ => rfl
  have s2 : ∀ {q : Type} (a : Matrix (SymplecticIndex g) q R) (b c : Matrix (Fin r) q R),
    (fromRows a (fromRows b c)).submatrix (.inr ∘ .inr) id = c := fun _ _ _ => rfl
  have h1 := hSubmatrixComm .inl .inl 1 1 (by simp)
  have h2 := hSubmatrixComm .inl (.inr ∘ .inr) 1 1 (by simp)
  rw [hSubmatrixEq, submatrix_one_equiv, show (1 : MatrixFamily (g + r) R).submatrix (e3 g r) (e3 g r ∘ .inl) = fromRows 1 0 by
    ext (x | x) y <;> simp [one_apply]] at h1
  rw [hSubmatrixEq, u0, submatrix_one_equiv, show (1 : MatrixFamily (g + r) R).submatrix (e3 g r) (e3 g r ∘ .inr ∘ .inr) =
    fromRows 0 (fromRows 0 1) by ext (x | x | x) y <;> simp [one_apply]] at h2
  simp only [fromBlocks_mul_fromRows, s1, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, smul_zero, Matrix.mul_neg,
    ← Matrix.mul_assoc] at h1 h2
  obtain ⟨k', hk⟩ : ∃ k' : R, castBlock u * (k' • (-J (Fin g) R * ((castBlock u)ᵀ * J (Fin g) R))) = 1 := by
    rcases isEmpty_or_nonempty (SymplecticIndex g) with _ | ⟨⟨x⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    have a : k • (J (Fin (g + r)) R * (u' * (-J (Fin (g + r)) R * u'ᵀ))) = 1 := by
      rw [← smul_mul_assoc, ← m, mul_assoc, ← mul_assoc u, i', one_mul, mul_assoc, ← mul_assoc (J _ R), mul_neg, J_squared,
        neg_neg, one_mul, ← transpose_mul, i, transpose_one]
    have b := congrFun (congrFun a (e3 g r (.inl x))) (e3 g r (.inl x))
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_comm] at b
    exact ⟨_, mul_eq_one_comm.1 (by
      rw [smul_mul_assoc, mul_assoc, h1, mul_smul_comm, smul_smul, b, one_smul, neg_mul, J_squared, neg_neg])⟩
  refine ⟨h1, ⟨_, hk⟩, fun A c v X e => ?_⟩
  have e' : parabolicElement c v X * u = u * A := by
    rw [← one_mul (parabolicElement c v X), ← i', mul_assoc u, e, mul_assoc, mul_assoc, i, mul_one]
  have h3 := hSubmatrixComm .inl (.inr ∘ .inr) _ _ e'
  have h4 := hSubmatrixComm (.inr ∘ .inr) (.inr ∘ .inr) _ _ e'
  obtain ⟨x, hx⟩ := c0 A
  rw [u0, hx, parabolicElement, reindex_apply, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h3 h4
  rw [hSubmatrixEq] at h3
  have fa : ∀ a b c d : ReducedFourVertexData r R, fromRows a b + fromRows c d = fromRows (a + c) (b + d) := fun _ _ _ _ => by
    ext (x | x) y <;> rfl
  simp only [fromBlocks_mul_fromRows, s1, s2, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, Matrix.mul_neg, Matrix.neg_mul, fromRows_mul, fa,
    transpose_one, Matrix.mul_smul, Matrix.smul_mul, neg_smul, ← Matrix.mul_assoc] at h3 h4
  refine ⟨sub_eq_zero.1 ?_, by clear * - h4; rw [← h4, altForm, smul_add]; module⟩
  clear * - h1 h2 h3 hk
  have z : (castBlock u)ᵀ * J (Fin g) R * (v - c • vectorBlock u - castBlock u * vectorBlock A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.smul_mul, ← h3,
      eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h2)]
    module
  rw [← Matrix.one_mul (_ - _), ← hk, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc, z]
  simp
end

theorem eq_zero_of_forall_dvd3 {x : ℚ} (h : ∀ N : ℕ, 0 < N → ∃ z : ℤ, x = N * z) : x = 0 := by
  obtain ⟨a, rfl⟩ := h 1 one_pos
  obtain ⟨z, e⟩ := h (a.natAbs + 1) (Nat.succ_pos _)
  have : a = ((a.natAbs + 1 : ℕ) : ℤ) * z := by
    rw [Nat.cast_one, one_mul] at e
    exact Int.cast_injective (α := ℚ) (by rw [Int.cast_mul, Int.cast_natCast, ← e])
  simp [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨z, this⟩ (by omega)]
theorem fixed_iff_projectorAction_eq_smul {D : ℕ} {P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ} {w : MixedShimura2.IsPowerProductForm g r ℚ} :
    IsTrivialOn D P w ↔ blockMatrixAction (P.map (Int.castRingHom ℚ)) w = (D : ℚ) • w :=
  ⟨fun h => Matrix.ext fun i j => congrFun h (i, j), fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩
theorem fixed_projectorAction_of_idempotent {D : ℕ} {P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ} (h : P * P = (D : ℤ) • P) (w : MixedShimura2.IsPowerProductForm g r ℚ) :
    IsTrivialOn D P (blockMatrixAction (P.map (Int.castRingHom ℚ)) w) := fixed_iff_projectorAction_eq_smul.2 (by
  rw [← smul_coords, ← Matrix.map_mul, h, map_matrix_smul, weighted_copies_smul_left, map_natCast])
theorem lift {m n : Type} (N : ℕ) (x : Matrix m n (ZMod N)) : ∃ y : Matrix m n ℤ, y.map (Int.castRingHom (ZMod N)) = x := by
  choose y h using fun i j => ZMod.intCast_surjective (x i j)
  exact ⟨of y, Matrix.ext h⟩
theorem bottom_extension_le_partner (E : Ext) (T : CoordinateFamily (g + r)) : specialHull ⊥ T ≤ MixedShimura2.partner T := sup_le le_rfl fun A h => by
  obtain ⟨S, y, rfl⟩ := (mem_central_lie_iff E).1 h
  rw [(Submodule.mem_bot ℚ).1 y, lie_block_zero4 E.zero_add_shift_eq_mixed_add_zero.1]
  exact zero_mem _

theorem exists_projector_and_trace_congruences (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : CoordinateFamily (g + r)} {u} (mm : GaloisThetaTransport2 σ T T' u) {𝔨 B L} (t : IsSplitGadget 𝔨 B L)
    (ad : MixedShimura2.IsAdmissibleExtension (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ IsTrivialOn D P w) (hP : ∀ N : ℕ, 0 < N → uniformHeightOrSubspace.placeDividesInt N (rowSchedule (Fin r) (castBlock (u N)) * P - P' * rowSchedule (Fin r) (castBlock (u N))))
    (N : ℕ) (hPos13 : 0 < N) : (∀ χ : ReducedFourVertexData r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y,
      (N : ℤ) ∣ (χ * altForm (blockMatrixAction P' x) (blockMatrixAction P' y)).trace) ∧ ∃ b n, ∀ c v X, intToRat (parabolicElement c v X) ∈ specialHull ⊥ T' →
      uniformHeightOrSubspace.placeDividesInt N ((D : ℤ) • (v - c • b) - blockMatrixAction P' (v - c • b)) ∧ ∀ χ : ReducedFourVertexData r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → (N : ℤ) ∣ (χ * (X + altForm v b - c • n)).trace := by
  obtain ⟨u', matrixMul, huPrimeEq⟩ := ((E.is_galois_of_algebraic_alg_closed.2.1 g r).1 σ T T' u mm).1
  obtain ⟨k, -, hk⟩ := mm.mul N hPos13
  let φ := Int.castRingHom (ZMod N)
  have hDvdIff : ∀ z : ℤ, (N : ℤ) ∣ z ↔ φ z = 0 := fun z => (ZMod.intCast_zmod_eq_zero_iff_dvd z N).symm
  obtain ⟨h1, ⟨u₁, h2⟩, h3⟩ := similitude_block_identities_of_fixed_rows (u := (u N).map φ) (u' := (u' N).map φ) (k := φ k)
    (by
      have : (_ : MatrixFamily _ ℤ).map φ = (_ : MatrixFamily _ ℤ).map φ := CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.1 (huPrimeEq N hPos13)
      rwa [Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)] at this)
    (fun j => funext fun x => by simp [mm.row, Pi.single_apply]) (by
      have : (_ : MatrixFamily _ ℤ).map φ = (_ : MatrixFamily _ ℤ).map φ := CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.1 hk
      rwa [Matrix.map_mul, Matrix.map_mul, map_matrix_smul, map_J] at this)
  have cm : ∀ w, blockMatrixAction (P'.map φ) (castBlock ((u N).map φ) * w) = castBlock ((u N).map φ) * blockMatrixAction (P.map φ) w := fun w => by
    have : (rowSchedule (Fin r) (castBlock (u N)) * P).map φ = (P' * rowSchedule (Fin r) (castBlock (u N))).map φ := Matrix.ext fun i j =>
      sub_eq_zero.1 ((map_sub φ _ _).symm.trans ((hDvdIff _).1 (hP N hPos13 i j)))
    rw [Matrix.map_mul, Matrix.map_mul, rowSchedule, blockDiagonal_map _ _ (map_zero φ)] at this
    rw [← weighted_copies_block_diagonal, ← weighted_copies_block_diagonal, ← smul_coords, ← smul_coords]
    exact congrArg (blockMatrixAction · w) this.symm
  have hTraceOrth : ∀ χ X : ReducedFourVertexData r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → X.map (Int.castRingHom ℚ) ∈ L →
      (χ.map φ * (φ k • X.map φ)).trace = 0 := fun χ X h x => by
    rw [Matrix.mul_smul, trace_smul, ← map_trace_mul, show (χ * X).trace = 0 from
      (Int.cast_eq_zero (α := ℚ) (n := (χ * X).trace)).1 ((map_trace_mul (Int.castRingHom ℚ) χ X).trans (h _ x)),
      map_zero, smul_zero]
  refine ⟨fun χ h x y => (hDvdIff _).2 ?_, vectorBlock (u N), centralBlock3 (u N) + (centralBlock3 (u N))ᵀ, fun c v X h => ?_⟩
  · obtain ⟨x', ex⟩ := lift N (u₁ * x.map φ)
    obtain ⟨y', hLift⟩ := lift N (u₁ * y.map φ)
    rw [map_trace_mul, altForm_map, projectorAction_map, projectorAction_map, ← Matrix.one_mul (x.map φ), ← Matrix.one_mul (y.map φ), ← h2, Matrix.mul_assoc,
      Matrix.mul_assoc, ← ex, ← hLift, cm, cm, altForm_similitude h1, ← projectorAction_map, ← projectorAction_map, ← altForm_map]
    refine hTraceOrth χ _ h ?_
    rw [altForm_map, projectorAction_map, projectorAction_map]
    exact t.2.2.2 _ ((hB _).2 (fixed_projectorAction_of_idempotent pp _)) _ ((hB _).2 (fixed_projectorAction_of_idempotent pp _))
  obtain ⟨A, ⟨hA, -⟩, e⟩ := (E.is_galois_of_algebraic_alg_closed.2.2 g r _ _ _ _ ⊥ matrixMul fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).2 N hPos13
    (parabolicElement c v X) ⟨h, by
      rw [show intToRat (parabolicElement c v X) = toSubmodule2 _ 0 _ _ from parabolicElement_map (Int.castRingHom ℚ) c v X,
        ((E.zero_add_shift_eq_mixed_add_zero.1 g r).1 ℚ _ 0 0 0 0 _ 0 _ 0).2.2.1]
      exact zero_mem _⟩
  obtain ⟨c', -, a, -, w, hw, S, hS, eA⟩ := (mk_iff E t).1
    (((E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.1 g r).2.2 T mm.src).2.1 _ ad.2.2 (bottom_extension_le_partner E T hA))
  have e1 : (vectorBlock A).map (Int.castRingHom ℚ) = w := (congrArg vectorBlock eA).trans (Matrix.ext fun _ _ => blocks_reindex_apply ..)
  have e2 : (centralBlock3 A).map (Int.castRingHom ℚ) = S := (congrArg centralBlock3 eA).trans (Matrix.ext fun _ _ => blocks_reindex_apply ..)
  have e3 : blockMatrixAction P (vectorBlock A) = (D : ℤ) • vectorBlock A := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
    beta_reduce
    rw [projectorAction_map, map_matrix_smul, e1, map_natCast]; exact fixed_iff_projectorAction_eq_smul.1 ((hB w).1 hw))
  obtain ⟨r1, r2⟩ := h3 (A.map φ) (φ c) (v.map φ) (X.map φ) (by
    have : (_ : MatrixFamily _ ℤ).map φ = (_ : MatrixFamily _ ℤ).map φ := CongruenceAndGaloisLifting.matrix_congr_iff_exists_smul.1 e
    rwa [Matrix.map_mul, Matrix.map_mul, parabolicElement_map] at this)
  have hMapEq : (v - c • vectorBlock (u N)).map φ = castBlock ((u N).map φ) * (vectorBlock A).map φ := by
    rw [Matrix.map_sub _ (map_sub φ), map_matrix_smul]; exact r1
  refine ⟨fun i j => (hDvdIff _).2 (congrFun (congrFun (show Matrix.map _ φ = 0 from ?_) i) j), fun χ h => (hDvdIff _).2 ?_⟩
  · rw [Matrix.map_sub _ (map_sub φ), map_matrix_smul, projectorAction_map, hMapEq, cm, ← projectorAction_map, e3, map_matrix_smul, Matrix.mul_smul, sub_self]
  · rw [map_trace_mul, Matrix.map_sub _ (map_sub φ), Matrix.map_add _ (map_add φ), map_matrix_smul, altForm_map,
      Matrix.map_add _ (map_add φ)]
    exact (congrArg (fun x => (χ.map φ * x).trace) r2).trans (hTraceOrth χ _ h (e2 ▸ hS))
end MixedShimura2.PointedDifferentialAlgebra
