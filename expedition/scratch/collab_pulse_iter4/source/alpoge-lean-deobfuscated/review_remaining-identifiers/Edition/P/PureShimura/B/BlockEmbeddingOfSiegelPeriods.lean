/- Reading edition
Defines a linear block embedding conjugated by a symplectic splitting and chooses Siegel
points whose period matrices are block embedded, proving trace, symplecticity, equality
and denominator properties.
-/

import P.PureShimura.P.PeriodRepresentationIdempotents
import P.Siegel.G.GaloisLiftsOfSiegelThetaValues
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.WeightProof
open Matrix Siegel2 SubmoduleModel
open W (reindexRat realSquareMatrix FrameworkConditions IsTrivialOn Pair hasBoundedDenominator)
open SubdataAndModularForms (symplecticTrace Db hPolar neatCompatibleMonoid ApproximableFamily taggedConsistencyRows IsBoundedIsogeny2 SeparatedByPoints queryKey)
variable {m g g' X Y B₁ : ℕ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {ψ e e₂ A A' : SquareMatrix m R} {B B' : MatrixFamily g' R} {S T : Matrix (SymplecticIndex g) (Fin m ⊕ SymplecticIndex g') R}
  {S' T' : Matrix (Fin m ⊕ SymplecticIndex g') (SymplecticIndex g) R}
variable (S S') in
def exceptionRateNNReal : SquareMatrix m R × MatrixFamily g' R →ₗ[R] MatrixFamily g R where
  toFun x := S * fromBlocks x.1 0 0 x.2 * S'
  map_add' x y := by rw [← Matrix.add_mul, ← Matrix.mul_add, fromBlocks_add]; simp
  map_smul' c x := by rw [← Matrix.smul_mul, ← Matrix.mul_smul, fromBlocks_smul]; simp
theorem epsilon_eq_first_offset_mul_ratio : exceptionRateNNReal S S' (A, B) = S * fromBlocks A 0 0 B * S' := rfl
theorem map_blockProd (f : R →+* R') : (exceptionRateNNReal S S' (A, B)).map f = exceptionRateNNReal (S.map f) (S'.map f) (A.map f, B.map f) := by
  simp [epsilon_eq_first_offset_mul_ratio, Matrix.map_mul, fromBlocks_map]
variable (ψ e S S') in
abbrev IsLiftCompatible : Prop := SymplecticSplitting (fromBlocks ψ 0 0 (-J (Fin g') R)) (fromBlocks e 0 0 1) S S'
variable (F : IsLiftCompatible ψ e S S') (F' : IsLiftCompatible ψ e₂ T T')
include F
theorem IsLiftCompatible.map (f : R →+* R') : IsLiftCompatible (ψ.map f) (e.map f) (S.map f) (S'.map f) := by
  simpa [fromBlocks_map, Matrix.map_neg _ (map_neg f)] using SymplecticSplitting.map F f
theorem blockProd_mul : exceptionRateNNReal T S' (A, B) * exceptionRateNNReal S T' (A', B') = exceptionRateNNReal T T' (A * e * A', B * B') := by
  simp [epsilon_eq_first_offset_mul_ratio, F.mul, fromBlocks_multiply]
theorem trace_blockEmbed : (exceptionRateNNReal S S' (A, B)).trace = (A * e).trace + B.trace := by simp [epsilon_eq_first_offset_mul_ratio, F.translateWitt, fromBlocks_multiply, trace_fromBlocks_diag]
theorem infSymplectic_blockEmbed (a : coordIndex5 ψ A (-A)) (b : IsInfinitesimallySymplectic B) : IsInfinitesimallySymplectic (exceptionRateNNReal S S' (A, B)) :=
  intertwining_neg_iff.1 ((F.adjoin_eq_ev F (a.shiftedVertexProduct (intertwining_neg_iff.2 b))).trans (congrArg _ (map_neg (exceptionRateNNReal S S') (A, B))))
theorem blockEmbed_eq_iff : exceptionRateNNReal S S' (A, B) = exceptionRateNNReal S S' (A', B) ↔ e * A * e = e * A' * e := (F.ext F).trans (by simp [fromBlocks_multiply])
end
theorem posDef_fromBlocks2 {κ ι : Type} [Fintype κ] [Fintype ι] {P : Matrix κ κ ℝ} {Q : Matrix ι ι ℝ} (a : P.PosDef) (b : Q.PosDef) :
    (fromBlocks P 0 0 Q).PosDef := .of_dotProduct_mulVec_pos (a.1.fromBlocks conjTranspose_zero b.1) fun x n => by
  rw [← Sum.elim_comp_inl_inr x] at n ⊢
  simp only [fromBlocks_mulVec, star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim]
  by_cases c : x ∘ Sum.inl = 0
  · exact add_pos_of_nonneg_of_pos (a.posSemidef.dotProduct_mulVec_nonneg _) (b.dotProduct_mulVec_pos fun d => n (by rw [c, show x ∘ Sum.inr = 0 from d]; simp))
  · exact add_pos_of_pos_of_nonneg (a.dotProduct_mulVec_pos c) (b.posSemidef.dotProduct_mulVec_nonneg _)
variable {D : Datum2} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a e' e₂ : SquareMatrix m ℚ} {z : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ}
  {x x' y : Vec2 D.n ℝ} {q : ℚ} {i i' : Fin 2} {l l' : SquareMatrix D.n ℚ} {S T : Matrix (SymplecticIndex g) (Fin m ⊕ SymplecticIndex g') ℚ}
  {S' T' : Matrix (Fin m ⊕ SymplecticIndex g') (SymplecticIndex g) ℚ} {σ σ' : CoordinateFamily g'}
variable (ρ z S S' σ) in
def periodPoint2 (x : Vec2 D.n ℝ) : CoordinateFamily g := Classical.epsilon fun τ => τ ∈ siegelProof g ∧ hcLe2 τ = exceptionRateNNReal (realPeriodCoords S) (realPeriodCoords S') (doubledPeriodMatrix ρ z x, hcLe2 σ)
theorem exists_common_denominator41 (d : Db Y S) (d' : Db Y S') : ∃ N : ℕ, 0 < N ∧ N ≤ Y * Y ∧ (∀ M : Matrix (Fin m ⊕ SymplecticIndex g') (Fin m ⊕ SymplecticIndex g') ℚ, Z M → Z ((N : ℚ) • (S * M * S'))) ∧
    ∀ M : MatrixFamily g ℚ, Z M → Z ((N : ℚ) • (S' * M * S)) := by
  obtain ⟨k, a, b, h⟩ := heightDominated_iff2.1 d
  obtain ⟨k', a', b', h'⟩ := heightDominated_iff2.1 d'
  refine ⟨k * k', Nat.mul_pos a a', Nat.mul_le_mul b b', fun M u => ?_, fun M u => ?_⟩
  · simpa [smul_smul, mul_comm] using (h.mul u).mul h'
  · simpa [smul_smul] using (h'.mul u).mul h
variable (R : HasLocalFactorNetwork ρ ψ a z y t e X q) (V : logT ρ ψ a e' z e y q i l) (F : IsLiftCompatible ψ e' S S') (hσ : σ ∈ siegelProof g')
include R V F hσ
theorem periodPoint_spec (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) : periodPoint2 ρ z S S' σ x ∈ siegelProof g ∧ hcLe2 (periodPoint2 ρ z S S' σ x) = exceptionRateNNReal (realPeriodCoords S) (realPeriodCoords S') (doubledPeriodMatrix ρ z x, hcLe2 σ) := by
  have G : IsLiftCompatible (realSquareMatrix ψ) (realSquareMatrix e') (realPeriodCoords S) (realPeriodCoords S') := F.map (Rat.castHom ℝ)
  obtain ⟨-, a1, a2, a3, -⟩ := V.mv x hx
  obtain ⟨b1, -, hSigmaProp, -⟩ := (complex_structure_properties g').1 σ hσ
  refine Classical.epsilon_spec (HermitianTransfer.ComplexStructureRigidity.exists_siegel_of_complex_structure ?_ ?_)
  · rw [blockProd_mul G, mul_assoc, a2.eq, ← mul_assoc, ← sq, a1, b1]
    exact (map_neg (exceptionRateNNReal _ _) (realSquareMatrix e', 1)).trans (by rw [epsilon_eq_first_offset_mul_ratio, G.mulVec_mulVec_cancel2, G.i])
  have := (posDef_fromBlocks2 (hOrderAux R hx.1) hSigmaProp).conjTranspose_mul_mul_same (B := realPeriodCoords S') fun u v c => by
    simpa [G.i] using congrArg (realPeriodCoords S *ᵥ ·) c
  rwa [epsilon_eq_first_offset_mul_ratio, ← G.q, show fromBlocks (realSquareMatrix ψ) 0 0 (-J (Fin g') ℝ) * fromBlocks (doubledPeriodMatrix ρ z x) 0 0 (hcLe2 σ) * fromBlocks (realSquareMatrix e') 0 0 1 =
    fromBlocks (realSquareMatrix ψ * expPeriod ρ z x) 0 0 (extendModuli σ) * fromBlocks (realSquareMatrix e') 0 0 1 by simp [fromBlocks_multiply, a3, extendModuli], Matrix.mul_assoc,
    Matrix.mul_assoc, G.r, ← Matrix.mul_assoc]
theorem intCast_mulVec_eq (o : D.EquivariantBasisChanges D l ∧ l * l = 1 ∧ hasBoundedDenominator Y l) (d : Db Y S) (d' : Db Y S') (hOneLeProduct4 : X ≤ Y) {Z₁ : Set (MatrixFamily g' ℤ)}
    (s : hcLe2 σ ∈ Submodule.span ℝ (intMatrixToReal2 '' Z₁)) (s' : ∀ A ∈ Z₁, symplecticTrace A ≤ Y ∧ IsInfinitesimallySymplectic A ∧ ∀ A' ∈ Z₁, A * A' = A' * A)
    (hB : (Y + 2) ^ (2 * (m * (1 + m) + m) + 6) ≤ B₁) : ApproximableFamily D l (fun k => exceptionRateNNReal S S' (ρ k, 0)) (periodPoint2 ρ z S S' σ) B₁ q := by
  have p := R.pair.1
  have G : IsLiftCompatible (realSquareMatrix ψ) (realSquareMatrix e') (realPeriodCoords S) (realPeriodCoords S') := F.map (Rat.castHom ℝ)
  have r : ∀ v, taggedConsistencyRows D (fun k => exceptionRateNNReal S S' (ρ k, 0)) v = exceptionRateNNReal (realPeriodCoords S) (realPeriodCoords S') (rhoCombination ρ v, 0) := fun v => by
    rw [rhoCombination, ← LinearMap.inl_apply (R := ℝ), map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, map_smul]; exact congrArg _ ((map_blockProd (Rat.castHom ℝ)).trans (by rw [Matrix.map_zero _ (map_zero _)]; rfl))
  have hIdempotent : realSquareMatrix e' * realSquareMatrix e' = realSquareMatrix e' := (realCast_mul2 _ _).symm.trans (congrArg realSquareMatrix V.id.1)
  have r2 : ∀ v, reindexRat l v = v → (taggedConsistencyRows D (fun k => exceptionRateNNReal S S' (ρ k, 0)) v ^ 2).trace = (rhoCombination ρ v ^ 2 * realSquareMatrix e').trace := fun v f => by
    rw [r, sq, blockProd_mul G, trace_blockEmbed G, mul_zero, trace_zero, add_zero, mul_assoc, mul_assoc, (V.stabilizer_proj_eq_of_cond_indep v f).eq, ← mul_assoc (realSquareMatrix e'), hIdempotent,
      ← (V.stabilizer_proj_eq_of_cond_indep v f).eq, sq, mul_assoc]
  generalize hk : 2 * (m * (1 + m) + m) = k at hB
  have b1 : Y * Y * Y ≤ (Y + 2) ^ (k + 6) ∧ Y ≤ (Y + 2) ^ (k + 6) ∧ (Y * Y) ^ 2 * ((Y + 2) ^ k + Y) ≤ (Y + 2) ^ (k + 6) := by
    have u : 0 < (Y + 2) ^ k := by positivity
    have w : (Y * Y) ^ 2 ≤ (Y + 2) ^ 4 := by rw [← sq, ← pow_mul]; exact Nat.pow_le_pow_left (by omega) _
    refine ⟨le_trans (by nlinarith) (Nat.pow_le_pow_right (i := 3) (by omega) (by omega)),
      le_trans (by omega) (Nat.le_self_pow (by omega) _), (Nat.mul_le_mul w (show _ ≤ (Y + 2) ^ k * (Y + 2) ^ 2 by nlinarith)).trans_eq (by ring)⟩
  replace b1 := And.intro (b1.1.trans hB) (And.intro (b1.2.1.trans hB) (b1.2.2.trans hB))
  obtain ⟨N, n0, n1, hNProp, -⟩ := exists_common_denominator41 d d'
  have hZPow : ∀ j, Z (a ^ j) := fun j => by
    obtain ⟨c, u, v, w⟩ := heightDominated_iff2.1 R.den.2.2.2.1
    rw [le_antisymm v u, Nat.cast_one, one_smul] at w
    induction j with
    | zero => exact hOneLeZ2
    | succ j ih => exact pow_succ a j ▸ ih.mul w
  let U : Set (MatrixFamily g ℤ) := {A | ∃ b ∈ Algebra.adjoin ℚ {a}, ∃ c ∈ insert 0 Z₁, coordIndex5 ψ b (-b) ∧ (-b * b * e').trace ≤ (X + 2) ^ k ∧
    matrixCentralizer A = (N : ℚ) • exceptionRateNNReal S S' (b, matrixCentralizer c)}
  have re : ∀ {A b c}, matrixCentralizer A = (N : ℚ) • exceptionRateNNReal S S' (b, matrixCentralizer c) → intMatrixToReal2 A = (N : ℝ) • exceptionRateNNReal (realPeriodCoords S) (realPeriodCoords S') (realSquareMatrix b, intMatrixToReal2 c) := fun {A b c} w => by
    have u : ∀ {g} (A : MatrixFamily g ℤ), intMatrixToReal2 A = realPeriodCoords (matrixCentralizer A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [u, u, w]
    exact (Matrix.ext fun _ _ => Rat.cast_mul _ _ : _ = ((N : ℚ) : ℝ) • realPeriodCoords _).trans (congrArg₂ _ (Rat.cast_natCast N) (map_blockProd _))
  have gen : ∀ b ∈ Algebra.adjoin ℚ {a}, ∀ c ∈ insert 0 Z₁, Z b → coordIndex5 ψ b (-b) → (-b * b * e').trace ≤ (X + 2) ^ k →
      exceptionRateNNReal (realPeriodCoords S) (realPeriodCoords S') (realSquareMatrix b, intMatrixToReal2 c) ∈ Submodule.span ℝ (intMatrixToReal2 '' U) := fun b u c v w j o =>
    let ⟨A, h⟩ := (hNProp _ (w.shiftedVertexProduct (traceOrthogonalCenter c))).ex
    (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 n0.ne')).1 (Submodule.subset_span ⟨A, ⟨b, u, c, v, j, o, h⟩, re h⟩)
  have s0 : ∀ c ∈ insert 0 Z₁, symplecticTrace c ≤ Y ∧ IsInfinitesimallySymplectic (matrixCentralizer c) ∧ ∀ c' ∈ insert 0 Z₁, c * c' = c' * c := by
    rintro c (rfl | u)
    · simp [symplecticTrace, IsInfinitesimallySymplectic]
    refine ⟨(s' c u).1, ?_, Set.forall_mem_insert.2 ⟨by simp, (s' c u).2.2⟩⟩
    rw [IsInfinitesimallySymplectic, ← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _),
      (s' c u).2.1, Matrix.map_zero _ (map_zero _)]
  refine ⟨⟨o.1, o.2.1, mono44 o.2.2 b1.2.1, fun j => mono44 (heightDominated_mul (heightDominated_mul d (heightDominated_fromBlocks (mono44 (R.den.1 j) hOneLeProduct4) fun _ _ => zero_mem _)) d')
    b1.1, R.trace_height_bound.1⟩, fun v v' f f' => ⟨r v ▸ infSymplectic_blockEmbed G (rep_isAntiIntertwining p v) (by simp [IsInfinitesimallySymplectic]), ?_⟩, ⟨exceptionRateNNReal (realPeriodCoords S) (realPeriodCoords S') (z, hcLe2 σ), U, ?_, ?_,
      fun x hx => ⟨(periodPoint_spec R V F hσ hx).1, by rw [(periodPoint_spec R V F hσ hx).2, r, ← map_smul, ← map_add]; simp [doubledPeriodMatrix]⟩⟩, fun x hx v f =>
    ⟨fun u => (r2 v f).trans ((V.mv x hx).2.2.2.2 v u f), fun u => ?_⟩⟩
  · rw [r, r, r, blockProd_mul G, blockProd_mul G, ← map_sub, Prod.mk_sub_mk, sub_self, blockEmbed_eq_iff G, productMultiplicity_ad p, (V.stabilizer_proj_eq_of_cond_indep v f).eq, (V.stabilizer_proj_eq_of_cond_indep v' f').eq,
      mul_assoc _ (rhoCombination ρ v), mul_assoc _ (rhoCombination ρ v'), ← mul_sub, ← mul_assoc, hIdempotent]
  · rw [← Prod.fst_add_snd (z, hcLe2 σ), map_add]
    refine add_mem ((Submodule.span_le (p := .comap (exceptionRateNNReal (realPeriodCoords S) (realPeriodCoords S') ∘ₗ .inl ℝ _ _) (.span ℝ (intMatrixToReal2 '' U)))).2 ?_ (exists_nonzero_control_one_of_inv_ht R))
      ((Submodule.span_le (p := .comap (exceptionRateNNReal (realPeriodCoords S) (realPeriodCoords S') ∘ₗ .inr ℝ _ _) (.span ℝ (intMatrixToReal2 '' U)))).2 ?_ s)
    · rintro _ ⟨j, u, v, rfl⟩
      have := gen (a ^ j) (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) j) 0 (.inl rfl) (hZPow j)
        (v.neg_pow a ▸ (intertwining_neg_iff.2 p.cm.2.2.1).pow j) (v.neg_pow a ▸ hk ▸ trace_pow_le R V u)
      rwa [realSquareMatrix_eq_cast, map_pow, show intMatrixToReal2 (0 : MatrixFamily g' ℤ) = 0 from Matrix.map_zero _ Int.cast_zero] at this
    · rintro _ ⟨c, u, rfl⟩
      have := gen 0 (zero_mem _) c (.inr u) (fun _ _ => zero_mem _) (by simp [coordIndex5]) (by simp; positivity)
      rwa [realSquareMatrix_eq_cast, map_zero] at this
  · rintro A ⟨b, u, c, v, j, o, h⟩
    have be := commute_of_mem_adjoin V.id.2.2.1.symm u
    have sp := infSymplectic_blockEmbed F j (s0 c v).2.1
    refine ⟨Int.cast_le (R := ℚ).1 ?_, intCast_injective2 ?_, ?_, fun v f => ?_⟩
    · have w : (-matrixCentralizer c * matrixCentralizer c).trace ≤ Y := by
        rw [← symplecticTrace_eq (intertwining_neg_iff.2 (s0 c v).2.1), symplecticNorm_map, eq_intCast]; exact_mod_cast (s0 c v).1
      rw [← eq_intCast (Int.castRingHom ℚ), ← symplecticNorm_map, show A.map _ = _ from h, symplecticNorm_smul, symplecticTrace_eq (intertwining_neg_iff.2 sp), ← map_neg, Prod.neg_mk,
        blockProd_mul F, trace_blockEmbed F, mul_assoc (-b), be, ← mul_assoc, mul_assoc _ e', V.id.1]
      refine (mul_le_mul_of_nonneg_left (add_le_add o w) (sq_nonneg _)).trans ?_
      exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_left n1 2) (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) k) Y)).trans b1.2.2
    · rw [matrixCentralizer, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_J, transpose_map, show A.map _ = _ from h, transpose_smul,
        smul_mul_assoc, mul_smul_comm, ← smul_add, sp, smul_zero, matrixCentralizer, Matrix.map_zero _ (map_zero _)]
    · rintro A' ⟨b', u', c', v', -, -, h'⟩
      refine intCast_injective2 (Matrix.map_mul.trans (.trans ?_ Matrix.map_mul.symm))
      rw [show A.map _ = _ from h, show A'.map _ = _ from h', smul_mul_smul_comm, smul_mul_smul_comm, blockProd_mul F, blockProd_mul F, ← Matrix.map_mul,
        ← Matrix.map_mul, (s0 c v).2.2 c' v', ← be, ← commute_of_mem_adjoin V.id.2.2.1.symm u', mul_assoc, mul_assoc,
        commute_of_mem_adjoin (commute_of_mem_adjoin rfl u).symm u']
    have : Commute (realSquareMatrix b) (rhoCombination ρ v) := Commute.sum_right _ _ _ fun k _ => Commute.smul_right
      (Commute.map (commute_of_mem_adjoin (p.lie k k).2.2.symm u).symm ratMatrixToRealHom) _
    rw [re h, r, smul_mul_assoc, mul_smul_comm, blockProd_mul G, blockProd_mul G, mul_zero, zero_mul, (V.stabilizer_proj_eq_of_cond_indep v f).eq, ← realCast_mul2, ← be, realCast_mul2,
      mul_assoc, mul_assoc, this.eq]
  have c : Commute (rhoCombination ρ v) (rhoCombination ρ x) := (sub_eq_zero.1 ((productMultiplicity_ad p x v).symm.trans (by rw [u, rho_linear_apply, map_zero]))).symm
  have := trace_mul_projection_le (hOrderAux R hx.1) (hOrderAux R hx.1) (commute_copyTailWeight p (commute_productMultiplicity_a p v) c).eq (rep_isAntiIntertwining p v) hIdempotent V.id.2.1.r ((V.mv x hx).2.2.1.smul_right _).exp_right
  have w := trace_comm_mul R hx.1 v
  rw [L.twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, u, mulVec_zero, smul_zero, add_zero] at w
  rw [neg_mul, neg_mul, trace_neg, trace_neg] at this
  rw [r2 v f, sq]
  exact (this.trans w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hOneLeProduct4.trans b1.2.1)) (GaloisTransferData.domainPairMatrix_nonneg hx.1 v))
theorem period_points_close (V' : logT ρ ψ a e₂ z e y q i' l') (F' : IsLiftCompatible ψ e₂ T T') (hσ' : σ' ∈ siegelProof g') (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) (hx' : x' ∈ IsTrivialOn D (realSquareMatrix l'))
    (d : Db Y T) (d' : Db Y S') {φ φ' φ''} (b : Db Y φ) (o : φ' * φ = fromBlocks e' 0 0 1) (u : fromBlocks e₂ 0 0 1 * φ = φ)
    (v : φ * fromBlocks e' 0 0 1 = φ) (c : realPeriodCoords φ * fromBlocks (doubledPeriodMatrix ρ z x) 0 0 (hcLe2 σ) = fromBlocks (doubledPeriodMatrix ρ z x') 0 0 (hcLe2 σ') * realPeriodCoords φ)
    (j : coordIndex5 (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) φ φ'') (w : (φ'' * φ).trace ≤ Y) (hB : (Y + 2) ^ 3 ≤ B₁) :
    IsBoundedIsogeny2 B₁ (periodPoint2 ρ z S S' σ x) (periodPoint2 ρ z T T' σ' x') (T * φ * S') := by
  refine ⟨(isUnit_det_of_left_inverse (B := S * φ' * T') (by rw [F'.mul, mul_assoc φ', u, o, F.mulVec_mulVec_cancel2, F.i])).ne_zero,
    mono44 (heightDominated_mul (heightDominated_mul d b) d') (le_trans (by nlinarith) hB), ?_, ?_⟩
  · rw [F.symplecticTrace F' j, mul_assoc φ'', u, mul_assoc, v]
    exact w.trans (Nat.cast_le.2 ((le_trans (by omega) (Nat.le_self_pow (by omega) _)).trans hB))
  rw [(periodPoint_spec R V F hσ hx).2, (periodPoint_spec R V' F' hσ' hx').2, epsilon_eq_first_offset_mul_ratio, epsilon_eq_first_offset_mul_ratio, show toR (T * φ * S') = realPeriodCoords T * realPeriodCoords φ * realPeriodCoords S' by
    rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl, (SymplecticSplitting.map F _).mul, (SymplecticSplitting.map F' _).mul, ← Matrix.map_mul (L := φ), v, c,
    mul_assoc _ _ (realPeriodCoords φ), ← Matrix.map_mul, u]

end PureShimura2.ModularFunctionBounds.WeightProof
