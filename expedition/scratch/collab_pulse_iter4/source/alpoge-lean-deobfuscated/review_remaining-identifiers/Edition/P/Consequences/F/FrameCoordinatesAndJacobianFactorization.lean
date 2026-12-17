/- Reading edition
Reindexes selected frame coordinates as combined parameters and constructs a bounded pair
whose embedded logarithmic Jacobians factor the original frame determinants.
-/

module
public import P.Consequences.F.FrameLogJacobianExpansions
public import P.Consequences.C.CoordinateBasisAndBoundedPairs
public import P.Consequences.D.DerivationsAndTranscendenceBases
public import P.Vojta.B.BoundedSolutionsOverGeneratedFields
public import P.Vojta.L.LocalToGlobalPolynomialHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DeriveLogDerivativeHeightBound.Frames2
open NumberField Height Module MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta CoordinateHeightReduction

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {Y : Type} [Fintype Y] {n : ℕ}

abbrev Index2 (γ : Type) (r : ℕ) (Y : Type) (n : ℕ) : Type := (γ ⊕ Fin (r + 1)) ⊕ (Y × Fin n)

def combinedValues (c : γ → k) (ξ : Fin (r + 1) → K) (y : Y → Fin n → K) : Index2 γ r Y n → K :=
  Sum.elim (Sum.elim (fun j => algebraMap k K (c j)) ξ) fun p => y p.1 p.2

def combinedIndices (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : Finset (Index2 γ r Y n) :=
  (U.disjSum T).map ⟨Sum.inl, Sum.inl_injective⟩

def indexEquiv3 (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : U ⊕ T ≃ combinedIndices U T Y n :=
  Equiv.ofBijective (fun a => ⟨.inl (Sum.map Subtype.val Subtype.val a), by cases a <;> simp [combinedIndices]⟩) (by
    constructor
    · intro a b h
      have h' := congrArg Subtype.val h
      cases a <;> cases b <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h' <;>
        first | exact absurd h' id | (congr 1; exact Subtype.ext h')
    · rintro ⟨x, hx⟩
      simp only [combinedIndices, Finset.mem_map, Finset.mem_disjSum, Function.Embedding.coeFn_mk] at hx
      obtain ⟨x, (⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩), rfl⟩ := hx
      · exact ⟨.inl ⟨j, hj⟩, rfl⟩
      · exact ⟨.inr ⟨t, ht⟩, rfl⟩)

variable {c : γ → k} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem coords_at_parameter_equiv (y : Y → Fin n → K) (a : U ⊕ T) :
    combinedValues c ξ y (indexEquiv3 U T Y n a) = combinedParameters c U ξ T a := by
  cases a <;> rfl

theorem restricted_coords_eq_parameters_comp (y : Y → Fin n → K) :
    (fun t : combinedIndices U T Y n => combinedValues c ξ y t) = combinedParameters c U ξ T ∘ (indexEquiv3 U T Y n).symm := by
  funext t
  obtain ⟨a, rfl⟩ := (indexEquiv3 U T Y n).surjective t
  simp [coords_at_parameter_equiv]

private theorem bounded_rename8 {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem algOfSize_comp_equiv2 {g : ℕ} {τ τ' R : Type} [CommRing R] {v : τ → R} (e : τ' ≃ τ) {x : R}
    (h : AlgOfSize2 g v x) : AlgOfSize2 g (v ∘ e) x := by
  obtain ⟨H, h0, hb, he⟩ := h
  have hf : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    bounded_rename8 hf hb, ?_⟩
  have hc : (fun o : Option τ' => o.elim x (v ∘ e)) ∘ Option.map e.symm = fun o => o.elim x v := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc, he]

theorem isAlgebraic_of_algOfSize2 {τ : Type} {v : τ → K} (hWitness : AlgebraicIndependent ℚ v) {e : ℕ} {x : K}
    (hx : AlgOfSize2 e v x) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  obtain ⟨poly, hp0, hpx⟩ := Size2.SpanBounds.is_algebraic_adjoin_of_alg_of_size9 hWitness hx
  let f : Algebra.adjoin ℚ (Set.range v) →+* IntermediateField.adjoin ℚ (Set.range v) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range v))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨poly.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem derivation_sum_smul_apply {β : Type} (d : β → Derivation ℚ K K) (s : Finset β) (a : β → K) (x : K) :
    (∑ b ∈ s, a b • d b) x = ∑ b ∈ s, a b * d b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem val_one2 {F : Type} [Field F] (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [RationalPoint2.val, dif_pos z.A.one_mem]
  exact map_one z.φ

variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} {o : Fin (r + 1)}

theorem exists_jointly_surjective_system {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) (hG : Good G) {Φ : ω.GenericFrame o ξ}
    (hT : Φ.n = T.card) (hind : AlgebraicIndependent ℚ (combinedParameters c U ξ T)) (y : Y → Fin Φ.n → K)
    (hy0 : ∀ f m, y f m ≠ 0) {m : ℕ}
    (hm : Fintype.card (Index2 γ r Y Φ.n) + 2 ≤ m)
    (hAlgOfSize : ∀ i, AlgOfSize2 m (combinedParameters c U ξ T) (combinedValues c ξ y i)) :
    ∃ (P : StatementData.Pair) (restrictTo : Fin P.n → Fin (P.M + 1)) (emb : P.K →+* K) (e : Fin P.n ≃ U ⊕ T)
      (u : Y → Fin P.n → P.K) (σ : T ≃ Fin Φ.n),
      Function.Injective emb ∧ PairBounded2 (G m) P restrictTo ∧ ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P restrictTo ∧
      (∀ i, emb (P.x (restrictTo i)) = combinedParameters c U ξ T (e i)) ∧
      (∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K F),
        logHeight (fun b => z.val (emb (P.x b))) ≤ ∑ i, logHeight₁ (z.val (combinedValues c ξ y i))) ∧
      (∀ f s, QuotOfSize2 1 P.x (u f s)) ∧
      (∀ f s, (∃ j : U, emb (u f s) = algebraMap k K (c j)) ∨ ∃ m, emb (u f s) = y f m) ∧
      ∀ f, frameLogJacobian4 Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * emb (P.logJacobian2 (u f)) := by
  classical
  haveI := LocalDerivativeReduction.rat_scalar_tower_of_char_zero (k := k) (K := K)
  have hrange : Set.range (fun t : combinedIndices U T Y Φ.n => combinedValues c ξ y t) = Set.range (combinedParameters c U ξ T) := by
    rw [restricted_coords_eq_parameters_comp, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have hCoordsIndependent : AlgebraicIndependent ℚ fun t : combinedIndices U T Y Φ.n => combinedValues c ξ y t := by
    rw [restricted_coords_eq_parameters_comp]
    exact hind.comp _ (indexEquiv3 U T Y Φ.n).symm.injective
  have hAlg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (combinedParameters c U ξ T))) (combinedValues c ξ y i) :=
    fun i => isAlgebraic_of_algOfSize2 hind (hAlgOfSize i)
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : combinedIndices U T Y Φ.n => combinedValues c ξ y t))
      (combinedValues c ξ y i) := by
    rw [hrange]
    exact hAlg
  obtain ⟨shiftDerivation, hShiftSpec⟩ := exists_dual_derivations (combinedValues c ξ y) (combinedIndices U T Y Φ.n) hCoordsIndependent halg
  have hAlgSize : ∀ i, AlgOfSize2 m (fun t : combinedIndices U T Y Φ.n => combinedValues c ξ y t) (combinedValues c ξ y i) := fun i => by
    rw [restricted_coords_eq_parameters_comp]
    exact algOfSize_comp_equiv2 (indexEquiv3 U T Y Φ.n).symm (hAlgOfSize i)
  have hBound := pair_bounded_of_coordinate_relations hL hG (combinedValues c ξ y) (combinedIndices U T Y Φ.n) shiftDerivation m hm hCoordsIndependent hAlgSize
  have hCoordEq : ∀ i, combinedValues c ξ y i ≠ 0 →
      ((pairCoords (combinedValues c ξ y) ((Fintype.equivFin (Index2 γ r Y Φ.n) i).succ) : _) : K) = combinedValues c ξ y i := by
    intro i hi
    simp [pairCoords, paddedCoordinates, nonzeroEntry, hi]
  have hCoordEquiv : ∀ s, combinedValues c ξ y ((combinedIndices U T Y Φ.n).equivFin.symm s) =
      combinedParameters c U ξ T ((indexEquiv3 U T Y Φ.n).symm ((combinedIndices U T Y Φ.n).equivFin.symm s)) :=
    fun s => congrFun (restricted_coords_eq_parameters_comp y) _
  have hCoordNe : ∀ s, combinedValues c ξ y ((combinedIndices U T Y Φ.n).equivFin.symm s) ≠ 0 := fun s => by
    rw [hCoordEquiv]; exact hind.ne_zero _
  have hExistsDeriv : ∀ s, ∃ D : Derivation ℚ K K, ∀ x : gen (combinedValues c ξ y),
      D (algebraMap (gen (combinedValues c ξ y)) K x) = algebraMap (gen (combinedValues c ξ y)) K (shiftDerivation s x) :=
    fun s => FieldDerivations.exists_derivation_extension (shiftDerivation s)
  choose Datum2 hPairEq11 using hExistsDeriv
  have hCoordDeriv2 : ∀ s' s, Datum2 s (combinedValues c ξ y ((combinedIndices U T Y Φ.n).equivFin.symm s')) = if s' = s then 1 else 0 := by
    intro s' s
    have h := congrArg (algebraMap (gen (combinedValues c ξ y)) K) (hShiftSpec s' s)
    have hx : algebraMap (gen (combinedValues c ξ y)) K ((pairOfGenerators (combinedValues c ξ y) shiftDerivation).x (pairCoordIndex (combinedIndices U T Y Φ.n) s')) =
        combinedValues c ξ y ((combinedIndices U T Y Φ.n).equivFin.symm s') := hCoordEq _ (hCoordNe s')
    have h2 := (hPairEq11 s ((pairOfGenerators (combinedValues c ξ y) shiftDerivation).x (pairCoordIndex (combinedIndices U T Y Φ.n) s'))).trans h
    rw [hx] at h2
    rw [h2]
    by_cases hs : s' = s
    · rw [if_pos hs]
      exact (congrArg (algebraMap (gen (combinedValues c ξ y)) K) (if_pos hs)).trans (map_one _)
    · rw [if_neg hs]
      exact (congrArg (algebraMap (gen (combinedValues c ξ y)) K) (if_neg hs)).trans (map_zero _)
  set e : Fin (combinedIndices U T Y Φ.n).card ≃ U ⊕ T := (combinedIndices U T Y Φ.n).equivFin.symm.trans (indexEquiv3 U T Y Φ.n).symm
    with he
  have hCoordsEqParams : ∀ s, combinedValues c ξ y ((combinedIndices U T Y Φ.n).equivFin.symm s) = combinedParameters c U ξ T (e s) := hCoordEquiv
  have hParamDeriv2 : ∀ a b, Datum2 (e.symm b) (combinedParameters c U ξ T a) = if a = b then 1 else 0 := by
    intro a b
    have h := hCoordDeriv2 (e.symm a) (e.symm b)
    rw [hCoordsEqParams, Equiv.apply_symm_apply] at h
    rw [h]
    exact if_congr e.symm.injective.eq_iff rfl rfl
  have hchain : ∀ i (x : K), IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (combinedParameters c U ξ T))) x →
      Φ.D i x = ∑ t : T, Φ.D i (ξ t) * Datum2 (e.symm (.inr t)) x := by
    intro i x hx
    let adjustedDeriv : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ - ∑ a : U ⊕ T, Φ.D i (combinedParameters c U ξ T a) • Datum2 (e.symm a)
    have hDerivZero : adjustedDeriv x = 0 := by
      refine FieldDerivations.derivation_zero_of_algebraic_adjoin (E := ℚ) (C := K) (K := K) adjustedDeriv ?_ hx
      rintro _ ⟨a, rfl⟩
      simp only [adjustedDeriv, Derivation.sub_apply, derivation_sum_smul_apply, hParamDeriv2, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Derivation.coe_restrictScalars, sub_self]
    have h : Φ.D i x - ∑ a, Φ.D i (combinedParameters c U ξ T a) * Datum2 (e.symm a) x = 0 := by
      rw [← derivation_sum_smul_apply]
      exact hDerivZero
    rw [sub_eq_zero.1 h, Fintype.sum_sum_type]
    simp [combinedParameters]
  obtain ⟨σ₀⟩ : Nonempty (T ≃ Fin Φ.n) := ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])⟩
  obtain ⟨u, huDef⟩ : ∃ u : Y → Fin (combinedIndices U T Y Φ.n).card → gen (combinedValues c ξ y), u = fun f s =>
      pairCoords (combinedValues c ξ y) ((Fintype.equivFin (Index2 γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ) := ⟨_, rfl⟩
  have hc0 : ∀ j : U, algebraMap k K (c j) ≠ 0 := fun j => hind.ne_zero (.inl j)
  have hu : ∀ f s, algebraMap (gen (combinedValues c ξ y)) K (u f s) =
      Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) (e s) := by
    intro f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [huDef]
    dsimp only
    rw [ha]
    cases a with
    | inl j =>
      simp only [Sum.elim_inl, IntermediateField.algebraMap_apply]
      exact hCoordEq (Sum.inl (Sum.inl j.1)) (hc0 j)
    | inr t =>
      simp only [Sum.elim_inr, IntermediateField.algebraMap_apply]
      exact hCoordEq (Sum.inr (f, σ₀ t)) (show y f (σ₀ t) ≠ 0 from hy0 f (σ₀ t))
  refine ⟨pairOfGenerators (combinedValues c ξ y) shiftDerivation, pairCoordIndex (combinedIndices U T Y Φ.n), algebraMap (gen (combinedValues c ξ y)) K, e, u, σ₀,
    (algebraMap (gen (combinedValues c ξ y)) K).injective, hBound, hShiftSpec, fun i => (hCoordEq _ (hCoordNe i)).trans (hCoordsEqParams i),
    ?_, ?_, ?_, ?_⟩
  ·
    intro F _ _ z
    refine (ArithmeticCore.V.Northcott3.log_height_le_sum_log_height_one3 _).trans ?_
    rw [Fin.sum_univ_succ]
    have h0 : algebraMap (gen (combinedValues c ξ y)) K ((pairOfGenerators (combinedValues c ξ y) shiftDerivation).x 0) = 1 := by
      show paddedCoordinates (combinedValues c ξ y) 0 = 1
      simp [paddedCoordinates]
    erw [h0]
    rw [val_one2, logHeight₁_one, zero_add]
    refine le_of_eq_of_le (Equiv.sum_comp (Fintype.equivFin (Index2 γ r Y Φ.n)) (fun b =>
      logHeight₁ (z.val (algebraMap (gen (combinedValues c ξ y)) K ((pairOfGenerators (combinedValues c ξ y) shiftDerivation).x b.succ))))).symm
      (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : combinedValues c ξ y i = 0
    · have h1 : algebraMap (gen (combinedValues c ξ y)) K
          ((pairOfGenerators (combinedValues c ξ y) shiftDerivation).x ((Fintype.equivFin (Index2 γ r Y Φ.n)) i).succ) = 1 := by
        show paddedCoordinates (combinedValues c ξ y) ((Fintype.equivFin (Index2 γ r Y Φ.n)) i).succ = 1
        simp [paddedCoordinates, nonzeroEntry, hi]
      rw [h1, val_one2, logHeight₁_one]
      exact zero_le_logHeight₁ _
    · exact le_of_eq (congrArg (fun x => logHeight₁ (z.val x)) (hCoordEq i hi))
  ·
    intro f s
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin ((pairOfGenerators (combinedValues c ξ y) shiftDerivation).M + 1), u f s = (pairOfGenerators (combinedValues c ξ y) shiftDerivation).x b₀ :=
      ⟨(Fintype.equivFin (Index2 γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ,
        by rw [huDef]; rfl⟩
    refine ⟨X b₀, 1, ⟨by simp, by rw [support_X]; simp⟩, ⟨by simp, by simp⟩, by simp, ?_⟩
    rw [hb₀, map_one, one_mul, aeval_X]
  ·
    intro f s
    have h := hu f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [ha] at h
    cases a with
    | inl j => exact .inl ⟨j, h⟩
    | inr t => exact .inr ⟨σ₀ t, h⟩
  ·
    intro f
    have hAlgMapEq : algebraMap (gen (combinedValues c ξ y)) K ((pairOfGenerators (combinedValues c ξ y) shiftDerivation).logJacobian2 (u f)) =
        (Matrix.of fun a b : U ⊕ T => Datum2 (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det := by
      show algebraMap (gen (combinedValues c ξ y)) K (Matrix.of fun i j => shiftDerivation j (u f i) / u f i).det = _
      rw [RingHom.map_det]
      conv_lhs => rw [← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext a b
      have h1 := hu f (e.symm a)
      rw [Equiv.apply_symm_apply] at h1
      simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
      rw [← h1]
      exact congrArg (· / _) (hPairEq11 (e.symm b) (u f (e.symm a))).symm
    have hMatrixEq : (Matrix.of fun a b : U ⊕ T => Datum2 (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det =
        (∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => Datum2 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det := by
      set N := Matrix.of fun a b : U ⊕ T => Datum2 (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a with hN
      have h12 : N.toBlocks₁₂ = 0 := by
        ext j t
        have h := hParamDeriv2 (.inl j) (.inr t)
        simp only [combinedParameters, Sum.elim_inl] at h
        simp [N, Matrix.toBlocks₁₂, h]
      have hTopLeftBlock : N.toBlocks₁₁ = Matrix.diagonal fun j : U => (algebraMap k K (c j))⁻¹ := by
        ext j j'
        have h := hParamDeriv2 (.inl j) (.inl j')
        simp only [combinedParameters, Sum.elim_inl] at h
        by_cases hj : j = j'
        · subst hj
          simp [N, Matrix.toBlocks₁₁, h]
        · simp [N, Matrix.toBlocks₁₁, h, hj]
      have hBottomRightBlock : N.toBlocks₂₂ = Matrix.of fun t t' : T => Datum2 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t) := by
        ext t t'
        simp [N, Matrix.toBlocks₂₂]
      rw [← Matrix.fromBlocks_toBlocks N, h12, Matrix.det_fromBlocks_zero₁₂, hTopLeftBlock, hBottomRightBlock, Matrix.det_diagonal]
    have hDetEq : frameLogJacobian4 Φ (y f) =
        (Matrix.of fun t t' : T => Datum2 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det *
          (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det := by
      have hB : (Matrix.of fun m i' : Fin Φ.n => Datum2 (e.symm (.inr (σ₀.symm i'))) (y f m) / y f m) =
          (Matrix.of fun t t' : T => Datum2 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).submatrix σ₀.symm σ₀.symm := by
        ext m i'
        simp
      rw [← Matrix.det_submatrix_equiv_self σ₀.symm
        (Matrix.of fun t t' : T => Datum2 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)), ← hB, ← Matrix.det_mul]
      unfold frameLogJacobian4
      congr 1
      ext m i
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [hchain i (y f m) (hAlg (.inr (f, m))), Finset.sum_div, ← σ₀.symm.sum_comp]
      refine Finset.sum_congr rfl fun i' _ => ?_
      ring
    have hProdInvOne : (∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹ = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hc0 j)
    have key : frameLogJacobian4 Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * ((∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => Datum2 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
      rw [hDetEq]
      calc _ = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
            (((∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹) *
              (Matrix.of fun t t' : T => Datum2 (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
            rw [hProdInvOne]; ring
        _ = _ := by ring
    rw [← hMatrixEq, ← hAlgMapEq] at key
    exact key

end ArithmeticResults.LogCotangent2.DeriveLogDerivativeHeightBound.Frames2
