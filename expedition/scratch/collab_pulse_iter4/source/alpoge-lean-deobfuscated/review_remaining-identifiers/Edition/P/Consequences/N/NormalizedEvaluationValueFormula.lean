/- Reading edition
Builds a basis from an invertible matrix, computes its coordinates via the inverse, and
shows residue values of normalized evaluations equal coordinates of residue values in that
basis.
-/

module
public import P.Consequences.L.LocalBoundsPipelineStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

section InverseEvaluationSpecialization
variable {F L : Type} [Field F] [Field L]

private lemma val_coe (z : RationalPoint2 L F) (a : z.A) : z.val (a : L) = z.φ a := by
  simp [RationalPoint2.val]

private lemma val_dotProduct (z : RationalPoint2 L F) {ι : Type} [Fintype ι] (f g : ι → L)
    (hf : ∀ b, f b ∈ z.A) (hg : ∀ b, g b ∈ z.A) :
    (∑ b, f b * g b) ∈ z.A ∧ z.val (∑ b, f b * g b) = ∑ b, z.val (f b) * z.val (g b) := by
  have h : ∑ b, f b * g b = ((∑ b, (⟨f b, hf b⟩ : z.A) * ⟨g b, hg b⟩ : z.A) : L) := by
    simp
  rw [h, val_coe, map_sum]
  refine ⟨SetLike.coe_mem _, Finset.sum_congr rfl fun b _ => ?_⟩
  rw [map_mul, ← val_coe z, ← val_coe z]

private lemma inv_entry_mem_and_val (z : RationalPoint2 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A)
    {ι : Type} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι L) (hV : ∀ a b, V a b ∈ z.A)
    (hDetNe60 : (V.map z.val).det ≠ 0) (a b : ι) :
    V⁻¹ a b ∈ z.A ∧ z.val (V⁻¹ a b) = (V.map z.val)⁻¹ a b := by
  let matrixA : Matrix ι ι z.A := Matrix.of fun a b => ⟨V a b, hV a b⟩
  have hVs : V = matrixA.map (fun a : z.A => (a : L)) := by ext; rfl
  have hW : V.map z.val = matrixA.map z.φ := by
    ext c e
    exact val_coe z ⟨V c e, hV c e⟩
  have hMapDet : (matrixA.map z.φ).det = z.φ matrixA.det := (RingHom.map_det z.φ matrixA).symm
  have hMapAdjugate2 : (matrixA.map z.φ).adjugate = matrixA.adjugate.map z.φ :=
    (RingHom.map_adjugate z.φ matrixA).symm
  have hVDet : V.det = (matrixA.det : L) := by
    rw [hVs]
    exact (RingHom.map_det z.A.subtype matrixA).symm
  have hVAdjugate : V.adjugate = matrixA.adjugate.map (fun a : z.A => (a : L)) := by
    rw [hVs]
    exact (RingHom.map_adjugate z.A.subtype matrixA).symm
  have hd : z.φ matrixA.det ≠ 0 := by rwa [hW, hMapDet] at hDetNe60
  have hDetNe : (matrixA.det : L) ≠ 0 := fun h =>
    hd (by rw [show matrixA.det = 0 from Subtype.ext h, map_zero])
  have hmem : (matrixA.det : L)⁻¹ ∈ z.A := hinv _ matrixA.det.2 (by rwa [val_coe])
  let e : z.A := ⟨(matrixA.det : L)⁻¹, hmem⟩
  have he : z.φ e = (z.φ matrixA.det)⁻¹ := by
    have h1 : e * matrixA.det = 1 := Subtype.ext (by simp [e, hDetNe])
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, h1, map_one])
  have hentry : V⁻¹ a b = ((e * matrixA.adjugate a b : z.A) : L) := by
    rw [Matrix.inv_def, Matrix.smul_apply, hVDet, hVAdjugate, Matrix.map_apply, smul_eq_mul,
      Ring.inverse_eq_inv']
    rfl
  refine ⟨hentry ▸ SetLike.coe_mem _, ?_⟩
  rw [hentry, val_coe, map_mul, he, hW, Matrix.inv_def, hMapDet, hMapAdjugate2, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']

private def basisOfMatrix {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) : Basis ι F (ι → F) :=
  Basis.ofEquivFun (LinearEquiv.ofLinearMap (Matrix.toLin' W⁻¹) (Matrix.toLin' W)
    (by
      rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hW),
        Matrix.toLin'_one]))

private lemma basisOfMatrix_apply {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (b : ι) : basisOfMatrix W hW b = fun a => W a b := by
  ext a
  simp [basisOfMatrix, Basis.coe_ofEquivFun, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply]

private lemma basisOfMatrix_repr {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι F)
    (hW : W.det ≠ 0) (u : ι → F) (a : ι) :
    (basisOfMatrix W hW).repr u a = ∑ b, W⁻¹ a b * u b := by
  simp [basisOfMatrix, Basis.ofEquivFun_repr_apply, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct]

end InverseEvaluationSpecialization

theorem normalized_eval_value_formula : InverseEvaluationSpecialization := by
  intro _ F K _ _ _ _ 𝓑 y H q M _ _ P j x z hx hz hDetNe60
  classical
  set W : Matrix 𝓑.Index2 𝓑.Index2 F := Matrix.of fun b c => residueValue (x (j c)) (𝓑.s b)
  let V : Matrix 𝓑.Index2 𝓑.Index2 P.L := Matrix.of fun b c => coordinateValue P (.inr (j c)) b
  have hs : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem ((hx i).2.2 _ (Or.inl rfl)).1 _)
      ((hx i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have hEntryMem : ∀ i b,
      coordinateValue P (.inr i) b ∈ z.A ∧ z.val (coordinateValue P (.inr i) b) = residueValue (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) (𝓑.s b) (hs i b)
  have hVW : V.map z.val = W := by
    ext b c
    exact (hEntryMem _ _).2
  have hinv := inv_entry_mem_and_val z hz.inv V (fun b c => (hEntryMem _ _).1) (by rwa [hVW])
  rw [hVW] at hinv
  refine ⟨basisOfMatrix W hDetNe60, fun b => basisOfMatrix_apply W hDetNe60 b, fun a b => ?_,
    fun a i => ?_⟩
  · refine ⟨(hinv a b).1, ?_⟩
    rw [basisOfMatrix_repr]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (hinv a b).2
  · have h := val_dotProduct z (fun b => inverseEvaluationEntry P j a b) (fun b => coordinateValue P (.inr i) b)
      (fun b => (hinv a b).1) (fun b => (hEntryMem i b).1)
    refine ⟨h.1, ?_⟩
    rw [normalizedEvaluation, h.2, basisOfMatrix_repr]
    exact Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) (hinv a b).2 (hEntryMem i b).2

end ArithmeticResults.Curves2
