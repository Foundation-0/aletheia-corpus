/- Reading edition
Builds a parameter-free rational tangent system from integer relations and a nonvanishing
point, verifying evaluation and Jacobian determinant identities so the initial stage
hypotheses hold with unit parameter height.
-/

import P.Arithmetic.P.PointBoundStageStatementsPart2

noncomputable section
namespace ArithmeticCore.PointBounds2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open MvPolynomial StatementData Height ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt IsTangentVectorAt height2)
variable {F : Type} [Field F]

private theorem bounded_rename_of_injective26 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem bounded_zero {σ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem evalParamsVars_rename_inr {γ ι : Type} (c : γ → F) (x : ι → F) (f : MvPolynomial ι ℤ) :
    ArithmeticCore.V.evaluationHom2 c x (rename Sum.inr f) = aeval x f := by
  rw [ArithmeticCore.V.evaluationHom2, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_inr, aeval_def, algebraMap_int_eq]

private theorem subst_rename_inr3 {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    subst c (rename Sum.inr f) = map (algebraMap ℤ F) f := by
  rw [subst, aeval_rename, Sum.elim_comp_inr]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X]

private theorem aeval_dependentJacobianDet_eq_det {γ σ : Type} {r : ℕ} (c : γ → F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (x : σ ⊕ Fin r → F) :
    aeval x (jacobian5 fun i => subst c (rename Sum.inr (ρ i))) =
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [jacobian5, AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, subst_rename_inr3, pderiv_map,
    aeval_map_algebraMap]

private theorem evalParamsVars_pderiv_inr_rename {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι) (f : MvPolynomial ι ℤ) :
    ArithmeticCore.V.evaluationHom2 c x (pderiv (Sum.inr l) (rename Sum.inr f)) = aeval x (pderiv l f) := by
  rw [pderiv_rename Sum.inr_injective, evalParamsVars_rename_inr]

private def initialRationalSystem (σ : Type) [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) : RationalPolynomialData σ r where
  γ := Empty
  c := Empty.elim
  s := card σ
  e := (Fintype.equivFin σ).symm.toEmbedding
  R := fun _ => 0
  ρ := fun i => rename Sum.inr (ρ i)

private theorem mem_initial_embedding_range {σ : Type} [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (i : σ) :
    i ∈ Finset.univ.map (initialRationalSystem σ ρ).e :=
  Finset.mem_map.2 ⟨Fintype.equivFin σ i, Finset.mem_univ _, (Fintype.equivFin σ).symm_apply_apply i⟩

theorem initial_system_exists : InitialTangentSystemExists := by
  intro F _ _ σ _ _ r g ρ x v hρ hx hStructure
  obtain ⟨hHouseZero, hJac, hDual, htan⟩ := hStructure
  have : IsEmpty (initialRationalSystem σ ρ).γ := inferInstanceAs (IsEmpty Empty)
  have tangent : ∀ s, IsTangentVectorAt (initialRationalSystem σ ρ) Empty.elim x (v s) := fun s i => by
    rw [← htan s i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    exact congrArg (v s l * ·) (evalParamsVars_pderiv_inr_rename _ x l (ρ i))
  refine ⟨initialRationalSystem σ ρ, Empty.elim, Matrix.of fun k => v ((initialRationalSystem σ ρ).e k),
    ⟨Fintype.card_eq_zero.trans_le (Nat.zero_le g), fun _ => bounded_zero g, fun i => bounded_rename_of_injective26 Sum.inr_injective (hρ i)⟩,
    ⟨hx, fun i => (evalParamsVars_rename_inr _ x (ρ i)).trans (hHouseZero i), ?_, ?_, hDual, tangent, ?_, ?_⟩,
    rfl, by simp only [height2, Fintype.sum_empty, add_zero], fun i => rfl⟩
  · exact (aeval_dependentJacobianDet_eq_det _ ρ x).trans_ne hJac
  · refine ⟨fun i hi => absurd (mem_initial_embedding_range ρ i) hi, fun w hw _ => funext fun l => hw l ?_⟩
    exact mem_initial_embedding_range ρ l
  · intro i j
    simp only [Matrix.of_apply, hDual, (initialRationalSystem σ ρ).e.injective.eq_iff]
  · exact fun k => ⟨tangent _, fun i hi => absurd (mem_initial_embedding_range ρ i) hi⟩

end ArithmeticCore.PointBounds2
