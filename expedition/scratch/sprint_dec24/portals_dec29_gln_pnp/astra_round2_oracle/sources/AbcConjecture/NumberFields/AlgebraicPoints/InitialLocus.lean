import AbcConjecture.NumberFields.AlgebraicPoints.FrameStatements

noncomputable section
namespace AbcNumberFields.Points
open AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open MvPolynomial AbcVojtaHyperbolicity Height AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open Fintype (card)
open AbcNumberFields.Relative (At TangentTo height)
variable {F : Type} [Field F]

private theorem bounded_rename {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem bounded_zero {σ : Type} (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem evalAt_rename_inr {γ ι : Type} (c : γ → F) (x : ι → F) (f : MvPolynomial ι ℤ) :
    AbcNumberFields.V.evalAt c x (rename Sum.inr f) = aeval x f := by
  rw [AbcNumberFields.V.evalAt, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_inr, aeval_def, algebraMap_int_eq]

private theorem subst_rename_inr {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    subst c (rename Sum.inr f) = map (algebraMap ℤ F) f := by
  rw [subst, aeval_rename, Sum.elim_comp_inr]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X]

private theorem aeval_jacobian_subst {γ σ : Type} {r : ℕ} (c : γ → F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (x : σ ⊕ Fin r → F) :
    aeval x (jacobian fun i => subst c (rename Sum.inr (ρ i))) =
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [jacobian, AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, subst_rename_inr, pderiv_map,
    aeval_map_algebraMap]

private theorem evalAt_pderiv_rename_inr {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι) (f : MvPolynomial ι ℤ) :
    AbcNumberFields.V.evalAt c x (pderiv (Sum.inr l) (rename Sum.inr f)) = aeval x (pderiv l f) := by
  rw [pderiv_rename Sum.inr_injective, evalAt_rename_inr]

private def torusLocus (σ : Type) [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) : Locus σ r where
  γ := Empty
  c := Empty.elim
  s := card σ
  e := (Fintype.equivFin σ).symm.toEmbedding
  R := fun _ => 0
  ρ := fun i => rename Sum.inr (ρ i)

private theorem mem_map_torus_e {σ : Type} [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (i : σ) :
    i ∈ Finset.univ.map (torusLocus σ ρ).e :=
  Finset.mem_map.2 ⟨Fintype.equivFin σ i, Finset.mem_univ _, (Fintype.equivFin σ).symm_apply_apply i⟩

theorem initialLocus : InitialLocus := by
  intro F _ _ σ _ _ r g ρ x v hρ hx hv
  obtain ⟨hzero, hjac, hdual, htan⟩ := hv
  have : IsEmpty (torusLocus σ ρ).γ := inferInstanceAs (IsEmpty Empty)
  have tangent : ∀ s, TangentTo (torusLocus σ ρ) Empty.elim x (v s) := fun s i => by
    rw [← htan s i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    exact congrArg (v s l * ·) (evalAt_pderiv_rename_inr _ x l (ρ i))
  refine ⟨torusLocus σ ρ, Empty.elim, Matrix.of fun k => v ((torusLocus σ ρ).e k),
    ⟨Fintype.card_eq_zero.trans_le (Nat.zero_le g), fun _ => bounded_zero g, fun i => bounded_rename Sum.inr_injective (hρ i)⟩,
    ⟨hx, fun i => (evalAt_rename_inr _ x (ρ i)).trans (hzero i), ?_, ?_, hdual, tangent, ?_, ?_⟩,
    rfl, by simp only [height, Fintype.sum_empty, add_zero], fun i => rfl⟩
  · exact (aeval_jacobian_subst _ ρ x).trans_ne hjac
  · refine ⟨fun i hi => absurd (mem_map_torus_e ρ i) hi, fun w hw _ => funext fun l => hw l ?_⟩
    exact mem_map_torus_e ρ l
  · intro i j
    simp only [Matrix.of_apply, hdual, (torusLocus σ ρ).e.injective.eq_iff]
  · exact fun k => ⟨tangent _, fun i hi => absurd (mem_map_torus_e ρ i) hi⟩

end AbcNumberFields.Points
