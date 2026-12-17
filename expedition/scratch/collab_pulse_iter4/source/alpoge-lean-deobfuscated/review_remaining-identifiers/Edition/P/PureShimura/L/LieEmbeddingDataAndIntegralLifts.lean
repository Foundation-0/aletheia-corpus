/- Reading edition
Develops embeddings of Lie-algebra data via rational matrices, proving composition,
invariance, adjoint antisymmetry and nondegeneracy facts, and lifts congruence-group
elements preserving a lattice to integral automorphisms.
-/

import P.PureShimura.P.PositiveInvolutionLatticeEstimates
import P.PureShimura.L.LieRepresentationLiftLemmas
import P.PureShimura.C.CongruenceClassCountingBounds
import P.PureShimura.P.PadicNormAndIntegralityLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.CommutantLifting
open Matrix Finset NormedSpace PureShimura2.L
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum FrameworkConditions Pair hasBoundedDenominator AdmissibleExtension ExponentVector)
open SubdataAndModularForms (queryKey neatCompatibleMonoid GaussianFiltrationData FixedLocusEmbedding hMem8 complexRho Intertwining2 DualityCondition)
open SubdataAndModularForms.A ModularFunctionBounds ModularFunctionBounds.GaloisTransferData
open ModularFunctionBounds.SubmoduleModel hiding M
variable {D H H' H₁ : Datum2} {m : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a f : SquareMatrix m ℚ} {z G : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c : Vec2 D.n ℝ} {c' : Vec2 H.n ℝ} {l : SquareMatrix D.n ℚ}
theorem modularAction {R : Type} [CommRing R] {i j k k' : ℕ} {A : Matrix (Fin i) (Fin k) R} {B : Matrix (Fin k) (Fin j) R}
    {A' : Matrix (Fin i) (Fin k') R} {B' : Matrix (Fin k') (Fin j) R} (h : A * B = A' * B') (v : Vec2 j R) :
    A *ᵥ B *ᵥ v = A' *ᵥ B' *ᵥ v := by rw [mulVec_mulVec, h, mulVec_mulVec]
theorem mem_of_forall_integral_mem {n : ℕ} {W : Submodule ℝ (Vec2 n ℝ)} (h : ∀ x, countable_algebraicClosure_rat x ∈ W) (v : Vec2 n ℝ) : v ∈ W := realSpan_le_iff.2 (fun x _ => h x) mem_realSpan_top
theorem eq_zero_of_rat_duals_vanish {n : ℕ} {v : Vec2 n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = 0) : v = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => congrFun (h f) i
variable (ρ) in
def rhoRat : Vec2 D.n ℚ →ₗ[ℚ] SquareMatrix m ℚ := Fintype.linearCombination ℚ ρ
theorem up_rho (x : Vec2 D.n ℚ) : up ℝ (rhoRat ρ x) = rhoLinear ρ (countable_algebraicClosure_rat x) := realSquareMatrix_sum_smul x
theorem map_rhoLinear (f : ℝ →ₗ[ℚ] ℚ) (v : Vec2 D.n ℝ) : (rhoLinear ρ v).map f = rhoRat ρ (f ∘ v) := Matrix.ext fun i j => by
  simp [rhoLinear, rhoRat, Fintype.linearCombination_apply, Matrix.sum_apply, realSquareMatrix, mul_comm (v _), ← Rat.smul_def, mul_comm (ρ _ _ _)]
variable (ρ a φ) in
def generators6 : Set (SquareMatrix m ℚ) := insert a (Set.range fun i => rhoRat ρ (φ *ᵥ Pi.single i 1))
theorem hControl5 {Z : Type} [CommRing Z] [Algebra ℚ Z] (x : Vec2 H.n Z) :
    ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) = ∑ i, x i • up Z (rhoRat ρ (φ *ᵥ Pi.single i 1)) := by
  simp only [rhoRat, Fintype.linearCombination_apply, mulVec_single_one, map_sum, map_smul, smul_sum, mulVec, dotProduct, sum_smul,
    mul_comm _ (x _), mul_smul, map_apply, algebraMap_smul]
  exact sum_comm
theorem sum_mem_of_generators_mem {Z : Type} [CommRing Z] [Algebra ℚ Z] {W : Submodule Z (SquareMatrix m Z)} (h : ∀ x, up Z (rhoRat ρ (φ *ᵥ Pi.single x 1)) ∈ W)
    (x : Vec2 H.n Z) : ∑ j, (φ.map (algebraMap ℚ Z) *ᵥ x) j • up Z (ρ j) ∈ W := hControl5 x ▸ sum_mem fun i _ => W.smul_mem _ (h i)
structure Embedding4 (H D : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : Vec2 D.n ℝ) : Prop where
  s : isIrreducibleDatum H
  inj : Function.Injective (realMatrix φ).mulVec
  hom : ∀ x v, ad D.L ℝ (realMatrix φ *ᵥ x) *ᵥ realMatrix φ *ᵥ v = realMatrix φ *ᵥ ad H.L ℝ x *ᵥ v
  matrixCentralizer : ∀ v, ad D.L ℝ c *ᵥ realMatrix φ *ᵥ v = 0
  lieCenter : (∀ ω ∈ boundedIntegralGeneratorData D, ∃ ω' ∈ boundedIntegralGeneratorData H, ω * φ = φ * ω') ∧ ∀ ω' ∈ boundedIntegralGeneratorData H, ∃ ω ∈ boundedIntegralGeneratorData D, ω * φ = φ * ω'
theorem toEmbedding5 (s : FixedLocusEmbedding D l H φ c) : Embedding4 H D φ c := ⟨s.hom.1, (injective_iff_map_eq_zero (realMatrix φ).mulVecLin).2 fun v k => eq_zero_of_rat_duals_vanish fun f =>
    (LinearMap.ker_eq_bot'.1 (show LinearMap.ker φ.mulVecLin = ⊥ from Submodule.finrank_eq_zero.1 (by
      have := φ.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = H.n from s.hom.2.1] at this
      omega))) _ ((functional_comp_realMatrix_mulVec f φ v).symm.trans ((congrArg (f ∘ ·) k).trans (funext fun _ => map_zero f))),
  fun x v => mem_of_forall_integral_mem (W := LinearMap.eqLocus ((mulVecBilin ℝ ℝ).flip (realMatrix φ *ᵥ v) ∘ₗ adLinear D.L ℝ ∘ₗ (realMatrix φ).mulVecLin)
    ((realMatrix φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v ∘ₗ adLinear H.L ℝ)) (fun x => modularAction (show ad D.L ℝ (realMatrix φ *ᵥ countable_algebraicClosure_rat x) * realMatrix φ = realMatrix φ * ad H.L ℝ (countable_algebraicClosure_rat x) by
      rw [realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, ← (s.hom.2.2 x).1, ratMatrixToReal_mul]) v) x,
  mem_of_forall_integral_mem (W := LinearMap.ker ((ad D.L ℝ c).mulVecLin ∘ₗ (realMatrix φ).mulVecLin)) fun x => (congrArg _ (realMatrix_mulVec_cast φ x)).trans (s.hom.2.2 x).2, s.lieCenter⟩
theorem embedding_data_refl (s : isIrreducibleDatum D) : Embedding4 D D 1 0 := ⟨s, fun _ _ => by simp [realMatrix_one], by simp [realMatrix_one], by simp [ad_zero],
  fun ω k => ⟨ω, k, by simp⟩, fun ω k => ⟨ω, k, by simp⟩⟩
theorem Embedding4.comp (u : Embedding4 H D φ c) (v : Embedding4 H' H φ' c') : Embedding4 H' D (φ * φ') (realMatrix φ *ᵥ c' + c) :=
  ⟨v.s, fun _ _ k => v.inj (u.inj (by simpa only [ratMatrixToReal_mul, mulVec_mulVec] using k)),
    fun _ _ => by simp only [ratMatrixToReal_mul, ← mulVec_mulVec, u.hom, v.hom],
    fun _ => by simp only [ratMatrixToReal_mul, ← mulVec_mulVec, ad_add, add_mulVec, u.hom, u.matrixCentralizer, v.matrixCentralizer, mulVec_zero, add_zero],
    fun ω k => (u.lieCenter.1 ω k).elim fun ω' k => (v.lieCenter.1 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, k.2, Matrix.mul_assoc, r.2, Matrix.mul_assoc]⟩,
    fun ω k => (v.lieCenter.2 ω k).elim fun ω' k => (u.lieCenter.2 ω' k.1).imp fun _ r => ⟨r.1, by
      rw [← Matrix.mul_assoc, r.2, Matrix.mul_assoc, k.2, Matrix.mul_assoc]⟩⟩
open scoped Matrix.Norms.Operator in
theorem Embedding4.exp (u : Embedding4 H D φ c) (x : Vec2 H.n ℝ) : exp (ad D.L ℝ (realMatrix φ *ᵥ x)) * realMatrix φ = realMatrix φ * exp (ad H.L ℝ x) := by
  have k : ∀ i, ad D.L ℝ (realMatrix φ *ᵥ x) ^ i * realMatrix φ = realMatrix φ * ad H.L ℝ x ^ i := fun i => mulVec_injective (funext fun v => by
    induction i with
    | zero => simp
    | succ i k => simp only [pow_succ', ← mulVec_mulVec] at k ⊢; rw [k, u.hom])
  refine mulVec_injective (funext fun v => ?_)
  have s := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad D.L ℝ (realMatrix φ *ᵥ x))).mapL (LinearMap.toContinuousLinearMap ((mulVecBilin ℝ ℝ).flip (realMatrix φ *ᵥ v)))
  have s' := (exp_series_hasSum_exp' (𝕂 := ℝ) (ad H.L ℝ x)).mapL (LinearMap.toContinuousLinearMap ((realMatrix φ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip v))
  simp only [map_smul] at s s'
  simpa only [← mulVec_mulVec] using! s.unique (s'.congr_fun fun i => congrArg _ (modularAction (k i) v))
theorem invariant_zero_or_functional_zero (s : isIrreducibleDatum H) {W : Set (Vec2 H.n ℝ)} (i : ∀ x, ∀ v ∈ W, ad H.L ℝ x *ᵥ v ∈ W) {N : Type} [AddCommGroup N] [Module ℚ N]
    (δ : Vec2 H.n ℚ →ₗ[ℚ] N) (h : ∀ v ∈ W, ∀ f : ℝ →ₗ[ℚ] ℚ, δ (f ∘ v) = 0) : (∀ v ∈ W, v = 0) ∨ ∀ x, δ x = 0 := by
  refine (s.2 (Submodule.span ℚ {x | ∃ v ∈ W, ∃ f : ℝ →ₗ[ℚ] ℚ, f ∘ v = x}) fun x y r => Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
    (ad H.L ℚ x).mulVecLin _)).2 ?_ r)).imp (fun k v p => eq_zero_of_rat_duals_vanish fun f => k.le (Submodule.subset_span ⟨v, p, f, rfl⟩))
    fun k x => (Submodule.span_le (p := LinearMap.ker δ)).2 ?_ (k.ge (Submodule.mem_top (x := x)))
  · rintro _ ⟨v, p, f, rfl⟩
    exact Submodule.subset_span ⟨_, i (countable_algebraicClosure_rat x) v p, f, by rw [ad_rat_cast_real, functional_comp_realMatrix_mulVec]; rfl⟩
  rintro _ ⟨v, p, f, rfl⟩
  exact h v p f
theorem left_mul_eq_self (s : FixedLocusEmbedding D l H φ c) : l * φ = φ := by
  have k : ∀ x, ∀ v ∈ scaleFactor5.SpanProjection.fourPermutations H, realMatrix (l * φ - φ) *ᵥ ad H.L ℝ x *ᵥ v = 0 := fun x => (Submodule.span_le (p := LinearMap.ker
    ((realMatrix (l * φ - φ)).mulVecLin ∘ₗ (ad H.L ℝ x).mulVecLin))).2 fun y p => (scaleFactor5.SpanProjection.hxBound3 _ y (realMatrix (l * φ - φ)).mulVecLin).unique
      ((hasDerivAt_const _ (c - realMatrix l *ᵥ c)).congr_of_eventuallyEq (.of_forall fun r => by
        have : realMatrix l *ᵥ (realMatrix φ *ᵥ _ + c) = realMatrix φ *ᵥ _ + c := (s.commutant_bound_of_pow_sub.subset ⟨_, (isAut_of_mem_component (exp_ad_mem_component (r • x))).2 y p, rfl⟩).2
        rw [ad_smul, mulVec_add] at this
        simp only [mulVecLin_apply, show realMatrix (l * φ - φ) = realMatrix l * realMatrix φ - realMatrix φ from ratMatrixToReal_mul l φ ▸ Matrix.ext fun _ _ => Rat.cast_sub _ _,
          sub_mulVec, ← mulVec_mulVec]
        linear_combination this))
  refine (invariant_zero_or_functional_zero s.hom.1 (W := {v ∈ scaleFactor5.SpanProjection.fourPermutations H | realMatrix (l * φ - φ) *ᵥ v = 0}) (fun x v p => ⟨scaleFactor5.SpanProjection.ideal_bounded x p.1, k x v p.1⟩)
    (l * φ - φ).mulVecLin fun v p f => (functional_comp_realMatrix_mulVec f _ v).symm.trans ((congrArg (f ∘ ·) p.2).trans (funext fun _ => map_zero f))).elim
    (fun h => (s.hom.1.1 (eq_zero_of_ad_eq_zero H.mem (mulVec_injective (funext fun x => ?_)))).elim) fun h =>
      sub_eq_zero.1 (mulVec_injective (funext fun x => (h x).trans (zero_mulVec x).symm))
  have := Submodule.subset_span (R := ℝ) (scaleFactor5.SpanProjection.basePoint_mem (D := H))
  rw [ad_mul_vec_antisymm, h _ ⟨scaleFactor5.SpanProjection.ideal_bounded x this, k x _ this⟩, neg_zero, zero_mulVec]
theorem mem_of_commuting_rational {v : Vec2 D.n ℝ} {S : Set (SquareMatrix m ℚ)} (h : ∀ s ∈ S, Commute (up ℝ s) (rhoLinear ρ v)) {W : Submodule ℝ (Vec2 D.n ℝ)}
    (k : ∀ x, (∀ s ∈ S, Commute s (rhoRat ρ x)) → countable_algebraicClosure_rat x ∈ W) : v ∈ W :=
  (realSpan_le_iff (U := (Subalgebra.centralizer ℚ S).toSubmodule.comap (rhoRat ρ))).2 k (mem_real_span_iff_rho_add_central.2 fun f s p => map_rhoLinear f v ▸
    (map_up_mul f s _).1.symm.trans ((congrArg (Matrix.map · f) (h s p)).trans (map_up_mul f s _).2))

variable (p : Pair D m ρ ψ a z t e)
include p
theorem exists_poincare_approximants : centralizerSet ψ := ⟨p.cm.1, p.cm.2.1⟩
theorem adjoint_a_eq_neg : degree4 ψ a = -a := (exists_poincare_approximants p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.1).trans (mul_neg _ _).symm)
theorem adjoint_rhoLinear_eq_neg (v : Vec2 D.n ℝ) : degree4 ψ (rhoLinear ρ v) = -rhoLinear ρ v := (exists_poincare_approximants p).iff.2 ((transpose_mul_eq_neg2 p v).trans (mul_neg _ _).symm)
theorem adjoint_rational_eq_neg (v : Vec2 D.n ℚ) : degree4 ψ (rhoRat ρ v) = -rhoRat ρ v := up_injective5 (K := ℝ) (by rw [← adjoint_up_comm, map_neg, up_rho, adjoint_rhoLinear_eq_neg p])
theorem monoElt (x y : Vec2 D.n ℝ) : rhoLinear ρ (ad D.L ℝ x *ᵥ y) = rhoLinear ρ x * rhoLinear ρ y - rhoLinear ρ y * rhoLinear ρ x := productMultiplicity_ad p x y
theorem hOrderAux {y : Vec2 D.n ℝ} (k : IsPositiveDefiniteAt ρ ψ z y) : productCoeff ψ (doubledPeriodMatrix ρ z y) := fun x u => trace_nonneg2 k (by
  have : degree4 ψ (doubledPeriodMatrix ρ z y) = -doubledPeriodMatrix ρ z y := by
    rw [doubledPeriodMatrix, map_add, map_smul, rho_linear_apply, adjoint_rhoLinear_eq_neg p, (exists_poincare_approximants p).iff.2 ((eq_neg_of_add_eq_zero_left p.cm.2.2.2.2.1).trans (mul_neg _ _).symm),
      neg_add, smul_neg]
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) ((exists_poincare_approximants p).iff.1 rfl)).trans ((mul_assoc _ _ _).trans ((congrArg _
    (((exists_poincare_approximants p).stabilizer_proj_eq_of_cond_indep this u).smul_left (Real.pi / 2)).exp_left.symm).trans (mul_assoc _ _ _).symm))))
theorem alpha_vanishes_on_grade_two : ∃ ω ∈ boundedIntegralGeneratorData D, (∀ v, rhoLinear ρ (realMatrix ω *ᵥ v) = up ℝ a * up ℝ a * rhoLinear ρ v) ∧ boundedIntegralGeneratorData D ⊆ Algebra.adjoin ℚ {ω} :=
  p.cm.2.2.2.2.2.2.imp fun ω k => ⟨k.1, LinearMap.congr_fun (f := rhoLinear ρ ∘ₗ (realMatrix ω).mulVecLin) (g := LinearMap.mulLeft ℝ _ ∘ₗ rhoLinear ρ)
    ((Pi.basisFun ℝ _).ext fun i => by
      have := (realSquareMatrix_sum_smul fun j => ω j i).symm.trans (congrArg realSquareMatrix (k.2.1 i))
      simp only [realSquareMatrix_eq_cast, map_mul] at this
      simpa [← rho_linear_apply, productMultiplicity_single, ← mul_assoc] using! this), k.2.2⟩
variable (u : Embedding4 H D φ c)
include u
theorem mem_of_tower_generators {ι : Matrix (Fin H.n) (Fin H₁.n) ℚ} {N X : ℕ} (b : AdmissibleExtension H₁ H ι N X) {W : Submodule ℝ (SquareMatrix m ℝ)}
    (k : ∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) (h : ∀ x, rhoLinear ρ (realMatrix φ *ᵥ realMatrix ι *ᵥ countable_algebraicClosure_rat x) ∈ W) (v : Vec2 H.n ℝ) : rhoLinear ρ (realMatrix φ *ᵥ v) ∈ W := by
  obtain ⟨ω₁, -, hOmegaMem11, hOmegaSpec⟩ := alpha_vanishes_on_grade_two p
  have s : ∀ ω ∈ Algebra.adjoin ℚ {ω₁}, ∀ v, rhoLinear ρ v ∈ W → rhoLinear ρ (up ℝ ω *ᵥ v) ∈ W := fun ω r => by
    induction r using Algebra.adjoin_induction with
    | mem _ r => exact fun v w => r ▸ (hOmegaMem11 v).symm ▸ k _ w
    | algebraMap r =>
      intro v w
      simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec, Rat.cast_smul_eq_qsmul] using W.smul_mem (r : ℝ) w
    | add _ _ _ _ r s => exact fun v w => by simpa only [map_add, add_mulVec] using add_mem (r v w) (s v w)
    | mul _ _ _ _ r s => exact fun v w => by simpa only [map_mul, mulVec_mulVec] using r _ (s v w)
  refine mem_of_forall_integral_mem (W := W.comap (rhoLinear ρ ∘ₗ (realMatrix φ).mulVecLin)) (fun x => show rhoLinear ρ (realMatrix φ *ᵥ countable_algebraicClosure_rat x) ∈ W from realMatrix_mulVec_cast φ x ▸ up_rho (ρ := ρ) _ ▸
    gen b (P := (W.restrictScalars ℚ).comap ((up ℝ).toLinearMap ∘ₗ rhoRat ρ ∘ₗ φ.mulVecLin)) (fun ω r y => ?_) x) v
  obtain ⟨ω', r', w⟩ := u.lieCenter.2 ω r
  show up ℝ (rhoRat ρ (φ *ᵥ _)) ∈ W
  rw [← modularAction w, up_rho, ← realMatrix_mulVec_cast, ← realMatrix_mulVec_cast, ← realMatrix_mulVec_cast]
  exact s _ (hOmegaSpec r') _ (h y)
theorem pieceRange : ∀ y ∈ LinearMap.range (rhoLinear ρ ∘ₗ (realMatrix φ).mulVecLin), up ℝ a * up ℝ a * y ∈ LinearMap.range (rhoLinear ρ ∘ₗ (realMatrix φ).mulVecLin) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨ω, o, hOmegaMem11, -⟩ := alpha_vanishes_on_grade_two p
  obtain ⟨ω', -, w⟩ := u.lieCenter.1 ω o
  exact ⟨realMatrix ω' *ᵥ v, (congrArg _ (modularAction (by rw [← ratMatrixToReal_mul, ← w, ratMatrixToReal_mul]) v)).trans (hOmegaMem11 _)⟩
theorem commute_offset_image (v : Vec2 H.n ℝ) : Commute (rhoLinear ρ c) (rhoLinear ρ (realMatrix φ *ᵥ v)) := sub_eq_zero.1 ((monoElt p _ _).symm.trans (by rw [u.matrixCentralizer, map_zero]))
theorem injective_of_mul_ne_zero (k : ∀ v, Commute (up ℝ f) (rhoLinear ρ (realMatrix φ *ᵥ v))) {x : Vec2 H.n ℚ} (h : rhoLinear ρ (realMatrix φ *ᵥ countable_algebraicClosure_rat x) * up ℝ f ≠ 0) :
    ∀ v, rhoLinear ρ (realMatrix φ *ᵥ v) * up ℝ f = 0 → v = 0 :=
  (invariant_zero_or_functional_zero u.s (W := {v | rhoLinear ρ (realMatrix φ *ᵥ v) * up ℝ f = 0}) (fun x v (r : _ = _) => show _ = _ by
    rw [← u.hom, monoElt p, sub_mul, mul_assoc, r, mul_assoc, ← (k x).eq, ← mul_assoc _ (up ℝ f), r, mul_zero, zero_mul, sub_zero])
    (LinearMap.mulRight ℚ f ∘ₗ rhoRat ρ ∘ₗ φ.mulVecLin) fun v (r : _ = _) g => show rhoRat ρ (φ *ᵥ _) * f = 0 by
      rw [← functional_comp_realMatrix_mulVec, ← map_rhoLinear, ← (map_up_mul g f _).2, r, Matrix.map_zero _ (map_zero g)]).resolve_right fun r => h (by
    rw [realMatrix_mulVec_cast, ← up_rho, ← map_mul]; exact (congrArg _ (r x)).trans (map_zero _))
theorem exists_lift_of_framework : ∀ β ∈ FrameworkConditions H, ∃ h ∈ FrameworkConditions D, ∃ A, Lift ρ ψ a h A ∧ h * realMatrix φ = realMatrix φ * β ∧
    ∀ y, (∀ v, Commute y (rhoLinear ρ (realMatrix φ *ᵥ v))) → Commute y A := by
  suffices k : ∀ P : SquareMatrix H.n ℝ → Prop, P 1 → (∀ g x, P g → P (exp (ad H.L ℝ x) * g)) → ∀ β ∈ FrameworkConditions H, P β from
    k _ ⟨1, one_mem_component, 1, one7, by simp, fun _ _ => .one_right _⟩ fun g x ⟨h, r, A, r1, r2, hRight⟩ => ⟨_, mul_mem_component (exp_ad_mem_component _) r, _, mul24 (lift_exp_ad p (realMatrix φ *ᵥ x)) r1, by
    rw [Matrix.mul_assoc, r2, ← Matrix.mul_assoc, u.exp, Matrix.mul_assoc], fun y s => (s x).exp_right.mul_right (hRight y s)⟩
  exact fun P o k => induction_of_connected isPreconnected_connectedComponentIn subset_rfl one_mem_component Filter.univ_mem (fun g _ x _ _ => ⟨k g x, fun r => by
    simpa only [← mul_assoc, ad_neg, mul_eq_one_comm.1 (L.exp_mul_exp_neg (ad H.L ℝ x)), one_mul] using k _ (-x) r⟩) o
theorem nondegenerate_adjoin_generators {y : Vec2 H.n ℝ} (hy : realMatrix φ *ᵥ y + c ∈ D.X) (k : IsPositiveDefiniteAt ρ ψ z (realMatrix φ *ᵥ y + c)) :
    Nondegenerate3 (Algebra.adjoin ℚ (generators6 ρ a φ)).toSubmodule := trace_nondegenerate_of_posDef_adjoint k (by
  rintro _ (rfl | ⟨i, rfl⟩)
  · refine ⟨_, neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩), (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (transpose_mul_form_neg p)).trans ?_)⟩
    simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(realSquareMatrix ψ * w)) (commute_copyTailWeight p (Commute.refl _) (commute_productMultiplicity_a p _).symm).eq
  refine ⟨-rhoLinear ρ (realMatrix φ *ᵥ twistMatrix H.L y *ᵥ countable_algebraicClosure_rat (Pi.single i 1)), neg_mem (sum_mem_of_generators_mem (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℝ (up ℝ '' generators6 ρ a φ)).toSubmodule)
    (fun j => Algebra.subset_adjoin ⟨_, .inr ⟨j, rfl⟩, rfl⟩) _), ?_⟩
  have := productMultiplicity_mul_copyTailWeight p hy (realMatrix φ *ᵥ countable_algebraicClosure_rat (Pi.single i 1))
  simp only [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, ad_add, u.hom, u.matrixCentralizer, add_zero] at this
  simp only [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, up_rho, ← realMatrix_mulVec_cast]
  refine (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (transpose_mul_eq_neg2 p _)).trans ?_)
  simpa only [neg_mul, mul_neg, mul_assoc] using! congrArg (fun w => -(realSquareMatrix ψ * w)) this)
omit u
variable (inj : Function.Injective (rhoLinear ρ)) {q : ℕ} (q0 : 0 < q) (dq : ∀ k, q • up ℝ (ρ k) ∈ Λ m) (hDetDvd : (killingMatrix2 D.L ℤ).det ∣ q)
include inj q0 dq hDetDvd
theorem exists_int_scaled {x : Vec2 D.n ℝ} (h : rhoLinear ρ x ∈ Λ m) : ∃ y : Vec2 D.n ℤ, ∀ i, (y i : ℝ) = q ^ 2 * x i := by
  obtain ⟨x, rfl⟩ : ∃ y, countable_algebraicClosure_rat y = x := by
    obtain ⟨g, k⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨y, r⟩ := (lam h).2.2.2
    exact ⟨g ∘ x, inj (by rw [← up_rho, ← map_rhoLinear, ← r]; exact congrArg _ (Matrix.ext fun _ _ => LinearMap.congr_fun k _))⟩
  let O : Subring (SquareMatrix D.n ℝ) := {
    carrier := {T | ∀ v, rhoLinear ρ v ∈ Λ m → rhoLinear ρ (T *ᵥ v) ∈ Λ m}
    mul_mem' := fun r s v w => by simpa only [mulVec_mulVec] using r _ (s v w)
    one_mem' := fun v w => (one_mulVec v).symm ▸ w
    add_mem' := fun r s v w => by simpa only [add_mulVec, map_add] using add_mem (r v w) (s v w)
    zero_mem' := fun v w => by simpa only [zero_mulVec, map_zero] using zero_mem _
    neg_mem' := fun r v w => by simpa only [neg_mulVec, map_neg] using neg_mem (r v w) }
  have b : ∀ k, rhoLinear ρ (q • Pi.single k 1) ∈ Λ m := fun k => by rw [map_nsmul, ← rho_linear_apply, productMultiplicity_single]; exact dq k
  have hAdMem : ∀ v, rhoLinear ρ v ∈ Λ m → ad D.L ℝ v ∈ O := fun v w y r => monoElt p v y ▸ sub_mem (mul_mem w r) (mul_mem r w)
  have fg : (subalgebraOfSubring O).toSubmodule.FG := Submodule.fg_of_fg_map_injective (LinearMap.pi fun k =>
    (rhoLinear ρ ∘ₗ (mulVecBilin ℝ ℝ).flip (q • Pi.single k 1)).restrictScalars ℤ) (fun T T' r => Matrix.ext fun i k => by
      simpa using congrFun (nsmul_injective q0 ((mulVec_smul T q _).symm.trans ((inj (congrFun r k)).trans (mulVec_smul T' q (Pi.single k 1))))) i) ((Submodule.fg_pi fun _ => Submodule.fg_range
        (Algebra.ofId ℤ ℝ).mapMatrix.toLinearMap).of_le (Submodule.map_le_iff_le_comap.2 fun T r k _ => r _ (b k)))
  choose w hw using fun k => PadicLevelBounds.AdelicCongruence.exists_int_eq_trace (A := ad D.L ℚ (q • Pi.single k 1) * ad D.L ℚ x) ((isIntegral_algHom_iff
    ((up ℝ).restrictScalars ℤ) up_injective5).1 (IsIntegral.of_mem_of_fg _ fg _ (by
      have := mul_mem (hAdMem _ (b k)) (hAdMem _ h)
      rwa [show q • Pi.single k 1 = countable_algebraicClosure_rat (q • Pi.single k 1) from funext fun l => by by_cases r : l = k <;> simp [countable_algebraicClosure_rat, r], ad_rat_cast_real, ad_rat_cast_real,
        ← ratMatrixToReal_mul] at this)))
  obtain ⟨s, hs⟩ := hDetDvd
  refine ⟨s • (killingMatrix2 D.L ℤ).adjugate *ᵥ w, fun i => ?_⟩
  have e1 : (Int.castRingHom ℚ) ∘ w = killingMatrix2 D.L ℚ *ᵥ (q • x) := funext fun k => (hw k).trans (by
    rw [← killing_eq_trace_ad_mul, smul_dotProduct, single_one_dotProduct, mulVec_smul]; rfl)
  have e2 := (Int.castRingHom ℚ).map_mulVec (killingMatrix2 D.L ℤ).adjugate w i
  rw [e1, mulVec_mulVec, show killingMatrix2 D.L ℚ = (killingMatrix2 D.L ℤ).map (Int.castRingHom ℚ) from rfl, ← Matrix.map_mul, adjugate_mul] at e2
  have hAdjugateCoord : (((killingMatrix2 D.L ℤ).adjugate *ᵥ w) i : ℚ) = (killingMatrix2 D.L ℤ).det * (q * x i) := e2.trans (by
    rw [smul_one_eq_diagonal, diagonal_map (map_zero _), mulVec_diagonal]; simp)
  have hQEqDetMul : (q : ℚ) = (killingMatrix2 D.L ℤ).det * s := by exact_mod_cast hs
  exact_mod_cast (show ((s * ((killingMatrix2 D.L ℤ).adjugate *ᵥ w) i : ℤ) : ℝ) = ((q ^ 2 * x i : ℚ) : ℝ) by
    rw [← Rat.cast_intCast]; congr 1; push_cast; rw [hAdjugateCoord, sq]; linear_combination -(q * x i) * hQEqDetMul).trans (by simp [countable_algebraicClosure_rat])
theorem exists_integral_lift_of_congruence (hScaleMem : ∀ x ∈ Λ m, q • degree4 ψ x ∈ Λ m) {N : ℕ} (hPos13 : 0 < N) {v : SquareMatrix m ℝ} (hWitness : v ∈ Λ m) (hGDef3 : G = 1 + (q ^ 4 * N) • v)
    (g1 : degree4 ψ G * G = 1) (h : ∀ x, G * rhoLinear ρ x * degree4 ψ G ∈ LinearMap.range (rhoLinear ρ)) :
    ∃ γ : IntGL D.n, sameValueAt N γ.1 1 ∧ harm D.L (hgZero2 ℝ γ) ∧ ∀ x, G * rhoLinear ρ x * degree4 ψ G = rhoLinear ρ (hgZero2 ℝ γ *ᵥ x) := by
  choose x hx using fun k => h (Pi.single k 1)
  have e1 : degree4 ψ G = 1 + (q ^ 3 * N) • q • degree4 ψ v := by rw [hGDef3, map_add, (exists_poincare_approximants p).one2, map_nsmul]; module
  have n0 : (q ^ 2 * N : ℝ) ≠ 0 := by positivity
  choose y hy using fun k => exists_int_scaled p inj q0 dq hDetDvd (x := (q ^ 2 * N : ℝ)⁻¹ • (x k - Pi.single k 1)) (by
    convert add_mem (nsmul_mem (mul_mem (mul_mem hWitness (dq k)) (e1 ▸ add_mem (one_mem _) (nsmul_mem (hScaleMem v hWitness) _) : degree4 ψ G ∈ Λ m)) q)
      (mul_mem (dq k) (hScaleMem v hWitness)) using 1
    rw [map_smul, inv_smul_eq_iff₀ n0, map_sub, hx, ← rho_linear_apply, productMultiplicity_single, congrArg (· * realSquareMatrix (ρ k) * degree4 ψ G) hGDef3, add_mul, add_mul, one_mul,
      congrArg (realSquareMatrix (ρ k) * ·) e1]
    simp only [mul_add, mul_one, smul_mul_assoc, mul_smul_comm, show realSquareMatrix (ρ k) = up ℝ (ρ k) from rfl]
    module)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : SquareMatrix D.n ℤ, Γ = 1 + of fun i k => N * y k i := ⟨_, rfl⟩
  have e2 : ∀ x, G * rhoLinear ρ x * degree4 ψ G = rhoLinear ρ (Γ.map Int.cast *ᵥ x) := LinearMap.congr_fun
    (f := LinearMap.mulLeftRight ℝ (G, degree4 ψ G) ∘ₗ rhoLinear ρ) (g := rhoLinear ρ ∘ₗ mulVecLin _) ((Pi.basisFun ℝ _).ext fun k => by
      simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.mulLeftRight_apply, ← hx, mulVecLin_apply, mulVec_single_one]
      refine congrArg _ (funext fun i => ?_)
      simp [hΓ, hy, one_apply, Pi.single_apply]
      field_simp
      ring)
  have hm : harm D.L (Γ.map (Int.cast : ℤ → ℝ)) := fun x => mulVec_injective (funext fun y => inj (by
    simp only [← mulVec_mulVec, monoElt p, ← e2, mul_sub, sub_mul, mul_assoc, ← mul_assoc _ G, g1, one_mul]))
  obtain ⟨w, hw⟩ := (mulVec_injective_iff_isUnit.1 fun x y r => inj (by
    simpa only [mul_assoc, ← mul_assoc _ G, g1, one_mul, mul_one] using
      congrArg (degree4 ψ G * · * G) ((e2 x).trans ((congrArg _ r).trans (e2 y).symm)))).exists_right_inv
  have d := congrArg det (hm.killingMatrix2 hw)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero D.mem), ← Int.cast_det] at d
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det Γ).2 (.of_mul_eq_one Γ.det (by exact_mod_cast d))
  exact ⟨γ, fun i j => ⟨y j i, by rw [hΓ, add_sub_cancel_left]; rfl⟩, hm, e2⟩

end PureShimura2.CommutantLifting
