/- Reading edition
Expresses real vectors through rational coordinates relative to a chosen ℚ-basis of ℝ,
studies idealizers, centralizers and quotient adjoint determinants, and uses Killing
orthogonality to derive the bounded diagonal torsion statement.
-/

import Mathlib
import P.PureShimura.S.StructuralHypothesesForZilberPink
import P.PureShimura.S.StructureConstantAdjointAlgebra
import P.PureShimura.B.BasisSelectionForReductionBound

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix

section HeightEstimates8
variable {n : ℕ}

def realRatBasis : Module.Basis (Module.Free.ChooseBasisIndex ℚ ℝ) ℚ ℝ := Module.Free.chooseBasis ℚ ℝ

def ratCoord (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : Vec2 n ℝ) : Vec2 n ℚ := fun i => realRatBasis.repr (z i) k

theorem ratCoord_zero (k : Module.Free.ChooseBasisIndex ℚ ℝ) : ratCoord k (0 : Vec2 n ℝ) = 0 := by
  funext i; simp [ratCoord]

theorem ratCoord_neg (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : Vec2 n ℝ) : ratCoord k (-z) = -ratCoord k z := by
  funext i; simp [ratCoord]

theorem ratCoord_mulVec (k : Module.Free.ChooseBasisIndex ℚ ℝ) (M : SquareMatrix n ℚ) (z : Vec2 n ℝ) :
    ratCoord k (M.map (Rat.cast : ℚ → ℝ) *ᵥ z) = M *ᵥ ratCoord k z := by
  funext i
  simp only [ratCoord, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Rat.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem ratCoord_mem_of_mem_realSpan {U : RationalSubspace n} {z : Vec2 n ℝ} (hz : z ∈ project2 U) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    ratCoord k z ∈ U := by
  obtain ⟨m, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose u hu hcu using fun l => (g l).2
  have e : ratCoord k (∑ l, f l • (g l : Vec2 n ℝ)) = ∑ l, (realRatBasis.repr (f l) k) • u l := by
    funext i
    simp only [ratCoord, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hcu l]
    simp only [countable_algebraicClosure_rat]
    rw [show f l * ((u l i : ℚ) : ℝ) = (u l i) • f l by rw [Rat.smul_def, mul_comm], map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [e]
  exact U.sum_mem fun l _ => U.smul_mem _ (hu l)

theorem mem_realSpan_of_ratCoord {U : RationalSubspace n} {z : Vec2 n ℝ} (h : ∀ k, ratCoord k z ∈ U) : z ∈ project2 U := by
  classical
  let F := Finset.univ.biUnion fun i => (realRatBasis.repr (z i)).support
  have hz : z = ∑ k ∈ F, realRatBasis k • countable_algebraicClosure_rat (ratCoord k z) := by
    funext i
    have e := realRatBasis.linearCombination_repr (z i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (realRatBasis.repr (z i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (realRatBasis k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, countable_algebraicClosure_rat, ratCoord, smul_eq_mul, Rat.smul_def]
    ring
  rw [hz]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h k, rfl⟩)

theorem ad_cast_eq_map3 (L : LieLattice2 n) (a : Vec2 n ℚ) : ad L ℝ (countable_algebraicClosure_rat a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, countable_algebraicClosure_rat, Matrix.sum_apply]

theorem ratCoord_ad_mulVec (L : LieLattice2 n) (y : Vec2 n ℝ) (a : Vec2 n ℚ) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    ratCoord k (ad L ℝ y *ᵥ countable_algebraicClosure_rat a) = ad L ℚ (ratCoord k y) *ᵥ a := by
  rw [PureShimura2.L.ad_mul_vec_antisymm y (countable_algebraicClosure_rat a), ad_cast_eq_map3, ratCoord_neg, ratCoord_mulVec, ← PureShimura2.L.ad_mul_vec_antisymm (ratCoord k y) a]

theorem cast_ne_zero3 {e : Vec2 n ℚ} (h : e ≠ 0) : countable_algebraicClosure_rat e ≠ 0 := fun h0 => h (funext fun i => by
  have := congrFun h0 i; simpa [countable_algebraicClosure_rat] using this)

theorem cast_killing_pairing (L : LieLattice2 n) (e v : Vec2 n ℚ) :
    countable_algebraicClosure_rat e ⬝ᵥ killingMatrix2 L ℝ *ᵥ countable_algebraicClosure_rat v = ((e ⬝ᵥ killingMatrix2 L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [countable_algebraicClosure_rat, dotProduct, Matrix.mulVec, killingMatrix2]

theorem exists_integral_multiple8 (v : Vec2 n ℚ) : ∃ (d : ℕ) (a : Vec2 n ℤ), 0 < d ∧ matrixCentralizer a = (d : ℚ) • v := by
  classical
  refine ⟨∏ i, (v i).den, fun i => (((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num, ?_, ?_⟩
  · exact Finset.prod_pos fun i _ => (v i).den_pos
  · funext i
    have hd : (v i).den ∣ ∏ j, (v j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h0 : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).den_ne_zero
    show (((((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num : ℤ) : ℚ) = ((∏ j, (v j).den : ℕ) : ℚ) * v i
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd h0, ← Rat.mul_den_eq_num]
    field_simp

theorem exists_integral_basis_bound (V : RationalSubspace n) : ∃ B : ℕ, LinearGroup.SpannedByBounded V B := by
  classical
  let bV := Module.finBasis ℚ V
  choose d a hd ha using fun j => exists_integral_multiple8 ((bV j : V) : Vec2 n ℚ)
  let B : ℕ := (Finset.univ : Finset (Fin (Module.finrank ℚ V) × Fin n)).sup fun p => (a p.1 p.2).natAbs
  have hB : ∀ j i, |a j i| ≤ (B : ℤ) := fun j i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun p : Fin (Module.finrank ℚ V) × Fin n => (a p.1 p.2).natAbs)
      (Finset.mem_univ (j, i))
  refine ⟨B, fun w hw => ?_⟩
  have hmem : ∀ j, ((bV j : V) : Vec2 n ℚ) ∈
      Submodule.span ℚ {x ∈ V | ∃ a', x = matrixCentralizer a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} := by
    intro j
    have hcz : matrixCentralizer (a j) ∈ V := by rw [ha j]; exact V.smul_mem _ (bV j).2
    have hCentralizerMemSpan : matrixCentralizer (a j) ∈ Submodule.span ℚ {x ∈ V | ∃ a', x = matrixCentralizer a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} :=
      Submodule.subset_span ⟨hcz, a j, rfl, hB j⟩
    have e : ((bV j : V) : Vec2 n ℚ) = ((d j : ℚ))⁻¹ • matrixCentralizer (a j) := by
      rw [ha j, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (hd j).ne'), one_smul]
    rw [e]; exact Submodule.smul_mem _ _ hCentralizerMemSpan
  have hw' := congrArg Subtype.val (bV.sum_repr ⟨w, hw⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hw'
  rw [← hw']
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
end HeightEstimates8

section PeriodBounds3
variable (D : Datum2)

def idealizer (U : RationalSubspace D.n) : RationalSubspace D.n := ⨅ b ∈ U, U.comap (-(ad D.L ℚ b)).mulVecLin

theorem mem_idealizer {U : RationalSubspace D.n} {a : Vec2 D.n ℚ} : a ∈ idealizer D U ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U := by
  simp only [idealizer, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  exact forall₂_congr fun b _ => by rw [← PureShimura2.L.ad_mul_vec_antisymm a b]

theorem idealizer_sub {U : RationalSubspace D.n} (hU : D.Sub U) : D.Sub (idealizer D U) := by
  intro a ha a' ha'
  rw [mem_idealizer] at ha ha' ⊢
  intro b hb
  rw [PureShimura2.L.ad_bracket_eq_commutator, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact U.sub_mem (ha _ (ha' b hb)) (ha' _ (ha b hb))

theorem le_idealizer {U : RationalSubspace D.n} (hU : D.Sub U) : U ≤ idealizer D U := fun a ha =>
  (mem_idealizer D).2 fun b hb => hU a ha b hb

theorem mem_center_iff2 {U : RationalSubspace D.n} {c : Vec2 D.n ℚ} : c ∈ D.lieCenter U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ c = 0 := by
  simp [Datum2.lieCenter, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem center_le_idealizer (U : RationalSubspace D.n) : D.lieCenter U ≤ idealizer D U := fun c hc => (mem_idealizer D).2 fun b hb => by
  rw [PureShimura2.L.ad_mul_vec_antisymm c b, (mem_center_iff2 D).1 hc b hb, neg_zero]; exact U.zero_mem

def adKernel (t : Vec2 D.n ℚ) : RationalSubspace D.n := LinearMap.ker (ad D.L ℚ t).mulVecLin

theorem mem_adKernel {t w : Vec2 D.n ℚ} : w ∈ adKernel D t ↔ ad D.L ℚ t *ᵥ w = 0 := by
  simp [adKernel, Matrix.mulVecLin_apply]

def selfCentralizerPart (A : RationalSubspace D.n) : RationalSubspace D.n := A ⊓ ⨅ c ∈ A, LinearMap.ker (ad D.L ℚ c).mulVecLin

theorem mem_selfCentralizerPart {A : RationalSubspace D.n} {a : Vec2 D.n ℚ} : a ∈ selfCentralizerPart D A ↔ a ∈ A ∧ ∀ c ∈ A, ad D.L ℚ c *ᵥ a = 0 := by
  simp [selfCentralizerPart, Submodule.mem_inf, Submodule.mem_iInf, Matrix.mulVecLin_apply]
end PeriodBounds3

section BilinearForms
variable {D : Datum2} (V : RationalSubspace D.n)

def quotientDim : ℕ := Module.finrank ℚ (Vec2 D.n ℚ ⧸ V)
def quotientBasis : Module.Basis (Fin (quotientDim V)) ℚ (Vec2 D.n ℚ ⧸ V) := Module.finBasis ℚ _
def quotientLift4 (j : Fin (quotientDim V)) : Vec2 D.n ℚ := Classical.choose (Submodule.Quotient.mk_surjective V (quotientBasis V j))
theorem quotientLift_mk (j : Fin (quotientDim V)) : Submodule.Quotient.mk (quotientLift4 V j) = quotientBasis V j :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective V (quotientBasis V j))
def quotientCoords : Vec2 D.n ℚ →ₗ[ℚ] (Fin (quotientDim V) → ℚ) := (quotientBasis V).equivFun.toLinearMap ∘ₗ V.mkQ
def coordsSection : (Fin (quotientDim V) → ℚ) →ₗ[ℚ] Vec2 D.n ℚ :=
  ∑ j, (LinearMap.proj j : (Fin (quotientDim V) → ℚ) →ₗ[ℚ] ℚ).smulRight (quotientLift4 V j)

theorem quotientCoords_eq_zero {w : Vec2 D.n ℚ} : quotientCoords V w = 0 ↔ w ∈ V := by
  simp only [quotientCoords, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem quotientCoords_section (c : Fin (quotientDim V) → ℚ) : quotientCoords V (coordsSection V c) = c := by
  have : V.mkQ (coordsSection V c) = (quotientBasis V).equivFun.symm c := by
    simp only [coordsSection, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul, Submodule.mkQ_apply, quotientLift_mk, Module.Basis.equivFun_symm_apply]
  simp only [quotientCoords, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, this,
    LinearEquiv.apply_symm_apply]

def quotientAdMatrix (a : Vec2 D.n ℚ) : Matrix (Fin (quotientDim V)) (Fin (quotientDim V)) ℚ :=
  LinearMap.toMatrix' (quotientCoords V) * ad D.L ℚ a * LinearMap.toMatrix' (coordsSection V)

theorem quotientAdMatrix_mulVec (a : Vec2 D.n ℚ) (c : Fin (quotientDim V) → ℚ) :
    quotientAdMatrix V a *ᵥ c = quotientCoords V (ad D.L ℚ a *ᵥ coordsSection V c) := by
  simp only [quotientAdMatrix, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]

theorem mem_of_quotient_det_ne_zero (hS : D.Sub V) {t : Vec2 D.n ℚ} (ht : t ∈ V) (h : (quotientAdMatrix V t).det ≠ 0) {w : Vec2 D.n ℚ}
    (hw : ad D.L ℚ t *ᵥ w = 0) : w ∈ V := by
  have hWitness : w - coordsSection V (quotientCoords V w) ∈ V := (quotientCoords_eq_zero V).1 (by rw [map_sub, quotientCoords_section, sub_self])
  have h1 : quotientAdMatrix V t *ᵥ quotientCoords V w = 0 := by
    rw [quotientAdMatrix_mulVec, quotientCoords_eq_zero]
    have e : ad D.L ℚ t *ᵥ coordsSection V (quotientCoords V w) = -(ad D.L ℚ t *ᵥ (w - coordsSection V (quotientCoords V w))) := by
      rw [Matrix.mulVec_sub, hw, zero_sub, neg_neg]
    rw [e]; exact V.neg_mem (hS t ht _ hWitness)
  exact (quotientCoords_eq_zero V).1 (Matrix.eq_zero_of_mulVec_eq_zero h h1)

theorem quotient_det_ne_zero {a : Vec2 D.n ℚ} (hc : ∀ w, ad D.L ℚ a *ᵥ w ∈ V → w ∈ V) : (quotientAdMatrix V a).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [quotientAdMatrix_mulVec, quotientCoords_eq_zero] at hMulVecZero
  have := (quotientCoords_eq_zero V).2 (hc _ hMulVecZero)
  rw [quotientCoords_section] at this
  exact hc0 this

def genericQuotientAdMatrix : Matrix (Fin (quotientDim V)) (Fin (quotientDim V)) (MvPolynomial (Fin D.n) ℚ) :=
  Matrix.map (LinearMap.toMatrix' (quotientCoords V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ) *
    ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ) *
    Matrix.map (LinearMap.toMatrix' (coordsSection V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ)

def quotientDetPoly : MvPolynomial (Fin D.n) ℚ := (genericQuotientAdMatrix V).det

theorem eval_quotientDetPoly (a : Vec2 D.n ℚ) : MvPolynomial.eval a (quotientDetPoly V) = (quotientAdMatrix V a).det := by
  have e1 : Matrix.map (Matrix.map (LinearMap.toMatrix' (quotientCoords V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (quotientCoords V) := by ext i j; simp
  have hMatrixMapEq : Matrix.map (Matrix.map (LinearMap.toMatrix' (coordsSection V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (coordsSection V) := by ext i j; simp
  have e2 : Matrix.map (ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = ad D.L ℚ a := by
    ext i j; simp [ad, Matrix.sum_apply]
  rw [quotientDetPoly, RingHom.map_det, RingHom.mapMatrix_apply, genericQuotientAdMatrix, Matrix.map_mul, Matrix.map_mul, e1, e2, hMatrixMapEq]
  rfl
end BilinearForms

section OrthogonalDecomposition
variable {D : Datum2}

theorem eq_zero_of_killing_orthogonal3 {V : RationalSubspace D.n} {y : Vec2 D.n ℝ} (hy : y ∈ periodPoints2 D.L)
    (hInvariant24 : ∀ z ∈ project2 V, ad D.L ℝ y *ᵥ z ∈ project2 V) (e : Vec2 D.n ℚ) (he : e ∈ V)
    (h : ∀ v ∈ V, e ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ v = 0) : e = 0 := by
  by_contra h0
  let φ : Vec2 D.n ℝ →ₗ[ℝ] ℝ := Matrix.toBilin' (killingMatrix2 D.L ℝ) (countable_algebraicClosure_rat e)
  have hφ : ∀ z, φ z = countable_algebraicClosure_rat e ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z := fun z => Matrix.toBilin'_apply' _ _ _
  have hReduceLeKer : project2 V ≤ LinearMap.ker φ := Submodule.span_le.2 (by
    rintro _ ⟨v, hWitness, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, cast_killing_pairing, h v hWitness, Rat.cast_zero])
  have hz : countable_algebraicClosure_rat e ∈ project2 V := Submodule.subset_span ⟨e, he, rfl⟩
  have h2 := hInvariant24 _ (hInvariant24 _ hz)
  have hθ : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ countable_algebraicClosure_rat e ∈ project2 V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (project2 V).add_mem hz ((project2 V).smul_mem _ h2)
  have hpos := hy.2.dotProduct_mulVec_pos (cast_ne_zero3 h0)
  have h3 : φ ((1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ countable_algebraicClosure_rat e) = 0 := hReduceLeKer hθ
  rw [hφ] at h3
  have hs : star (countable_algebraicClosure_rat e) = countable_algebraicClosure_rat e := star_trivial _
  rw [hs, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, h3, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem mem_of_ad_mem_regular {V : RationalSubspace D.n} (hS : D.Sub V) {y : Vec2 D.n ℝ} (hy : y ∈ periodPoints2 D.L)
    (hInvariant24 : ∀ z ∈ project2 V, ad D.L ℝ y *ᵥ z ∈ project2 V) {a : Vec2 D.n ℚ} (ha : a ∈ V)
    (hz : ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ V) (w : Vec2 D.n ℚ) (hw : ad D.L ℚ a *ᵥ w ∈ V) : w ∈ V := by
  let B : LinearMap.BilinForm ℚ (Vec2 D.n ℚ) := Matrix.toBilin' (killingMatrix2 D.L ℚ)
  have hB : ∀ u v, B u v = u ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ v := fun u v => Matrix.toBilin'_apply' _ u v
  have refl : B.IsRefl := fun u v h => by rw [hB] at h ⊢; rwa [PureShimura2.L.killing_symm]
  have hRestrictNondegenerate : (B.restrict V).Nondegenerate := by
    refine ⟨fun x hx => Subtype.ext (eq_zero_of_killing_orthogonal3 hy hInvariant24 x x.2 fun v hWitness => ?_),
      fun x hx => Subtype.ext (eq_zero_of_killing_orthogonal3 hy hInvariant24 x x.2 fun v hWitness => ?_)⟩
    · have := hx ⟨v, hWitness⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      exact this
    · have := hx ⟨v, hWitness⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      rw [PureShimura2.L.killing_symm]; exact this
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl hRestrictNondegenerate
  have hw' : w ∈ V ⊔ B.orthogonal V := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨v, hWitness, u, hu, rfl⟩ := Submodule.mem_sup.1 hw'
  have hu' : ∀ e ∈ V, e ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ u = 0 := fun e he => by
    rw [← hB]; exact (LinearMap.BilinForm.mem_orthogonal_iff).1 hu e he
  have h1 : ad D.L ℚ a *ᵥ u ∈ V := by
    have e : ad D.L ℚ a *ᵥ u = ad D.L ℚ a *ᵥ (v + u) - ad D.L ℚ a *ᵥ v := by
      rw [Matrix.mulVec_add, add_sub_cancel_left]
    rw [e]; exact V.sub_mem hw (hS a ha v hWitness)
  have h2 : ad D.L ℚ a *ᵥ u ∈ B.orthogonal V := (LinearMap.BilinForm.mem_orthogonal_iff).2 fun e he => by
    rw [hB]
    have := PureShimura2.L.killing_ad_mulVec_left (L := D.L) a e u
    rw [hu' _ (hS a ha e he)] at this
    linarith
  have h3 : ad D.L ℚ a *ᵥ u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨h1, h2⟩
    exact (Submodule.mem_bot ℚ).1 this
  have h4 : u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨hz u h3, hu⟩
    exact (Submodule.mem_bot ℚ).1 this
  rw [h4, add_zero]; exact hWitness
end OrthogonalDecomposition

theorem bounded_diagonal_torsion2 : BoundedDiagonalTorsion := by
  intro D U y hN hAux
  obtain ⟨hKey, hUS, hUy⟩ := hN
  obtain ⟨a₀, haZeroMem, ha₀⟩ := hAux
  have hSubClosure : D.Sub (idealizer D U) := idealizer_sub D hUS
  have hUV : U ≤ idealizer D U := le_idealizer D hUS
  have hIterMem : ∀ k, ratCoord k y ∈ idealizer D U := fun k => (mem_idealizer D).2 fun b hb => by
    rw [← ratCoord_ad_mulVec]; exact ratCoord_mem_of_mem_realSpan (hUy b hb) k
  have hyV : y ∈ project2 (idealizer D U) := mem_realSpan_of_ratCoord hIterMem
  have hAdMem : ∀ a ∈ idealizer D U, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat a ∈ project2 (idealizer D U) := fun a ha => mem_realSpan_of_ratCoord fun k => by
    rw [ratCoord_ad_mulVec]; exact hSubClosure _ (hIterMem k) _ ha
  have hInvariant24 : ∀ z ∈ project2 (idealizer D U), ad D.L ℝ y *ᵥ z ∈ project2 (idealizer D U) := fun z hz => by
    have : project2 (idealizer D U) ≤ (project2 (idealizer D U)).comap (ad D.L ℝ y).mulVecLin := Submodule.span_le.2 (by
      rintro _ ⟨v, hWitness, rfl⟩; exact hAdMem v hWitness)
    exact this hz
  have hPropAtY : D.TorsionMatrixCompatibility (idealizer D U) y := ⟨hKey, hSubClosure, hAdMem⟩
  have hYMemComponent : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hKey
  have haZeroMemSubspace : a₀ ∈ idealizer D U := hUV haZeroMem
  have hz₀ : ∀ b, ad D.L ℚ a₀ *ᵥ b = 0 → b ∈ idealizer D U := fun b hb =>
    sup_le hUV (center_le_idealizer D U) (ha₀ b hb)
  have hDetNeZero : (quotientAdMatrix (idealizer D U) a₀).det ≠ 0 := quotient_det_ne_zero _ (mem_of_ad_mem_regular hSubClosure hYMemComponent hInvariant24 haZeroMemSubspace hz₀)
  obtain ⟨B, hB⟩ := exists_integral_basis_bound (idealizer D U)
  obtain ⟨c, hc⟩ := PureShimura2.GeometricPointStabilizers.bigN.main3 D
  obtain ⟨t, x, htSpec2, hFApplied2, hProp, -⟩ := hc (idealizer D U) y B (quotientDetPoly (idealizer D U)).totalDegree
    (quotientDetPoly (idealizer D U)) hPropAtY hB le_rfl ⟨a₀, haZeroMemSubspace, by rw [eval_quotientDetPoly]; exact hDetNeZero⟩
  rw [eval_quotientDetPoly] at hProp
  obtain ⟨htV, hFApplied2⟩ := hFApplied2
  have hCentralizerLe : adKernel D (matrixCentralizer t) ≤ idealizer D U := fun w hw =>
    mem_of_quotient_det_ne_zero _ hSubClosure htV hProp ((mem_adKernel D).1 hw)
  have hCentralizerMem : matrixCentralizer t ∈ selfCentralizerPart D (adKernel D (matrixCentralizer t)) := (mem_selfCentralizerPart D).2 ⟨(mem_adKernel D).2 (PureShimura2.L.ad_mulVec_self _),
    fun c hc => by rw [PureShimura2.L.ad_mul_vec_antisymm c (matrixCentralizer t), (mem_adKernel D).1 hc, neg_zero]⟩
  have hXMemReduce : x ∈ project2 (selfCentralizerPart D (adKernel D (matrixCentralizer t))) := mem_realSpan_of_ratCoord fun k => (mem_selfCentralizerPart D).2
    ⟨(mem_adKernel D).2 (by
      rw [PureShimura2.L.ad_mul_vec_antisymm (matrixCentralizer t) (ratCoord k x), ← ratCoord_ad_mulVec, hFApplied2 _ htV (PureShimura2.L.ad_mulVec_self _), ratCoord_zero, neg_zero]),
    fun c hc => by
      rw [PureShimura2.L.ad_mul_vec_antisymm c (ratCoord k x), ← ratCoord_ad_mulVec, hFApplied2 c (hCentralizerLe hc) (by
        rw [PureShimura2.L.ad_mul_vec_antisymm c (matrixCentralizer t), (mem_adKernel D).1 hc, neg_zero]), ratCoord_zero, neg_zero]⟩
  obtain ⟨T, ⟨hZT, hTCondition2, hTProp⟩, hmax⟩ := (set_has_maximal_iff_noetherian (R := ℚ) (M := Vec2 D.n ℚ)).2
    inferInstance {A : RationalSubspace D.n | selfCentralizerPart D (adKernel D (matrixCentralizer t)) ≤ A ∧ A ≤ adKernel D (matrixCentralizer t) ∧
      ∀ a ∈ A, ∀ b ∈ A, ad D.L ℚ a *ᵥ b = 0}
    ⟨selfCentralizerPart D (adKernel D (matrixCentralizer t)), le_rfl, inf_le_left, fun a ha b hb => by
      rw [PureShimura2.L.ad_mul_vec_antisymm a b, ((mem_selfCentralizerPart D).1 ha).2 b ((mem_selfCentralizerPart D).1 hb).1, neg_zero]⟩
  have hCenterEq : D.lieCenter T = T := by
    apply le_antisymm
    · intro c hc
      rw [mem_center_iff2] at hc
      have hcMemCentralizer : c ∈ adKernel D (matrixCentralizer t) := (mem_adKernel D).2 (hc _ (hZT hCentralizerMem))
      by_contra hNotMem43
      refine hmax (T ⊔ Submodule.span ℚ {c}) ⟨le_sup_of_le_left hZT,
        sup_le hTCondition2 ((Submodule.span_singleton_le_iff_mem _ _).2 hcMemCentralizer), ?_⟩
        (lt_of_le_of_ne le_sup_left fun h => hNotMem43 (by
          rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self c)))
      intro a ha b hb
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨p', hp', q', hq', rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hq
      obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hq'
      simp only [PureShimura2.L.ad_add, PureShimura2.L.ad_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul, hTProp p hp p' hp', hc p hp, PureShimura2.L.ad_mulVec_self, PureShimura2.L.ad_mul_vec_antisymm c p', hc p' hp', neg_zero,
        smul_zero, add_zero]
    · intro a ha; rw [mem_center_iff2]; exact fun x hx => hTProp x hx a ha
  refine ⟨idealizer D U, x, T, ⟨hKey, hSubClosure, hyV⟩, fun a ha b hb => (mem_idealizer D).1 ha b hb, htSpec2,
    ⟨htSpec2.1, fun a ha b hb => by rw [hTProp a ha b hb]; exact T.zero_mem,
      Submodule.span_mono (Set.image_mono (f := countable_algebraicClosure_rat) (SetLike.coe_subset_coe.2 hZT)) hXMemReduce⟩, hCenterEq, hTCondition2.trans hCentralizerLe⟩

end PureShimura2.E7
