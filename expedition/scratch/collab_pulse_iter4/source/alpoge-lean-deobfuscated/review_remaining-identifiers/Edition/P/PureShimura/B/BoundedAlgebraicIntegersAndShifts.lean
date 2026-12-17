/- Reading edition
Studies conjugation-stable complex numbers, shift-stable integer sequence lattices with
integrality of eigenvalues, determinant minor expansions, and closure properties of
bounded algebraic integers.
-/

import P.PureShimura.T.ThetaValueAlgebraicBounds
import P.AdditionalResults.C.ComplexEmbeddingsAndFiniteOrbitBounds
import P.AdditionalResults.G.GaloisEnclosuresWithComplexExtensions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex IntermediateField
open W (IsBoundedAlgebraic)
open W.CramerKernelSpan hiding det
open PureShimura2.SubdataAndModularForms.T (isBoundedAlgebraic_sum2 int_isBoundedAlgebraic)

theorem small {t : ℂ} (h : IsIntegral ℤ t) (k : ∀ σ : ℂ ≃+* ℂ, ‖σ t‖ < 1) : t = 0 := by_contra fun t0 => by
  have := adjoin.finiteDimensional (h.tower_top (A := ℚ))
  have := ThetaMatrixArithmetic.norm_lower_bound_of_conjugate_bounds ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts ℚ⟮t⟯ t 0 (mem_adjoin_simple_self _ _) t0 le_rfl h fun σ => (k σ).le.trans_eq Real.exp_zero.symm
  exact (k (RingEquiv.refl ℂ)).not_ge (by simpa using this)
def genericFiberMap : Subfield ℂ where
  carrier := {z | ∀ σ : ℂ ≃+* ℂ, σ (star z) = star (σ z)}
  mul_mem' a b σ := by rw [star_mul', map_mul, a σ, b σ, map_mul, star_mul']
  add_mem' a b σ := by rw [star_add, map_add, a σ, b σ, map_add, star_add]
  one_mem' σ := by simp
  zero_mem' σ := by simp
  neg_mem' a σ := by rw [star_neg, map_neg, a σ, map_neg, star_neg]
  inv_mem' z a σ := by rw [star_inv₀, map_inv₀, a σ, map_inv₀, star_inv₀]
theorem star_mem_conjStable {z : ℂ} (h : z ∈ genericFiberMap) : star z ∈ genericFiberMap := fun σ => by rw [star_star, h σ, star_star]
theorem mem_conjStable_of_re_zero {z : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (σ z).re = 0) : z ∈ genericFiberMap := fun σ => by
  have k : ∀ w : ℂ, w.re = 0 → star w = -w := fun w h => Complex.ext (by simp [h]) (by simp)
  rw [k z (h (RingEquiv.refl ℂ)), k _ (h σ), map_neg]
theorem norm_sq_eq_norm_mul_star {z : ℂ} (h : z ∈ genericFiberMap) (σ : ℂ ≃+* ℂ) : ‖σ z‖ ^ 2 = ‖σ (z * star z)‖ := by rw [map_mul, h σ, norm_mul, norm_star, sq]
section
variable {a b c : Type} (S : Subring ℂ)
def IsSeparatelyHolomorphic (M : Matrix a b ℂ) : Prop := ∀ i j, M i j ∈ S
variable {S}
theorem IsSeparatelyHolomorphic.mul [Fintype b] {M : Matrix a b ℂ} {N : Matrix b c ℂ} (h : IsSeparatelyHolomorphic S M) (h' : IsSeparatelyHolomorphic S N) : IsSeparatelyHolomorphic S (M * N) :=
  fun _ _ => sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
theorem IsSeparatelyHolomorphic.det [Fintype a] [DecidableEq a] {M : Matrix a a ℂ} (h : IsSeparatelyHolomorphic S M) : M.det ∈ S := by
  rw [det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)
end

def shiftBy (k : ℤ) : (ℤ → ℂ) →ₗ[ℂ] ℤ → ℂ := LinearMap.funLeft ℂ ℂ (· + k)
def ShiftCongruent (Λ : Submodule ℤ (ℤ → ℂ)) : Prop := Λ.FG ∧ ∀ k : ℤˣ, ∀ u ∈ Λ, ∃ v ∈ Λ, shiftBy k u = u + 3 • v
theorem taggedIndex_span {s : Set (ℤ → ℂ)} (f : s.Finite) (h : ∀ k : ℤˣ, ∀ u ∈ s, ∃ v ∈ Submodule.span ℤ s, shiftBy k u = u + 3 • v) :
    ShiftCongruent (Submodule.span ℤ s) := ⟨Submodule.fg_span f, fun k u hu => by
  induction hu using Submodule.span_induction with
  | mem u hu => exact h k u hu
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add u u' _ _ a b =>
    obtain ⟨v, a1, a2⟩ := a
    obtain ⟨v', b1, b2⟩ := b
    exact ⟨v + v', add_mem a1 b1, by rw [map_add, a2, b2]; module⟩
  | smul n u _ a =>
    obtain ⟨v, a1, a2⟩ := a
    exact ⟨n • v, Submodule.smul_mem _ n a1, by rw [map_zsmul, a2]; module⟩⟩
def hRelation3 : Subalgebra ℂ (ℤ → ℂ) where
  carrier := {u | ∃ Λ, ShiftCongruent Λ ∧ u ∈ Λ}
  algebraMap_mem' c := ⟨_, taggedIndex_span (Set.finite_singleton (algebraMap ℂ (ℤ → ℂ) c)) fun k u hu => ⟨0, zero_mem _, by
    rw [hu, smul_zero, add_zero]; rfl⟩, Submodule.mem_span_singleton_self _⟩
  add_mem' := fun ⟨Λ, a, b⟩ ⟨Λ', a', b'⟩ => ⟨Λ ⊔ Λ', ⟨a.1.sup a'.1, fun k u hu => by
    obtain ⟨x, hx, x', hx', rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨v, a1, a2⟩ := a.2 k x hx
    obtain ⟨v', b1, b2⟩ := a'.2 k x' hx'
    exact ⟨v + v', Submodule.add_mem_sup a1 b1, by rw [map_add, a2, b2]; module⟩⟩, Submodule.add_mem_sup b b'⟩
  mul_mem' := fun ⟨Λ, a, b⟩ ⟨Λ', a', b'⟩ => ⟨Λ * Λ', ⟨a.1.mul a'.1, fun k u hu => Submodule.mul_induction_on hu (fun x hx x' hx' => by
    obtain ⟨v, a1, a2⟩ := a.2 k x hx
    obtain ⟨v', b1, b2⟩ := a'.2 k x' hx'
    refine ⟨v * x' + x * v' + 3 • (v * v'), add_mem (add_mem (Submodule.mul_mem_mul a1 hx') (Submodule.mul_mem_mul hx b1))
      (nsmul_mem (Submodule.mul_mem_mul a1 b1) 3), Eq.trans (b := shiftBy k x * shiftBy k x') rfl ?_⟩
    rw [a2, b2]
    ring) fun x x' ⟨v, a1, a2⟩ ⟨v', b1, b2⟩ => ⟨v + v', add_mem a1 b1, by rw [map_add, a2, b2]; module⟩⟩, Submodule.mul_mem_mul b b'⟩
theorem ShiftCongruent.int {Λ : Submodule ℤ (ℤ → ℂ)} (h : ShiftCongruent Λ) (k : ℤˣ) {e : ℤ → ℂ} (he : e ∈ Submodule.span ℂ (Λ : Set (ℤ → ℂ))) (e0 : e ≠ 0)
    {μ : ℂ} (m : shiftBy k e = μ • e) : IsIntegral ℤ ((μ - 1) / 3) := by
  let T : Module.End ℂ (ℤ → ℂ) := (3 : ℂ)⁻¹ • (shiftBy k - LinearMap.id)
  have hT : ∀ u ∈ Λ, T.restrictScalars ℤ u ∈ Λ := fun u hu => by
    obtain ⟨v, a1, a2⟩ := h.2 k u hu
    convert a1
    simp [T, a2, ← Nat.cast_smul_eq_nsmul ℂ]
  have := Module.Finite.iff_fg.2 h.1
  obtain ⟨P, p1, p2⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ ((T.restrictScalars ℤ).restrict hT)
  have hRestrictPowApply : ∀ (n : ℕ) (u : Λ), (((T.restrictScalars ℤ).restrict hT ^ n) u).1 = (T ^ n) u := fun n u => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
  have hPowApplyEigenvector : ∀ n : ℕ, (T ^ n) e = ((μ - 1) / 3) ^ n • e := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, pow_succ, mul_smul]; simp [T, m, div_eq_inv_mul, mul_smul, sub_smul]
  have hPolySumKillsE : (∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n • T ^ n) e = 0 := Submodule.span_le (p := LinearMap.ker _).2 (fun u hu => by
    have := congrArg Subtype.val (LinearMap.congr_fun p2 ⟨u, hu⟩)
    simpa [Polynomial.aeval_eq_sum_range, hRestrictPowApply, -zsmul_eq_mul] using this) he
  refine ⟨P, p1, (smul_eq_zero.1 ?_).resolve_right e0⟩
  rw [← hPolySumKillsE, ← Polynomial.aeval_def, Polynomial.aeval_eq_sum_range, Finset.sum_smul, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, hPowApplyEigenvector, smul_assoc]
theorem ShiftCongruent.shiftBy {Λ : Submodule ℤ (ℤ → ℂ)} (h : ShiftCongruent Λ) {e : ℤ → ℂ} (he : e ∈ Submodule.span ℂ (Λ : Set (ℤ → ℂ))) :
    shiftBy 1 e ∈ Submodule.span ℂ (Λ : Set (ℤ → ℂ)) := Submodule.mem_comap.1 (Submodule.span_le.2 (fun u hu => by
  obtain ⟨v, a1, a2⟩ := h.2 1 u hu
  exact Submodule.subset_span (Set.mem_of_eq_of_mem a2 (add_mem hu (nsmul_mem a1 3)))) he)
theorem isIntegral_of_twisted_bounded {u : ℤ → ℂ} {χ : ℂ} (c0 : χ ≠ 0) (u0 : u ≠ 0) (h : u ∈ hRelation3) (h' : (fun m : ℤ => χ ^ m) * u ∈ hRelation3) : IsIntegral ℤ ((χ - 1) / 3) := by
  obtain ⟨Λ, a, b⟩ := h
  obtain ⟨Λ', a', b'⟩ := h'
  let W := Submodule.span ℂ (Λ : Set (ℤ → ℂ)) ⊓ (Submodule.span ℂ (Λ' : Set (ℤ → ℂ))).comap (LinearMap.mulLeft ℂ fun m => χ ^ m)
  have hShiftTwist : ∀ e : ℤ → ℂ, shiftBy 1 ((fun m : ℤ => χ ^ m) * e) = χ • ((fun m : ℤ => χ ^ m) * shiftBy 1 e) := fun e => funext fun m => by
    simp [shiftBy, zpow_add_one₀ c0]; ring
  have hW : ∀ e ∈ W, shiftBy 1 e ∈ W := fun e he => ⟨a.shiftBy he.1, Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c0).1
    (Set.mem_of_eq_of_mem (hShiftTwist e).symm (a'.shiftBy he.2)))⟩
  obtain ⟨s, hs⟩ := a.1
  have : FiniteDimensional ℂ W := by
    have := FiniteDimensional.span_of_finite ℂ s.finite_toSet
    exact Submodule.finiteDimensional_of_le (inf_le_left.trans_eq (by rw [← hs, Submodule.span_span_of_tower]))
  have : Nontrivial W := ⟨⟨u, Submodule.subset_span b, Submodule.subset_span b'⟩, 0, fun z => u0 (congrArg Subtype.val z)⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((shiftBy 1).restrict hW)
  obtain ⟨⟨e, he⟩, e1, e2⟩ := hμ.exists_hasEigenvector
  replace e1 : shiftBy 1 e = μ • e := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 e1)
  replace e2 : e ≠ 0 := fun z => e2 (Subtype.ext z)
  have e3 : μ • shiftBy (-1) e = e := by rw [← map_smul, ← e1]; exact funext fun m => by simp [shiftBy]
  have m0 : μ ≠ 0 := fun z => e2 (by rw [← e3, z, zero_smul])
  have hMuIntegral := a.int 1 he.1 e2 e1
  have hInvMuIntegral := a.int (-1) he.1 e2 ((eq_inv_smul_iff₀ m0).2 e3)
  have hChiMulMuIntegral := a'.int 1 he.2 (fun z => e2 (funext fun m => by simpa [zpow_ne_zero m c0] using congrFun z m)) (μ := χ * μ)
    ((hShiftTwist e).trans (by rw [e1, mul_smul_comm, mul_smul]; rfl))
  convert (hChiMulMuIntegral.sub hMuIntegral).mul ((hInvMuIntegral.smul (3 : ℤ)).add isIntegral_one) using 1
  simp only [zsmul_eq_mul]
  field_simp
  ring
theorem matrix_power_entries_mem_shiftAlgebra {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] (f : G →* Matrix ι ι ℤ) {γ : G} (h : ∀ i j, 3 ∣ (f γ - 1) i j) (i j : ι) :
    (fun m : ℤ => (f (γ ^ m) i j : ℂ)) ∈ hRelation3 := by
  choose X hX using h
  have e : f γ = 1 + 3 • of X := eq_add_of_sub_eq' (Matrix.ext fun i j => (hX i j).trans (by simp))
  refine ⟨_, taggedIndex_span (Set.finite_range fun (p : ι × ι) (m : ℤ) => (f (γ ^ m) p.1 p.2 : ℂ)) ?_, Submodule.subset_span ⟨(i, j), rfl⟩⟩
  rintro k _ ⟨⟨i, j⟩, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, f (γ ^ (k : ℤ)) = 1 + 3 • Y := by
    obtain rfl | rfl := Int.units_eq_one_or k
    · exact ⟨_, (congrArg f (zpow_one γ)).trans e⟩
    · refine ⟨-(f γ⁻¹ * of X), ?_⟩
      have : f γ⁻¹ * f γ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      rw [e, mul_add, mul_one, mul_smul_comm] at this
      rw [smul_neg, ← this]
      simp
  refine ⟨∑ l, Y l j • fun m : ℤ => (f (γ ^ m) i l : ℂ), sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, l), rfl⟩),
    funext fun m => ?_⟩
  change (f (γ ^ (m + k)) i j : ℂ) = _
  rw [_root_.zpow_add, map_mul, hY, mul_add, mul_one, mul_smul_comm]
  simp [mul_apply, mul_comm, -nsmul_eq_mul]
  simp
theorem det_affine_mem_shiftAlgebra {ι : Type} [Fintype ι] [DecidableEq ι] {A : ℤ → Matrix ι ι ℂ} (h : ∀ i j, (fun m => A m i j) ∈ hRelation3)
    (P Q R : Matrix ι ι ℂ) :
    (fun m => (P * A m * Q + R).det) ∈ hRelation3 := by
  have : (fun m => (P * A m * Q + R).det) = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • ∏ i, (∑ k, ∑ l, (P (σ i) l * Q k i) •
      (fun m => A m l k) + algebraMap ℂ _ (R (σ i) i)) := funext fun m => by
    simp [det_apply', mul_apply, Finset.sum_mul, mul_right_comm]
  exact this ▸ sum_mem fun σ _ => zsmul_mem (prod_mem fun i _ => add_mem (sum_mem fun k _ => sum_mem fun l _ =>
    hRelation3.smul_mem (h l k) _) (hRelation3.algebraMap_mem _)) _

section
variable {ι d κ : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
theorem det_projection_mul_eq {F : Matrix ι d ℂ} {L : Matrix d ι ℂ} (h : (L * F).det ≠ 0) {P : Matrix ι ι ℂ} (e : P = F * ((L * F)⁻¹ * L)) (M : Matrix ι ι ℂ) :
    (P * M * P + (1 - P)).det * (L * F).det = (L * (M * F)).det := by
  have a : P * F = F := by rw [e, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit, Matrix.mul_one]
  have b : P * P = P := by nth_rw 2 [e]; rw [← Matrix.mul_assoc, a, e]
  have c : P * M * P + (1 - P) = 1 + F * ((L * F)⁻¹ * L * ((M - 1) * P)) := by
    rw [← Matrix.mul_assoc F, ← e, sub_mul, mul_sub, one_mul, b, mul_assoc]
    abel
  rw [c, det_one_add_mul_comm, mul_comm, ← det_mul, Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_add,
    mul_nonsing_inv_cancel_left _ _ h.isUnit, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc, a, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, add_sub_cancel]
def assemble_differential_row_bounds (G : Matrix ι d ℂ) (I : d → ι) : ℂ := (G.submatrix I id).det
omit [DecidableEq ι] in
theorem det_mul_eq_dot_minors (M : Matrix d ι ℂ) (G : Matrix ι d ℂ) : (M * G).det = (fun I : d → ι => ∏ j, M j (I j)) ⬝ᵥ assemble_differential_row_bounds G := by
  simp only [← det_transpose (M * G), assemble_differential_row_bounds, ← det_transpose (G.submatrix _ id), det_apply', transpose_apply, mul_apply, dotProduct,
    Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib, submatrix_apply, id]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
omit [Fintype ι] [DecidableEq ι] in
theorem minors_mul_eq_det_smul (G : Matrix ι d ℂ) (U : Matrix d d ℂ) : assemble_differential_row_bounds (G * U) = U.det • assemble_differential_row_bounds G := funext fun I => by
  rw [Pi.smul_apply, assemble_differential_row_bounds, assemble_differential_row_bounds, smul_eq_mul, mul_comm, ← det_mul]; rfl
omit [DecidableEq ι] in
theorem exists_nonzero_minor7 {L : Matrix d ι ℂ} {F : Matrix ι d ℂ} (h : (L * F).det ≠ 0) : ∃ I : d → ι, (L.submatrix id I).det ≠ 0 := by
  rw [← det_transpose, transpose_mul, det_mul_eq_dot_minors] at h
  obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨I, det_transpose (L.submatrix id I) ▸ right_ne_zero_of_mul k⟩
open MvPolynomial in
theorem exists_bounded_coeffs_det_ne_zero [Fintype κ] (A₀ : Matrix ι d ℂ) (A : κ → Matrix ι d ℂ) (z : κ → ℂ) : assemble_differential_row_bounds (A₀ + ∑ k, z k • A k) ∈ Submodule.span ℂ
    (Set.range fun a : κ → Fin (Fintype.card d + 1) => assemble_differential_row_bounds (A₀ + ∑ k, ((a k : ℕ) : ℂ) • A k)) := by
  classical
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  let p : MvPolynomial κ ℂ := ∑ I : d → ι, φ (Pi.single I 1) • (of fun i j => C (A₀ (I i) j) + ∑ k, A k (I i) j • X k).det
  have e : ∀ z : κ → ℂ, φ (assemble_differential_row_bounds (A₀ + ∑ k, z k • A k)) = eval z p := fun z => by
    rw [LinearMap.pi_apply_eq_sum_univ, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [smul_eval, RingHom.map_det, smul_eq_mul, mul_comm, assemble_differential_row_bounds]
    congr 2
    · ext; simp [Pi.single_apply, eq_comm]
    · ext; simp [Matrix.sum_apply, mul_comm]
  have dg : p.totalDegree ≤ Fintype.card d := totalDegree_finsetSum_le fun I _ => (totalDegree_smul_le _ _).trans (by
    rw [det_apply]
    refine totalDegree_finsetSum_le fun σ _ => (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => (totalDegree_add _ _).trans (max_le (by simp) ?_)).trans (by simp)
    exact totalDegree_finsetSum_le fun k _ => (totalDegree_smul_le _ _).trans (by simp))
  rw [e, eq_zero_of_eval_zero_at_prod_finset p (fun _ => (Finset.range (Fintype.card d + 1)).image Nat.cast) (fun k => by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree p k).trans dg)) fun x hx => ?_, map_zero]
  choose a a1 a2 using fun k => Finset.mem_image.1 (hx k)
  rw [← e, ← funext a2]
  exact (Submodule.mem_dualAnnihilator _).1 hφ _ (Submodule.subset_span ⟨fun k => ⟨a k, Finset.mem_range.1 (a1 k)⟩, rfl⟩)
end

section
variable {T : ℝ} {k k' : ℕ} {x y : ℂ} {a b c : Type}
theorem isBoundedAlgebraic_star {B : ℝ} (h : IsBoundedAlgebraic B x) : IsBoundedAlgebraic B (star x) :=
  ⟨h.1.map (starRingEnd ℂ).toIntAlgHom, fun σ => h.2 ((starRingAut (R := ℂ)).trans σ)⟩
def matrixTracedHeight (T : ℝ) (k : ℕ) (M : Matrix a b ℂ) : Prop := ∀ i j, IsBoundedAlgebraic (T ^ k) (M i j)
theorem matrixTracedHeight.height_bound_of_offdiag {M : Matrix a b ℂ} (h : matrixTracedHeight T k M) : matrixTracedHeight T k Mᴴ := fun _ _ => isBoundedAlgebraic_star (h _ _)
theorem hint (n : ℤ) (h : |(n : ℝ)| ≤ T ^ k) : IsBoundedAlgebraic (T ^ k) n := int_isBoundedAlgebraic n (by linarith [Real.add_one_le_exp (T ^ k)])
variable (t : 2 ≤ T)
include t
theorem pow_le_pow_of_le6 (l : k ≤ k') : T ^ k ≤ T ^ k' := pow_le_pow_right₀ (by linarith) l
theorem two_pow_mono (k : ℕ) : T ^ k + T ^ k ≤ T ^ (k + 1) := by
  rw [pow_succ', ← two_mul]; exact mul_le_mul_of_nonneg_right t (by positivity)
theorem hInd2 (h : IsBoundedAlgebraic (T ^ k) x) (l : k ≤ k' := by omega) : IsBoundedAlgebraic (T ^ k') x := mono h (pow_le_pow_of_le6 t l)
theorem matrixTracedHeight.up {M : Matrix a b ℂ} (h : matrixTracedHeight T k M) (l : k ≤ k' := by omega) : matrixTracedHeight T k' M := fun _ _ => hInd2 t (h _ _) l
theorem isBoundedAlgebraic_mul (h : IsBoundedAlgebraic (T ^ k) x) (h' : IsBoundedAlgebraic (T ^ k) y) : IsBoundedAlgebraic (T ^ (k + 1)) (x * y) := mono (mul h h') (two_pow_mono t k)
theorem isBoundedAlgebraic_pow {p : ℕ} (l : p ≤ T) (h : IsBoundedAlgebraic (T ^ k) x) : IsBoundedAlgebraic (T ^ (k + 1)) (x ^ p) :=
  mono (pow h p) (by rw [pow_succ']; exact mul_le_mul_of_nonneg_right l (by positivity))
theorem isBoundedAlgebraic_sum [Fintype a] (l : Fintype.card a ≤ T) {f : a → ℂ} (h : ∀ i, IsBoundedAlgebraic (T ^ (k + 1)) (f i)) : IsBoundedAlgebraic (T ^ (k + 2)) (∑ i, f i) :=
  mono (isBoundedAlgebraic_sum2 (B' := T ^ (k + 1)) f h (by
    linarith [Real.add_one_le_exp (T ^ (k + 1)), le_self_pow₀ (one_le_two.trans t) (k.add_one_ne_zero)])) (two_pow_mono t _)
theorem isBoundedAlgebraic_add (h : IsBoundedAlgebraic (T ^ (k + 1)) x) (h' : IsBoundedAlgebraic (T ^ (k + 1)) y) : IsBoundedAlgebraic (T ^ (k + 2)) (x + y) := by
  simpa using isBoundedAlgebraic_sum t (f := ![x, y]) (by simpa using t) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem matrixTracedHeight.mul [Fintype b] (l : Fintype.card b ≤ T) {M : Matrix a b ℂ} {N : Matrix b c ℂ} (h : matrixTracedHeight T k M) (h' : matrixTracedHeight T k N) :
    matrixTracedHeight T (k + 2) (M * N) := fun _ _ => isBoundedAlgebraic_sum t l fun _ => isBoundedAlgebraic_mul t (h _ _) (h' _ _)
theorem matrixTracedHeight.det {r : ℕ} (l : r ≤ T) {M : Matrix (Fin r) (Fin r) ℂ} (h : matrixTracedHeight T (k + 1) M) : IsBoundedAlgebraic (T ^ (k + 3)) M.det :=
  mono (W.CramerKernelSpan.det M h) (by
    rw [pow_succ' T (k + 2)]
    exact mul_le_mul l ((add_le_add le_rfl (l.trans (le_self_pow₀ (one_le_two.trans t) (k.add_one_ne_zero)))).trans (two_pow_mono t _))
      (by positivity) (by linarith))
open scoped ComplexOrder in
theorem exists_denominator_bound [Fintype b] (l : Fintype.card b ≤ T) {v : a → b → ℂ} (h : ∀ i j, IsBoundedAlgebraic (T ^ k) (v i j)) {x : b → ℂ}
    (hx : x ∈ Submodule.span ℂ (Set.range v)) (hi : ∀ j, IsIntegral ℤ (x j)) : ∃ d ≠ 0, IsBoundedAlgebraic (T ^ (k + 4)) d ∧
      ∀ (w : b → ℂ), (∀ i, IsIntegral ℤ (w ⬝ᵥ v i)) → IsIntegral ℤ (d * w ⬝ᵥ x) := by
  obtain ⟨f, f1, f2, hSpanEq⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  choose I hI using f1
  have m : matrixTracedHeight T k (of f) := fun i j => show IsBoundedAlgebraic _ (f i j) from hI i ▸ h _ j
  have l' := (Submodule.span ℂ (Set.range v)).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at l'
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (f2.ge hx)
  refine ⟨_, (PosDef.mul_conjTranspose_self (of f) (vecMul_injective_iff.2 hSpanEq)).det_pos.ne',
    (m.mul t l m.height_bound_of_offdiag).det t ((Nat.cast_le.2 l').trans l), fun w hw => ?_⟩
  have e : (of f * (of f)ᴴ).det • u = ((∑ i, u i • f i) ᵥ* (of f)ᴴ) ᵥ* (of f * (of f)ᴴ).adjugate := by
    rw [show ∑ i, u i • f i = u ᵥ* of f from (vecMul_eq_sum u (of f)).symm, vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc,
      mul_adjugate, vecMul_smul, vecMul_one]
  rw [dotProduct_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, show _ * u i = _ from congrFun e i]
  refine IsIntegral.mul ?_ (hI i ▸ hw _)
  simp only [vecMul, dotProduct]
  refine IsIntegral.sum _ fun j _ => IsIntegral.mul (IsIntegral.sum _ fun s _ => (hi s).mul (m.height_bound_of_offdiag _ _).1) ?_
  rw [adjugate_apply]
  refine IsSeparatelyHolomorphic.det (S := (integralClosure ℤ ℂ).toSubring) fun p q => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _, (m.mul t l m.height_bound_of_offdiag _ _).1]
theorem exists_bounded_algebraic_mul_ratio {p q : ℕ} (lp : p ≤ T) (lq : q ≤ T) {c c' C α β α' β' d : ℂ} {f f' : a → ℂ} (i₀ : a) (c0 : c ≠ 0) (hCPrimeNe : c' ≠ 0)
    (h1 : IsBoundedAlgebraic (T ^ k) α ∧ α ≠ 0 ∧ α ∈ genericFiberMap) (h2 : IsBoundedAlgebraic (T ^ k) β ∧ β ∈ genericFiberMap) (h3 : IsBoundedAlgebraic (T ^ k) α') (h4 : IsBoundedAlgebraic (T ^ k) β' ∧ β' ≠ 0)
    (h5 : IsBoundedAlgebraic (T ^ k) d ∧ d ≠ 0) (e1 : c * star c * α ^ p = C * β ^ q) (e2 : c' * star c' * α' ^ p = C * β' ^ q)
    (e3 : ∀ i, c' * star c * f i ^ p = C * f' i ^ q ∧ IsIntegral ℤ (f i)) (hEstimate12 : f i₀ ∈ genericFiberMap ∧ f' i₀ ∈ genericFiberMap ∧ f' i₀ ≠ 0)
    (hIntegral58 : ∀ s : ℂ, (∀ i, IsIntegral ℤ (s * f' i)) → IsIntegral ℤ (s * (d * β))) :
    ∃ e ≠ 0, IsBoundedAlgebraic (T ^ (k + 3)) e ∧ IsBoundedAlgebraic (T ^ (k + 3)) (e * (c / c')) := by
  have s0 := star_ne_zero.2 c0
  have hStarCNeZero := star_ne_zero.2 hCPrimeNe
  have hScaledPowEq : ∀ i, C / (c' * star c) * f' i ^ q = f i ^ p := fun i => by rw [div_mul_eq_mul_div, ← (e3 i).1]; field_simp
  have hScaledBetaPowEq : C / (c' * star c) * β ^ q = c / c' * α ^ p := by rw [div_mul_eq_mul_div, ← e1]; field_simp
  have hRatioMem : c / c' ∈ genericFiberMap := by
    rw [← div_eq_iff (pow_ne_zero p h1.2.1), (eq_div_iff (pow_ne_zero q hEstimate12.2.2)).2 (hScaledPowEq i₀)] at hScaledBetaPowEq
    exact hScaledBetaPowEq ▸ div_mem (mul_mem (div_mem (pow_mem hEstimate12.1 p) (pow_mem hEstimate12.2.1 q)) (pow_mem h2.2 q)) (pow_mem h1.2.2 p)
  have hScaledPowIntegral : IsIntegral ℤ (C / (c' * star c) * (d * β) ^ q) := by
    obtain rfl | q0 := q.eq_zero_or_pos
    · have := (e3 i₀).2.pow p
      rwa [← hScaledPowEq, pow_zero, ← pow_zero (d * β)] at this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (C / (c' * star c)) q0
    rw [← hs, ← mul_pow]
    exact (hIntegral58 s fun i => IsIntegral.of_pow q0 (by rw [mul_pow, hs, hScaledPowEq]; exact (e3 i).2.pow p)).pow q
  have z : ∀ {x y : ℂ}, IsBoundedAlgebraic (T ^ k) x → IsBoundedAlgebraic (T ^ k) y → IsBoundedAlgebraic (T ^ (k + 3)) (d ^ q * x ^ p * y ^ q) := fun a b =>
    isBoundedAlgebraic_mul t (isBoundedAlgebraic_mul t (isBoundedAlgebraic_pow t lq h5.1) (isBoundedAlgebraic_pow t lp a)) (hInd2 t (isBoundedAlgebraic_pow t lq b))
  refine ⟨_, by simp [h1.2.1, h4.2, h5.2], z h1.1 h4.1, ?_, fun σ => ?_⟩
  · convert hScaledPowIntegral.mul (h4.1.1.pow q) using 1
    linear_combination -d ^ q * β' ^ q * hScaledBetaPowEq
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 ?_
    rw [map_mul, norm_mul, mul_pow, norm_sq_eq_norm_mul_star hRatioMem, sq, mul_assoc ‖_‖, ← norm_mul, ← map_mul, sq,
      show d ^ q * α ^ p * β' ^ q * (c / c' * star (c / c')) = d ^ q * α' ^ p * β ^ q by
        rw [star_div₀]
        field_simp
        linear_combination d ^ q * β' ^ q * e1 - d ^ q * β ^ q * e2]
    exact mul_le_mul ((z h1.1 h4.1).2 σ) ((z h3 h2.1).2 σ) (norm_nonneg _) (Real.exp_pos _).le
end

end PureShimura2.SubdataAndModularForms.R
