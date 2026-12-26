/- Reading edition
Proves adjoint and Killing form identities, decomposes the generated Lie algebra into
representation and central terms, and identifies the relevant intersection with an adjoint
image.
-/

import P.SpecialSubvarieties.H.HermitianDomainTransferConditions

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer.B
open Matrix Complex Siegel4 Finset
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie SymplecticIndex act2 den isComplexStructureAt domain2 siegelProof hcLe2 toR intToRat IsAdmissibleExtension hFinMod project2 anticommutingSubmodule IsInfinitesimallySymplectic coefficientNorm2 GramDeterminantBounds hCoordBounds LocalUniformization extendModuli TorsionMatrixCompatibility lieLocus)
open PureShimura2 (LieLattice2 ad killingMatrix2 periodPoints2 hermitianDomain2 complexDimension2 Frame2 IsAdaptedFrame2 IsAut2 IsArithmeticSubgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem matrix_ext_of_dot_mul_vec {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem monoElt {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def adLinear : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem ad_eq_ad_linear (x : Fin n → R) : ad L R x = adLinear L R x := rfl

theorem ad_bracket_eq_commutator (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  monoElt _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem ad_mul_vec_antisymm (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem killing_eq_trace_ad_mul (x y : Fin n → R) : x ⬝ᵥ killingMatrix2 L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, killingMatrix2 L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [killingMatrix2, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem killing_matrix_transpose : (killingMatrix2 L R)ᵀ = killingMatrix2 L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem ad_skew_killing (x : Fin n → R) : (ad L R x)ᵀ * killingMatrix2 L R + killingMatrix2 L R * ad L R x = 0 := matrix_ext_of_dot_mul_vec fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul,
    ad_bracket_eq_commutator, ad_bracket_eq_commutator, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev hgZero2 (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem cast_integral_matrix_mul (γ δ : GL (Fin n) ℤ) : hgZero2 R (γ * δ) = hgZero2 R γ * hgZero2 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem cast_integral_matrix_one : hgZero2 R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem cast_integral_matrix_inv_products (γ : GL (Fin n) ℤ) : hgZero2 R γ * hgZero2 R γ⁻¹ = 1 ∧ hgZero2 R γ⁻¹ * hgZero2 R γ = 1 :=
  ⟨by rw [← cast_integral_matrix_mul, mul_inv_cancel, cast_integral_matrix_one], by rw [← cast_integral_matrix_mul, inv_mul_cancel, cast_integral_matrix_one]⟩

theorem cast_matrix_intertwines_ad {γ : GL (Fin n) ℤ} (h : IsAut2 L J₀ γ) (x : Fin n → R) :
    hgZero2 R γ * ad L R x = ad L R (hgZero2 R γ *ᵥ x) * hgZero2 R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, hgZero2 R γ * adLinear L R (Pi.single i 1) = adLinear L R (hgZero2 R γ *ᵥ Pi.single i 1) * hgZero2 R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * hgZero2 R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [ad_eq_ad_linear, ad_eq_ad_linear, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem ad_mul_vec_eq_conjugate {γ : GL (Fin n) ℤ} (h : IsAut2 L J₀ γ) (x : Fin n → R) :
    ad L R (hgZero2 R γ *ᵥ x) = hgZero2 R γ * ad L R x * hgZero2 R γ⁻¹ := by rw [cast_matrix_intertwines_ad h, mul_assoc, (cast_integral_matrix_inv_products γ).1, mul_one]

theorem cast_matrix_preserves_killing {γ : GL (Fin n) ℤ} (h : IsAut2 L J₀ γ) : (hgZero2 R γ)ᵀ * killingMatrix2 L R * hgZero2 R γ = killingMatrix2 L R := matrix_ext_of_dot_mul_vec fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ad_mul_vec_eq_conjugate h u, mul_assoc,
    ad_mul_vec_eq_conjugate h v, ← mul_assoc (hgZero2 R γ⁻¹), ← mul_assoc (hgZero2 R γ⁻¹), (cast_integral_matrix_inv_products γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (cast_integral_matrix_inv_products γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem killing_det_ne_zero (h : J₀ ∈ periodPoints2 L) : (killingMatrix2 L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (killingMatrix2 L S).det = ((killingMatrix2 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (killingMatrix2 L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem eq_zero_of_ad_eq_zero (h : J₀ ∈ periodPoints2 L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (killing_det_ne_zero h) (funext fun i => by
    have := killing_eq_trace_ad_mul (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

variable (c : PeriodRepresentation L J₀ g m)

variable (R) in
def rhoLinear : (Fin n → R) →ₗ[R] MatrixFamily g R := Fintype.linearCombination R fun i => (c.ρ i).map (Rat.cast : ℚ → R)
variable (R) in
def zCombination : (Fin m → R) →ₗ[R] MatrixFamily g R := Fintype.linearCombination R fun i => (c.z i).map (Rat.cast : ℚ → R)
omit [CharZero R] in
theorem rho_linear_apply (x : Fin n → R) : rhoLinear R c x = ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R) := rfl
omit [CharZero R] in
theorem central_linear_apply (x : Fin m → R) : zCombination R c x = ∑ i, x i • (c.z i).map (Rat.cast : ℚ → R) := rfl
theorem double_eq_add (x : Fin n → ℝ) : c.coordinateEmbedding2 x = (2 : ℝ) • rhoLinear ℝ c x + zCombination ℝ c c.t := rfl

theorem rho_linear_injective : Function.Injective (rhoLinear R c) := by
  have a : LinearIndependent ℚ fun i (p : SymplecticIndex g × SymplecticIndex g) => c.ρ i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 c.ind x (Matrix.ext fun p q => by simpa [Matrix.sum_apply] using congrFun h (p, q))
  refine (injective_iff_map_eq_zero _).2 fun x h => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [rhoLinear, Fintype.linearCombination_apply, Matrix.sum_apply] using congrFun (congrFun h p.1) p.2

theorem rho_linear_bracket (x y : Fin n → R) : rhoLinear R c (ad L R x *ᵥ y) = rhoLinear R c x * rhoLinear R c y - rhoLinear R c y * rhoLinear R c x :=
  monoElt _ (fun i j => by
    have := congrArg (Rat.castHom R).mapMatrix (c.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => Matrix.ext fun p q => by simp)) x y

theorem central_commutes_rho (w : Fin m → R) (x : Fin n → R) : Commute (zCombination R c w) (rhoLinear R c x) := by
  rw [central_linear_apply, rho_linear_apply]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.lieCenter k).1 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _
theorem central_commutes_central (w w' : Fin m → R) : Commute (zCombination R c w) (zCombination R c w') := by
  rw [central_linear_apply, central_linear_apply]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.lieCenter k).2 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _

theorem commutator_rho_add_central (x y : Fin n → R) (w w' : Fin m → R) : (rhoLinear R c x + zCombination R c w) * (rhoLinear R c y + zCombination R c w') -
    (rhoLinear R c y + zCombination R c w') * (rhoLinear R c x + zCombination R c w) = rhoLinear R c (ad L R x *ᵥ y) := by
  simp only [rho_linear_bracket, add_mul, mul_add, (central_commutes_rho c w y).eq, (central_commutes_rho c w' x).eq, (central_commutes_central c w w').eq]
  abel

theorem rho_argument_eq_mod_centralizer (h : J₀ ∈ periodPoints2 L) {x y : Fin n → R} {A B : MatrixFamily g R} (a : ∀ u, Commute A (rhoLinear R c u))
    (b : ∀ u, Commute B (rhoLinear R c u)) (e : rhoLinear R c x + A = rhoLinear R c y + B) : x = y := by
  refine sub_eq_zero.1 (eq_zero_of_ad_eq_zero h (matrix_ext_of_dot_mul_vec fun u v => congrArg _ (rho_linear_injective c ?_)))
  rw [rho_linear_bracket, zero_mulVec, map_zero, map_sub, show rhoLinear R c x - rhoLinear R c y = B - A from sub_eq_sub_iff_add_eq_add.2
    (e.trans (add_comm _ _)), ((b v).sub_left (a v)).eq, sub_self]

theorem to_real_rho_linear (x : Fin n → ℚ) : toR (rhoLinear ℚ c x) = rhoLinear ℝ c fun i => x i := by
  ext p q; simp [toR, rhoLinear, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem to_real_central_linear (x : Fin m → ℚ) : toR (zCombination ℚ c x) = zCombination ℝ c fun i => x i := by
  ext p q; simp [toR, zCombination, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem toR_add2 (A B : MatrixFamily g ℚ) : toR (A + B) = toR A + toR B := Matrix.map_add _ Rat.cast_add _ _

theorem mem_lie_span_iff_rho_add_central (A : MatrixFamily g ℚ) : A ∈ c.logHeight2 ↔ ∃ x w, A = rhoLinear ℚ c x + zCombination ℚ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · let H : Lie g := { (rhoLinear ℚ c).range ⊔ (zCombination ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left ⟨_, (commutator_rho_add_central c x y w w').symm⟩ }
    have : c.logHeight2 ≤ H := LieSubalgebra.lieSpan_le.2 (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Submodule.mem_sup_left ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩
      · exact Submodule.mem_sup_right ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [rho_linear_apply, central_linear_apply]
    exact add_mem (sum_mem fun i _ => c.logHeight2.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)))
      (sum_mem fun i _ => c.logHeight2.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)))

theorem mem_real_span_iff_rho_add_central (Y : MatrixFamily g ℝ) : Y ∈ project2 c.logHeight2 ↔ ∃ x w, Y = rhoLinear ℝ c x + zCombination ℝ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · have : project2 c.logHeight2 ≤ (rhoLinear ℝ c).range ⊔ (zCombination ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, w, rfl⟩ := (mem_lie_span_iff_rho_add_central c A).1 a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, (to_real_rho_linear c x).symm⟩, _, ⟨_, (to_real_central_linear c w).symm⟩, (toR_add2 _ _).symm⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [rho_linear_apply, central_linear_apply]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩), rfl⟩)) (sum_mem fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩), rfl⟩))

theorem spliceInputs_mem (x : Fin n → ℝ) : c.coordinateEmbedding2 x ∈ project2 c.logHeight2 := (mem_real_span_iff_rho_add_central c _).2 ⟨(2 : ℝ) • x, c.t, by rw [map_smul]; rfl⟩
theorem affine_representation_injective : Function.Injective c.coordinateEmbedding2 := fun x y h =>
  rho_linear_injective c (smul_right_injective _ two_ne_zero (add_right_cancel h))
theorem affine_commutator_rho_add_central (x y : Fin n → ℝ) (w : Fin m → ℝ) : c.coordinateEmbedding2 x * (rhoLinear ℝ c y + zCombination ℝ c w) - (rhoLinear ℝ c y + zCombination ℝ c w) * c.coordinateEmbedding2 x =
    (2 : ℝ) • rhoLinear ℝ c (ad L ℝ x *ᵥ y) := by
  rw [double_eq_add, ← map_smul, commutator_rho_add_central, ad_eq_ad_linear, map_smul, smul_mulVec, map_smul, ad_eq_ad_linear]
theorem affine_commutator_rho (x y : Fin n → ℝ) : c.coordinateEmbedding2 x * rhoLinear ℝ c y - rhoLinear ℝ c y * c.coordinateEmbedding2 x = (2 : ℝ) • rhoLinear ℝ c (ad L ℝ x *ᵥ y) := by
  simpa using affine_commutator_rho_add_central c x y 0

theorem generated_lie_is_symplectic (locUnif : LocalUniformization) : Siegel2.IsSymplecticLieSubalgebra c.logHeight2 := fun A h => by
  obtain ⟨𝔰, h1, -⟩ := (locUnif g).2.1
  exact (h1 A).1 ((LieSubalgebra.lieSpan_le (K := 𝔰)).2 (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(h1 _).2 (c.hRhoSymp i), (h1 _).2 (c.le_span_of_integral_closure i)]) h)

theorem base_point_corresponds (l1 : coefficientNorm2) : c.Corresponds c.τ₀ J₀ :=
  ⟨⟨c.mem, _, spliceInputs_mem c J₀, c.hcLe2⟩, ((((l1 g).1 _ c.mem).2.2.2.2 _).1 c.hcLe2).symm⟩
theorem corresponds_of_matrix_eq (l1 : coefficientNorm2) {τ : CoordinateFamily g} {x : Fin n → ℝ} (h : τ ∈ siegelProof g) (e : hcLe2 τ = c.coordinateEmbedding2 x) : c.Corresponds τ x :=
  ⟨⟨h, _, spliceInputs_mem c x, (((l1 g).1 _ h).2.2.2.2 _).2 e.symm⟩, e⟩
variable {c}
theorem scaleFilter (locUnif : LocalUniformization) {τ : CoordinateFamily g} {x : Fin n → ℝ} (h : c.Corresponds τ x) : IsAdmissibleExtension c.logHeight2 τ := ⟨h.1.1, generated_lie_is_symplectic c locUnif, h.2 ▸ spliceInputs_mem c x⟩

theorem lie_intersection_eq_rho_ad_range (l1 : coefficientNorm2) {τ : CoordinateFamily g} {x : Fin n → ℝ} (h : c.Corresponds τ x) :
    project2 c.logHeight2 ⊓ anticommutingSubmodule τ = (ad L ℝ x).mulVecLin.range.map (rhoLinear ℝ c) := by
  have s := ((l1 g).1 τ h.1.1).1
  have hMemIff : ∀ A, A ∈ anticommutingSubmodule τ ↔ hcLe2 τ * A + A * hcLe2 τ = 0 := fun A => Iff.rfl
  rw [h.2] at s hMemIff
  refine Submodule.ext fun A => ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨y, w, e⟩ := (mem_real_span_iff_rho_add_central c A).1 a
    have e1 := affine_commutator_rho_add_central c x y w
    have e2 := affine_commutator_rho c x (ad L ℝ x *ᵥ y)
    have b' := eq_neg_of_add_eq_zero_right ((hMemIff A).1 b)
    rw [← e, b', sub_neg_eq_add, ← two_smul ℝ] at e1
    rw [← smul_right_injective _ two_ne_zero e1, mul_assoc, b', mul_neg, ← mul_assoc, s, sub_neg_eq_add, ← two_smul ℝ] at e2
    exact ⟨_, ⟨-(ad L ℝ x *ᵥ y), rfl⟩, by
      rw [mulVecLin_apply, mulVec_neg, map_neg, ← smul_right_injective _ two_ne_zero e2, neg_one_mul, neg_neg]⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨(mem_real_span_iff_rho_add_central c _).2 ⟨_, 0, ((congrArg _ (map_zero (zCombination ℝ c))).trans (add_zero _)).symm⟩,
      ((anticommutingSubmodule τ).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((hMemIff _).2 ?_)⟩
    rw [mulVecLin_apply, ← affine_commutator_rho, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s, mul_assoc (rhoLinear ℝ c y), s,
      neg_one_mul, mul_neg_one]
    abel

theorem right_independent_of_basis_change (l1 : coefficientNorm2) (locUnif : LocalUniformization) : RepresentationIdentities := fun g n m L J₀ c h => ⟨scaleFilter locUnif (base_point_corresponds c l1), base_point_corresponds c l1, by
  rw [hFinMod, lie_intersection_eq_rho_ad_range l1 (base_point_corresponds c l1), ← (Submodule.equivMapOfInjective _ (rho_linear_injective c) _).finrank_eq]; rfl, killing_det_ne_zero h, mem_lie_span_iff_rho_add_central c,
  fun R _ _ => ⟨rho_linear_injective c, (injective_iff_map_eq_zero (adLinear L R)).2 fun _ => eq_zero_of_ad_eq_zero h,
    fun x y => ⟨rho_linear_bracket c x y, ad_bracket_eq_commutator x y, killing_eq_trace_ad_mul x y, ad_skew_killing x⟩⟩⟩

end HermitianTransfer.B
