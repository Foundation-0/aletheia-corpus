/- Reading edition
Characterises the image of the generic fibre under a frame as the kernel of an adjoint
action intersected with a compatibility locus, and relates frame coordinates to normalised
theta values.
-/

import P.PureShimura.A.AdaptedChartsAndWeightLoci

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.GradientModel
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.L PureShimura2.TangentSymplecticCorrespondence.Q Filter Topology
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Lie (isAutomorphismMatrix)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : TaggedSlotIndex} {E : Frame2 s D} {q c : SquareMatrix s.s.N ℂ} {x y : Vec2 D.n ℝ} {Z a z : Vec2 s.s.N ℂ} {Λ : FiniteGrowthAlgebra.AuxVar2 s.l}
  {U : RationalSubspace D.n} {t : Vec2 D.n ℤ} {N M : ℕ} {θ : SquareMatrix D.n ℚ} {K : IntermediateField ℚ ℂ} {g : normProduct.GlobalChartModel C s.s K N} {ξ : g.R →+* ℂ}

theorem norm_charpoly_root_le {n : ℕ} {A B : SquareMatrix n ℚ} (h : B ∈ Algebra.adjoin ℚ {A}) {l r : ℚ} (k : ∀ a, A *ᵥ a = l • a → B *ᵥ a = r • a)
    (o : Fin n → ∃ a ≠ 0, A *ᵥ a = l • a) {F : Type} [Field F] [CharZero F] {m : ℕ} {E : Matrix (Fin m) (Fin n) F} {A' : SquareMatrix m F}
    (c : ∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) {a} (e : A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a) : E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
  obtain ⟨r', h⟩ : ∃ r : ℚ, ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (E : Matrix (Fin m) (Fin n) F) (A' : SquareMatrix m F),
      (∀ a, E *ᵥ A.map Rat.cast *ᵥ a = A' *ᵥ E *ᵥ a) → ∀ a, A' *ᵥ E *ᵥ a = (l : F) • E *ᵥ a → E *ᵥ B.map Rat.cast *ᵥ a = (r : F) • E *ᵥ a := by
    clear k
    induction h using Algebra.adjoin_induction with
    | mem x e => exact ⟨l, fun F _ _ m E A' c a h => by rw [show x = A from e, c, h]⟩
    | algebraMap r => exact ⟨r, fun F _ _ m E A' c a h => by
        rw [← mulVec_smul, algebraMap_eq_diagonal, diagonal_map Rat.cast_zero]
        exact congrArg _ (funext fun i => mulVec_diagonal _ _ i)⟩
    | add x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r + r', fun F _ _ m E A' c a h => by
        rw [Matrix.map_add _ Rat.cast_add, add_mulVec, mulVec_add, u F m E A' c a h, v F m E A' c a h, Rat.cast_add, add_smul]⟩
    | mul x y _ _ u v => exact u.elim fun r u => v.elim fun r' v => ⟨r * r', fun F _ _ m E A' c a h => by
        have v := v F m E A' c a h
        rw [show (x * y).map Rat.cast = x.map Rat.cast * y.map Rat.cast from Matrix.map_mul (f := Rat.castHom F), ← mulVec_mulVec,
          u F m E A' c _ (by rw [v, mulVec_smul, h, smul_comm]), v, smul_smul, Rat.cast_mul]⟩
  obtain i | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin n)
  · rw [← mulVec_smul]; exact congrArg _ (Subsingleton.elim _ _)
  obtain ⟨b, hB, u⟩ := o i
  have := h ℚ n 1 A (fun a => by rw [one_mulVec, one_mulVec]; rfl) b (by rwa [one_mulVec])
  rw [one_mulVec, one_mulVec] at this
  exact smul_left_injective ℚ hB (this.symm.trans (k b u)) ▸ h F m E A' c a e
theorem scaleFilter (F : Type) [Field F] [CharZero F] (t : Vec2 D.n ℤ) : (ad D.L ℚ (matrixCentralizer t)).map Rat.cast = ad D.L F fun i => t i := by
  ext; simp [ad, Matrix.sum_apply, matrixCentralizer]
theorem ad_mulVec_centralizer_eq_zero (G : GeneralPosition2 D U t y) : ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 := by
  rw [ad_mul_vec_antisymm, neg_eq_zero, show countable_algebraicClosure_rat (matrixCentralizer t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← scaleFilter]
  refine (Submodule.span_le (p := LinearMap.ker (mulVecLin _))).2 ?_ G.1.2.2
  rintro _ ⟨b, m, rfl⟩
  exact funext fun i => ((Rat.castHom ℝ).map_mulVec _ b i).symm.trans (by rw [G.2.2.1 b m]; simp)
theorem evaluation_eq_and_mem_of_height_bounds (p : productCoeff s E 0 y) (h : q * E = c * E) : q = c := by
  obtain ⟨S, u⟩ := (productCoeff_zero_iff2.1 p).2.1
  exact Matrix.ext_of_mulVec_single fun i => by rw [← u.e_mul_s_mul (Pi.single i 1), mulVec_mulVec, h, ← mulVec_mulVec]
theorem exceptionRateNNReal (T : thetaChar D t θ M) (p : productCoeff s E 0 y) (h : ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0) : translateWitt θ y = y ∧ ∃ c, isAutomorphismMatrix s.H.L c ∧ isWeightTriangular s.H s.μ c ∧
    E * ratMatrixToComplex θ = c * E ∧ ∀ z, ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ↔ (c - 1) *ᵥ z = 0 := by
  obtain ⟨hLeft, hRight⟩ := T.2.2 1 one_pos
  rw [pow_one] at hLeft hRight
  have o : Fin D.n → ∃ a ≠ 0, ad D.L ℚ (matrixCentralizer t) *ᵥ a = 0 := fun i => (eq_or_ne (matrixCentralizer t) 0).elim
    (fun e => ⟨Pi.single i 1, by simp, by rw [e, ad_zero, zero_mulVec]⟩) fun e => ⟨_, e, ad_mulVec_self _⟩
  have e1 := @norm_charpoly_root_le _ _ _ T.2.1 0 1 (fun a => by simpa using (hRight a).2) (by simpa using o)
  have e2 := @norm_charpoly_root_le _ _ _ hLeft 1 0 (fun a => by simpa using (hRight a).1) (by simpa [hRight] using o)
  have f : translateWitt θ y = y := by
    simpa [translateWitt] using e1 (E := 1) (a := y) (fun a => (one_mulVec _).trans (congrArg _ (one_mulVec a).symm)) (by
      rw [ad_mul_vec_antisymm, neg_eq_zero, show countable_algebraicClosure_rat (matrixCentralizer t) = fun i => (t i : ℝ) from funext fun i => Rat.cast_intCast _, ← scaleFilter] at h
      simpa using h)
  have f' : translateWitt θ⁻¹ y = y := by rw [← f, ← rational_action_mul, admissible_inv_mul T.1, rational_action_one, f]
  obtain ⟨c, c1, c2, hC⟩ := exists_automorphism_of_frames p (f' ▸ frame_isogeny_translate (E' := E * ratMatrixToComplex θ) p (admissible_inv T.1) (by
    rw [Matrix.mul_assoc, ← PureShimura2.LatticeModel.K.rat_cast_int_matrix_mulVec, admissible_mul_inv T.1, PureShimura2.LatticeModel.K.rat_cast_single_one, Matrix.mul_one]))
  obtain ⟨S, u⟩ := (productCoeff_zero_iff2.1 p).2.1
  refine ⟨f, c, c1, c2, hC, fun z => ?_⟩
  rw [← u.e_mul_s_mul z, sub_mulVec, sub_eq_zero, one_mulVec]
  have hComm : ∀ a, E *ᵥ ratMatrixToComplex θ *ᵥ a = c *ᵥ E *ᵥ a := fun a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) hC).trans (mulVec_mulVec _ _ _).symm)
  exact ⟨fun b => (hComm _).symm.trans ((e1 (fun a => scaleFilter ℂ t ▸ u.ad_intertwine3 _ a) (b.trans (by simp))).trans (by simp)), fun b =>
    (u.ad_intertwine3 _ _).symm.trans (scaleFilter ℂ t ▸ (e2 hComm (b.trans (by simp))).trans (by simp))⟩
theorem mem_image_iff_mulVec_mem_perm (A : IsAdaptedChartData s U t y Λ (q * E)) (u : isAutomorphismMatrix s.H.L q) : z ∈ E.mulVec '' compatibleVectors D U t y ↔ q *ᵥ z ∈ perm2 s Λ := by
  rw [← A.2.2]
  exact exists_congr fun b => and_congr_right fun _ => by rw [← mulVec_mulVec, (mulVec_injective_of_isUnit u.1).eq_iff]
theorem mem_span_iff2 (gt : WeightSupportKernelCharacterization) (A : IsAdaptedChartData s U t y Λ (q * E)) (u : isAutomorphismMatrix s.H.L q) : z ∈ E.mulVec '' compatibleVectors D U t y ↔
    ad s.H.L ℂ (E *ᵥ fun i => t i) *ᵥ z = 0 ∧ compatLocus s Λ (q *ᵥ z) := by
  rw [mem_image_iff_mulVec_mem_perm A u, gt D s U t y Λ _ A, ← mulVec_mulVec, ← harm.monoElt u.2, (mulVec_injective_of_isUnit u.1).eq_iff' (mulVec_zero q)]
theorem productCoeff_zero_of_on (h : g.On2 ξ y E) : productCoeff s E 0 y := ⟨(g.fr _ _ _ h).1, by rw [neg_zero, exp_zero2, Matrix.one_mul]; exact (g.fr _ _ _ h).2.1⟩
theorem first_index_card_le_two_pow_T (C : D.ThetaFamilyData) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem theta_ne_zero_and_coord_ratio (h : g.On2 ξ y E) : C.θ 3 y g.i ≠ 0 ∧ ∀ j, ξ (g.f j) = C.θ 3 y j / C.θ 3 y g.i :=
  have k := g.fr _ _ _ h
  have n : C.θ 3 y g.i ≠ 0 := fun e => (first_index_card_le_two_pow_T C).model.ne y k.1 (funext fun j => by rw [← k.2.2.1 j, e, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n (k.2.2.1 j)⟩
theorem preserving_top_of_ad (h : isAutomorphismMatrix s.H.L q) : isLatticeAutomorphism s.H ⊤ q := ⟨h, fun _ _ _ => trivial⟩

end PureShimura2.TangentSymplecticCorrespondence.GradientModel
