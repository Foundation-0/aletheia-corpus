/- Reading edition
Proves that matrices commuting with the adjoint action of a rational torus commute with a
fixing element θ, and deduces p-adic level-set elements commute with the image of θ.
-/

import P.PureShimura.G.GaloisTransportOfPeriodCoordinates
import P.PureShimura.W.WeightSupportedVectorsAndLeadingMinors
import P.PureShimura.P.ProfiniteLimitsOfIntegerSequences

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Y
open Matrix K A
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p n : ℕ} {𝔱 : RationalSubspace D.n} {X θ : SquareMatrix D.n ℚ}
theorem inv_mem_and_lie {l : ℕ} {H : Transfer4.WeightedLieData n l} {Λ : FiniteGrowthAlgebra.AuxVar2 l} (σ : FiniteGrowthAlgebra.Std H) {F : Type} [Field F] [CharZero F] {S : Subring F} {g : SquareMatrix n F}
    (h : g ∈ FiniteGrowthAlgebra.G H Λ S) : g⁻¹ ∈ FiniteGrowthAlgebra.G H Λ S ∧ Lie.isAutomorphismMatrix H.L g := by
  have γ : FiniteGrowthAlgebra.TaggedIndex H F := σ.hRelation3 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨g', a, b, -⟩ := γ.G_le_units h
  exact ⟨(inv_eq_right_inv b).symm ▸ a, γ.mem_lieAut_of_mem_G h⟩
theorem map_ad2 {R S : Type} [CommRing R] [CommRing S] (L : LieLattice2 n) (φ : R →+* S) (x : Vec2 n R) : (ad L R x).map φ = ad L S (φ ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem translate_eq_self {y : Vec2 D.n ℝ} (hy : y ∈ project2 𝔱) (h : ∀ a ∈ 𝔱, θ *ᵥ a = a) : translateWitt θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem span_le4 {W : Submodule ℂ (Vec2 D.n ℂ)} (h : ∀ a ∈ 𝔱, Rat.castHom ℂ ∘ a ∈ W) :
    Submodule.span ℂ (permutationTags '' (project2 𝔱 : Set (Vec2 D.n ℝ))) ≤ W := Submodule.span_le.2 (by
  rintro _ ⟨y, hy, rfl⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact (show Rat.castHom ℂ ∘ a = permutationTags (countable_algebraicClosure_rat a) from funext fun i => (Complex.ofReal_ratCast _).symm) ▸ h a ha
  | zero => exact (show 0 = permutationTags 0 from funext fun i => Complex.ofReal_zero.symm) ▸ W.zero_mem
  | add x y _ _ a b => exact (show permutationTags x + permutationTags y = permutationTags (x + y) from funext fun i => (Complex.ofReal_add _ _).symm) ▸ W.add_mem a b
  | smul c x _ a => exact (show (c : ℂ) • permutationTags x = permutationTags (c • x) from funext fun i => (Complex.ofReal_mul _ _).symm) ▸ W.smul_mem _ a)
theorem commute_of_commute_torus (g : DominatesLogIterates D 𝒞) (hX : ∀ a ∈ g.𝔱, X * ad D.L ℚ a = ad D.L ℚ a * X) (f : isFixedTorusConjugate D g.𝔱 θ) : X * θ = θ * X := by
  obtain ⟨s, u, -, l, t⟩ := g.model_bound_of_growth_and_coordinates
  obtain ⟨c, -, -, γ⟩ := s.exists_factorial_bound2
  obtain ⟨h, d, e, h0, -, sep⟩ := (γ c le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).reg2
  replace u := (isUnit_iff_isUnit_det _).1 u
  have key : ∀ {X : SquareMatrix D.n ℚ}, (∀ a ∈ g.𝔱, X * ad D.L ℚ a = ad D.L ℚ a * X) → ∀ i j, (g.P₀⁻¹ * (ratMatrixToComplex X * g.P₀)) i j ≠ 0 →
      g.H₀.wt i = g.H₀.wt j := fun {X} hX i j z => by_contra fun w => z (by
    have a : ratMatrixToComplex X * ad D.L ℂ (g.P₀ *ᵥ h) = ad D.L ℂ (g.P₀ *ᵥ h) * ratMatrixToComplex X :=
      span_le4 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (ratMatrixToComplex X) ∘ₗ L.adLinear D.L ℂ) (LinearMap.mulRight ℂ (ratMatrixToComplex X) ∘ₗ L.adLinear D.L ℂ))
        (fun a m => show ratMatrixToComplex X * ad D.L ℂ _ = ad D.L ℂ _ * ratMatrixToComplex X by
          rw [← map_ad2]; exact (rat_cast_int_matrix_mulVec _ _).symm.trans ((congrArg ratMatrixToComplex (hX a m)).trans (rat_cast_int_matrix_mulVec _ _))) (t h h0)
    have b : g.P₀⁻¹ * (ratMatrixToComplex X * g.P₀) * diagonal d = diagonal d * (g.P₀⁻¹ * (ratMatrixToComplex X * g.P₀)) := by
      rw [← e, ← nonsing_inv_mul_cancel_left _ (ad g.H₀.L ℂ h * _) u, ← Matrix.mul_assoc g.P₀, Matrix.mul_assoc, Matrix.mul_assoc, l,
        Matrix.mul_assoc _ g.P₀, mul_nonsing_inv_cancel_left _ _ u, ← Matrix.mul_assoc (ratMatrixToComplex X), a, Matrix.mul_assoc]
    have := congrFun₂ b i j
    rw [mul_diagonal, diagonal_mul] at this
    exact (sep i j w).mul_right_eq_zero.1 (by linear_combination -this))
  have k := key fun a m => by rw [f.1.1, f.2.2 a m]
  have col : ∀ i j, g.H₀.wt j = 0 → (g.P₀⁻¹ * (ratMatrixToComplex θ * g.P₀)) i j = (Pi.single j 1 : Vec2 D.n ℂ) i := fun i j z => by
    have : ratMatrixToComplex θ *ᵥ (g.P₀ *ᵥ Pi.single j 1) = g.P₀ *ᵥ Pi.single j 1 :=
      span_le4 (W := LinearMap.eqLocus (ratMatrixToComplex θ).mulVecLin LinearMap.id) (fun a m => funext fun i =>
        (RingHom.map_mulVec (Rat.castHom ℂ) θ a i).symm.trans (by rw [f.2.2 a m]; rfl))
        (t _ fun i w => Pi.single_eq_of_ne (fun e : i = j => w (e ▸ z)) _)
    have := congrFun (congrArg (g.P₀⁻¹ *ᵥ ·) this) i
    simp only [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
    rw [← this, mulVec_single_one]; rfl
  generalize hT : g.P₀⁻¹ * (ratMatrixToComplex θ * g.P₀) = T at k col
  have dg : T = diagonal fun i => T i i := Matrix.ext fun i j => by
    by_cases c : i = j
    · rw [c, diagonal_apply_eq]
    rw [diagonal_apply_ne _ c]
    exact by_contra fun z => c (g.H₀.one i j (k i j z) fun w => z (by rw [col i j (k i j z ▸ w), Pi.single_eq_of_ne c]))
  have : g.P₀⁻¹ * (ratMatrixToComplex X * g.P₀) * T = T * (g.P₀⁻¹ * (ratMatrixToComplex X * g.P₀)) := Matrix.ext fun i j => by
    rw [dg, mul_diagonal, diagonal_mul]
    by_cases z : (g.P₀⁻¹ * (ratMatrixToComplex X * g.P₀)) i j = 0
    · rw [z, mul_zero, zero_mul]
    by_cases w : g.H₀.wt i = 0
    · rw [col i i w, col j j (key hX i j z ▸ w), Pi.single_eq_same, Pi.single_eq_same, mul_comm]
    · rw [g.H₀.one i j (key hX i j z) w, mul_comm]
  have := congrArg (g.P₀ * · * g.P₀⁻¹) this
  simp only [← hT, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, Matrix.mul_one, ← rat_cast_int_matrix_mulVec] at this
  exact Matrix.map_injective Rat.cast_injective this
theorem map_mul_cast (φ : HasBoundedProjectiveCoords p →ₗ[ℚ] ℚ) (α : SquareMatrix n ℚ) (u : SquareMatrix n (HasBoundedProjectiveCoords p)) : (auxWidth p α * u).map φ = α * u.map φ ∧ (u * auxWidth p α).map φ = u.map φ * α := by
  have : ∀ i j w, φ (auxWidth p α i j * w) = α i j * φ w := fun i j w => by
    rw [← smul_eq_mul (α i j), ← map_smul]; exact congrArg φ (funext fun q => (Rat.smul_def _ _).symm)
  exact ⟨Matrix.ext fun i j => by simp only [map_apply, mul_apply, map_sum, this],
    Matrix.ext fun i j => by
      simp only [map_apply, mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, this, mul_comm]⟩
theorem integral_of_monic_relation {v : normProduct.Place2 p} {m h} (t : normProduct.DiagonalTorsion v 𝔱 m h θ) : isFixedTorusConjugate D 𝔱 θ := let ⟨⟨_, k⟩, f, _⟩ := t
  ⟨k.2.1, (isUnit_det_of_right_inverse (admissible_mul_inv k)).ne_zero, f⟩
theorem commute_padic_torus_element [Fact p.Prime] (h3 : 3 < p) (hAux45 : StabilizerFixesCentralizerModLevel) (g : DominatesLogIterates D 𝒞) {u : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {τ} (h : IsTaggedLimit 𝒞 D.y₀ D.y₀ u τ) (f : isFixedTorusConjugate D g.𝔱 θ) :
    u * auxWidth p θ = auxWidth p θ * u := by
  obtain ⟨-, w, m, l⟩ := h
  refine sub_eq_zero.1 (Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  have := commute_of_commute_torus g (X := u.map φ) (fun a ha => ?_) f
  · rw [← (map_mul_cast φ θ u).1, ← (map_mul_cast φ θ u).2] at this
    rw [Matrix.sub_apply, map_sub]
    exact sub_eq_zero.2 (congrFun₂ this i j)
  obtain ⟨d, A, -, d0, e, -⟩ := LinearGroup.exists_common_denominator_vec a a
  have z : (ad D.L ℤ A).map (Int.cast : ℤ → ℚ) = (d : ℚ) • ad D.L ℚ a := (map_ad2 D.L (Int.castRingHom ℚ) A).trans (by
    rw [← L.ad_smul, ← e]; rfl)
  have y : ad D.L ℝ D.y₀ *ᵥ countable_algebraicClosure_rat (matrixCentralizer A) = 0 := by
    rw [L.ad_mul_vec_antisymm, neg_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer A))).mulVecLin)).2 ?_ g.hundred_le_lam.1.2.2
    rintro _ ⟨b, hb, rfl⟩
    refine funext fun i => ?_
    have := RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ (matrixCentralizer A)) b i
    rw [(g.hundred_le_lam.2.1 _).1 (e ▸ g.𝔱.smul_mem _ ha) b hb, map_ad2] at this
    exact this.symm.trans (map_zero _)
  rw [← (map_mul_cast φ _ u).1, ← (map_mul_cast φ _ u).2, intertwine_of_shared_interval h3 ⟨d, _, _, d0, z, z, fun N n0 => sameValueAt_iff_zmod_map.2 ?_⟩ l l]
  rw [sameValueAt_iff_zmod_map.1 (((𝒞.wf _ _ _ _ m).2.2.2.2 N n0 A).1), map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply _ (ad _ _ _),
    map_ad2, map_ad2]
  exact congrArg (ad D.L _ · * _) (funext fun i => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).2 (hAux45 D 𝒞 τ _ w m A y N i n0)).symm)

end PureShimura2.LatticeModel.Y
