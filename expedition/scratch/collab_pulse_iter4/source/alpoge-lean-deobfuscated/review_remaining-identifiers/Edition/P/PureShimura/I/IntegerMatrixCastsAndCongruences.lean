/- Reading edition
Proves ring compatibility of casting integer matrices to rationals, identity reindexing,
congruence subgroup elements from homomorphisms, and existence of inverse basis changes
with controlled denominators.
-/

import P.PureShimura.M.ModelValuationInterfaceStatements
import P.PureShimura.I.InverseGaloisMatchingProperties
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.A.ArithmeticAutomorphismsOfDomain

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.firstRadius
open Matrix PureShimura2.L PureShimura2.LinearGroup
open W (reindexRat)
variable {D D' : Datum2} {l m n : ℕ}

def c (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast
theorem mul_mem_descends (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ) : c (A * B) = c A * c B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem cast_add5 (A B : Matrix (Fin m) (Fin n) ℤ) : c (A + B) = c A + c B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem cast_sub3 (A B : Matrix (Fin m) (Fin n) ℤ) : c (A - B) = c A - c B := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem cast_smul2 (k : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) : c (k • A) = (k : ℚ) • c A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem cast_one7 : c (1 : SquareMatrix n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem exists_eq_add_smul_of_congr {N : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} (h : sameValueAt N A B) : ∃ R, A = B + (N : ℤ) • R := by
  choose R hR using h
  exact ⟨of R, sub_eq_iff_eq_add'.1 (Matrix.ext hR)⟩
theorem sameValueAt_iff_map_eq {N : ℕ} {A B : SquareMatrix n ℤ} : sameValueAt N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem reindex_mul (α : Matrix (Fin l) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) (y : Vec2 n ℝ) : reindexRat (α * β) y = reindexRat α (reindexRat β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem reindex_one (y : Vec2 n ℝ) : reindexRat (1 : SquareMatrix n ℚ) y = y := (congrArg (· *ᵥ y) realMatrix_one).trans (one_mulVec y)
theorem exists_congruence_element_of_hom {M : ℕ} (d : 3 ∣ M) {A : SquareMatrix D.n ℤ} (g : sameValueAt M A 1) (h : D.Hom D (c A)) : ∃ γ ∈ D.level2 M, ∀ y, act2 γ y = reindexRat (c A) y := by
  have e : realMatrix (c A) = A.map (Int.cast : ℤ → ℝ) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have d0 : A.det ≠ 0 := fun z => by
    have := congrArg det (sameValueAt_iff_map_eq.1 (sameValueAt_of_dvd d g))
    rw [← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact zero_ne_one this
  have r : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D (A.map (Int.cast : ℤ → ℝ)) := ⟨⟨((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 d0)).isUnit, e ▸ realMatrix_mul_ad_eq_ad_mul h⟩,
    e ▸ (h.2 : ∀ y ∈ D.X, realMatrix (c A) *ᵥ y ∈ D.X)⟩
  have k := congrArg det (harm.killingMatrix2 r.1.2 (mul_nonsing_inv _ r.1.1))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero D.mem)] at k
  have u : IsUnit A.det := IsUnit.of_mul_eq_one A.det (Int.cast_injective (α := ℝ) (by
    rw [Int.cast_mul, Int.cast_det, Int.cast_one]; exact k))
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : SquareMatrix D.n ℤ →+* SquareMatrix D.n ℝ) := Matrix.map_injective Int.cast_injective
  refine ⟨⟨A, A⁻¹, mul_nonsing_inv _ u, nonsing_inv_mul _ u⟩, Subgroup.subset_closure ⟨⟨fun x => inj ?_, Set.Subset.antisymm
    (Set.image_subset_iff.2 r.2) fun x hx => ⟨_, (EntrywiseAnalyticAt.P.inv_of_admissible r).2 x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (mul_nonsing_inv _ r.1.1)).trans (one_mulVec x))⟩⟩, g⟩, fun y => (congrArg (· *ᵥ y) e).symm⟩
  rw [map_mul, map_mul, ← EntrywiseAnalyticAt.Y.ad_intCast3, ← EntrywiseAnalyticAt.Y.ad_intCast3]
  exact (r.1.2 _).trans (congrArg (fun v => ad D.L ℝ v * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) _ x i).symm))

variable (D D') in
structure RationalIsomorphismData (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (α' : Matrix (Fin D.n) (Fin D'.n) ℚ) (q : ℕ) : Prop where
  hom : D.Hom D' α ∧ D'.Hom D α'
  inv : α * α' = 1 ∧ α' * α = 1
  den : ∃ (a a' : ℕ), ∃ A A', c A = (a : ℚ) • α ∧ c A' = (a' : ℚ) • α' ∧ q = a * a'
variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ} {q : ℕ}
theorem RationalIsomorphismData.symm (h : RationalIsomorphismData D D' α α' q) : RationalIsomorphismData D' D α' α q :=
  ⟨h.hom.symm, h.inv.symm, let ⟨a, a', A, A', e, e', f⟩ := h.den; ⟨a', a, A', A, e', e, f.trans (mul_comm _ _)⟩⟩
theorem exists_inverse_bi_invariant (h : D.EquivariantBasisChanges D' α) {N : ℕ} (d : ∀ i k, (α i k).den ∣ N) : ∃ α', RationalIsomorphismData D D' α α' (N ^ 2 * (killingMatrix2 D.L ℤ).det.natAbs) := by
  have sj := (basis_change_bijective_surjective h).2
  obtain ⟨n, L, y₀, p⟩ := D
  obtain ⟨n', L', hLSpec, p'⟩ := D'
  obtain ⟨rk, rfl : n = n', h⟩ := h
  change SquareMatrix n ℚ at α
  have u : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (rk.symm.trans (rank_eq_finrank_span_cols _)))))
  have i := mul_nonsing_inv α u
  have i' := nonsing_inv_mul α u
  have a : ∀ x, ad L' ℚ (α *ᵥ x) = α * ad L ℚ x * α⁻¹ := fun x => by
    rw [show α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α from h.1 x, mul_assoc, i, mul_one]
  have k : αᵀ * (killingMatrix2 L' ℚ * α) = killingMatrix2 L ℚ := matrix_ext_of_dot_mul_vec fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, a, a, mul_assoc α, mul_assoc α,
      trace_mul_comm]
    simp only [mul_assoc, i', mul_one]
    rw [← mul_assoc α⁻¹, i', one_mul]
  choose A hA using fun i k => show ∃ z : ℤ, (z : ℚ) = N * α i k from let ⟨t, e⟩ := d i k
    ⟨(α i k).num * t, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]⟩
  have eA : c (of A) = (N : ℚ) • α := Matrix.ext hA
  obtain ⟨s, hs⟩ : (killingMatrix2 L ℤ).det ∣ (killingMatrix2 L ℤ).det.natAbs := Int.dvd_natAbs.2 dvd_rfl
  refine ⟨α⁻¹, ⟨h, fun x => ?_, fun x hx => ?_⟩, ⟨i, i'⟩, N, N * (killingMatrix2 L ℤ).det.natAbs, _, s • ((killingMatrix2 L ℤ).adjugate * ((of A)ᵀ * killingMatrix2 L' ℤ)),
    eA, ?_, by rw [sq, mul_assoc]⟩
  · have := a (α⁻¹ *ᵥ x)
    rw [mulVec_mulVec, i, one_mulVec] at this
    show α⁻¹ * ad L' ℚ x = ad L ℚ (α⁻¹ *ᵥ x) * α⁻¹
    rw [this, ← mul_assoc, ← mul_assoc, i', one_mul]
  · obtain ⟨y, hy, rfl⟩ := sj hx
    exact Set.mem_of_eq_of_mem ((reindex_mul α⁻¹ α y).symm.trans (by rw [i', reindex_one])) hy
  have hTransposeConj : αᵀ * c (killingMatrix2 L' ℤ) = c (killingMatrix2 L ℤ) * α⁻¹ := by
    rw [show c (killingMatrix2 L ℤ) = αᵀ * (c (killingMatrix2 L' ℤ) * α) from k.symm, mul_assoc, mul_assoc, i, mul_one]
  show c (s • ((killingMatrix2 L ℤ).adjugate * ((of A)ᵀ * killingMatrix2 L' ℤ))) = ((N * (killingMatrix2 L ℤ).det.natAbs : ℕ) : ℚ) • α⁻¹
  rw [cast_smul2, mul_mem_descends, mul_mem_descends, show c (of A)ᵀ = (N : ℚ) • αᵀ from congrArg transpose eA, smul_mul_assoc, hTransposeConj, mul_smul_comm, ← mul_assoc, ← mul_mem_descends,
    adjugate_mul, cast_smul2, cast_one7, smul_mul_assoc, one_mul, Nat.cast_mul, ← Int.cast_natCast (killingMatrix2 L ℤ).det.natAbs, hs, Int.cast_mul]
  module

theorem move (fn : GaloisTransportOfHomomorphisms) (b : RationalIsomorphismData D D' α α' q) {C : D.ThetaFamilyData} (C' : D'.ThetaFamilyData) {M L : ℕ} (p : 0 < M) (d : 3 ∣ M) (hLPos9 : 0 < L) (coordWeight : q * M ∣ L)
    {σ : ℂ ≃+* ℂ} (z : σ (C'.ζ M) = C'.ζ M) {y y' u} (m : C.GaloisCompatibleData σ y y' u) (g : sameValueAt L (u L) 1) :
    Siegel2.F.GaloisRelated D'.X (C'.θ M) σ (reindexRat α y) (reindexRat α y') := by
  have w := C.wf _ _ _ _ m
  obtain ⟨x, v, m', g'⟩ := (C'.ex M σ p d z).1 _ (b.hom.1.2 y w.1)
  obtain ⟨β, J, ⟨t, A, B, t0, hA, hB, l⟩, rfl⟩ := fn D D' C C' σ α y y' x u v b.hom.1 m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have hProdPos := Nat.mul_pos t0 hLPos9
  have c1 : sameValueAt L (u' (t * L)) 1 := by
    have := sameValueAt_mul2 (congr_refl2 (A := u' (t * L))) (sameValueAt_trans (sameValueAt_symm (w.2.2.2.1 _ _ hProdPos (dvd_mul_left L t))) g)
    rw [mul_one] at this
    exact sameValueAt_trans (sameValueAt_symm this) (sameValueAt_of_dvd (dvd_mul_left _ _) (e _ hProdPos))
  obtain ⟨T, e1⟩ := exists_eq_add_smul_of_congr c1
  have e2 := sameValueAt_trans (sameValueAt_symm ((C'.wf _ _ _ _ m').2.2.2.1 M _ hProdPos (((dvd_mul_left M q).trans coordWeight).mul_left t))) g'
  obtain ⟨R', hRPrimeEq⟩ := exists_eq_add_smul_of_congr (congr_one_mul_comm (e _ hProdPos))
  obtain ⟨R, hREq⟩ := exists_eq_add_smul_of_congr (l _ hProdPos)
  generalize v (t * L) = V at e2 hREq
  have hLinearEq : V * A * u' (t * L) - ((t * L : ℕ) : ℤ) • (R * u' (t * L) + B * R') = B := by
    rw [hREq, Matrix.add_mul, Matrix.mul_assoc B, hRPrimeEq, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  generalize R * u' (t * L) + B * R' = Y at hLinearEq
  have hRatEq : c V * α * c (u' (t * L)) - (L : ℚ) • c Y = β := smul_right_injective _ (Nat.cast_ne_zero.2 t0.ne' : (t : ℚ) ≠ 0) (by
    have := congrArg c hLinearEq
    rw [cast_sub3, mul_mem_descends, mul_mem_descends, cast_smul2, show c A = _ from hA, show c B = _ from hB, Matrix.mul_smul, Matrix.smul_mul, Int.cast_natCast,
      Nat.cast_mul, mul_smul, ← smul_sub] at this
    exact this)
  obtain ⟨a, a', A₀, A₁, hDenSpec, f1, rfl⟩ := b.den
  obtain ⟨k, hk⟩ := coordWeight
  have hScaledEq : c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁))) = β * α' := by
    rw [← hRatEq, e1]
    simp only [cast_add5, cast_sub3, cast_smul2, mul_mem_descends, cast_one7, hDenSpec, f1, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, b.inv.1, hk]
    push_cast
    module
  obtain ⟨γ, g1, g2⟩ := exists_congruence_element_of_hom d (sameValueAt_trans (fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl) e2) (by
    rw [hScaledEq]
    exact ⟨fun x => by rw [Matrix.mul_assoc, b.hom.2.1, ← Matrix.mul_assoc, J.1, Matrix.mul_assoc, mulVec_mulVec], fun x hx =>
      Set.mem_of_eq_of_mem (reindex_mul β α' x) (J.2 _ (b.hom.2.2 x hx))⟩ :
        D'.Hom D' (c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁)))))
  have h1 := b.hom.1.2 y' w.2.1
  obtain ⟨h0, h2, s, s0, hs⟩ := (C'.ex M σ p d z).2 _ _ _ m' g'
  obtain ⟨s', s1, hs'⟩ := ((C'.base M p d).1.sep _ h1 _ h2).2 ⟨γ, g1, ((g2 (reindexRat α y')).trans (by
    rw [hScaledEq, ← reindex_mul, Matrix.mul_assoc, b.inv.2, Matrix.mul_one]; rfl)).symm⟩
  exact ⟨h0, h1, s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul]; exact (eq_inv_smul_iff₀ s1).2 (hs'.symm.trans hs)⟩

end PureShimura2.ModelValuationsAndHeights.firstRadius
