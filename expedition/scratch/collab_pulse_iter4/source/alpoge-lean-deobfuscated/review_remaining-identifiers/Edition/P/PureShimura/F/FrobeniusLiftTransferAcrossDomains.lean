/- Reading edition
Shows p-th root closedness passes from maximal ideals and along saturated maps, tracks
split heights under parallel transport and Frobenius gauges, and assembles these into a
transfer statement across domains.
-/

import P.PureShimura.F.FrobeniusTwistFunctoriality
import P.PureShimura.F.FrobeniusStepCongruence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : Transfer4.WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A R : Type} [CommRing A] [CommRing R]
  {φ : A →+* A} {G G' G₁ subgroupB Γ c c' s : SquareMatrix n A}
theorem TaggedIndex.low (E : TaggedIndex H μ A) (P : TorsionApproximation p A) (L' : Lift p φ) (r : IsPthRootClosed p A) (w₁ : HasIndexFactorization p H μ Λ G₁) (w : HasIndexFactorization p H μ Λ G) (h : Intertwining2 φ G₁ G c)
    (i j : Fin n) (q : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : (p : A) ∣ c i j := reduce2 L' r (by
  obtain ⟨g, -, rfl⟩ := w
  obtain ⟨g₀, g1, rfl⟩ := w₁
  have e : hCofWeight p H μ A * (g * c * g₀⁻¹) = c.map φ * hCofWeight p H μ A := by
    rw [← mul_assoc, ← mul_assoc, h, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (bounded_det2 g1)]
  have e := congrFun₂ e i j
  have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
  obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt i ⬝ᵥ μ).toNat = (1 - H.wt j ⬝ᵥ μ).toNat + (d + 1) :=
    ⟨(H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ - 1).toNat, by omega⟩
  rw [hCofWeight, diagonal_mul, mul_diagonal, hd, pow_add, mul_assoc, mul_comm (c.map φ i j), pow_succ', mul_assoc] at e
  exact ⟨_, ((P.1.pow _).left e).symm⟩)
theorem TaggedIndex.isUnit_of_commutesWithCalc (E : TaggedIndex H μ A) (P : TorsionApproximation p A) (L' : Lift p φ) (r : IsPthRootClosed p A) (w₁ : HasIndexFactorization p H μ Λ G₁) (w : HasIndexFactorization p H μ Λ G) (h : Intertwining2 φ G₁ G c)
    (a : IsUnit c.det) (u : IsUnit (weightOneMinor H μ G)) : IsUnit (weightOneMinor H μ G₁) := by
  have z : ∀ v, (p : A) ∣ v → Ideal.Quotient.mk (Ideal.span {(p : A)}) v = 0 := fun v d =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 d)
  have m := fun M => weightMinor_mul (H := H) (μ := μ) (X' := M) (Y := c.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) fun j b s t =>
    z _ (E.low P L' r w₁ w h j b (by have := abs_le.1 (E.w j); omega))
  have e := congrArg (fun M => weightOneMinor H μ (M.map (Ideal.Quotient.mk (Ideal.span {(p : A)})))) h
  have o := m (c⁻¹.map (Ideal.Quotient.mk _))
  rw [← Matrix.map_mul, nonsing_inv_mul _ a, map_det3, weightOneMinor, submatrix_one _ Subtype.val_injective, det_one, map_one] at o
  obtain ⟨g, -, rfl⟩ := w₁
  simp only [Matrix.map_mul (L := G), Matrix.map_mul (L := c.map φ), m] at e
  rw [weightMinor_mul (Y := (hCofWeight p H μ A * g).map (Ideal.Quotient.mk _)) fun j b s t => z _ (by
    have := abs_le.1 (E.w j)
    rw [hCofWeight, diagonal_mul]; exact (dvd_pow_self _ (by omega)).mul_right _), map_det3 (G := _ * g)] at e
  exact det_unit_and_eq_inv_mul_vec ((Ideal.span_singleton_le_iff_mem _).2 (base_scale_input P)) (isUnit_of_mul_isUnit_right
    (e ▸ (hMapEq12 u _).mul (isUnit_of_mul_isUnit_right (o ▸ isUnit_one))))
theorem conj {ψ : FormalCoordinateData m A →+* FormalCoordinateData m A} (e : ψ.comp C = C.comp φ) (a : isLatticeAutomorphism H Λ c) (a' : isLatticeAutomorphism H Λ c') (b : isLatticeAutomorphism H Λ s)
    (d : c * hCofWeight p H μ A = hCofWeight p H μ A * s) (h : Intertwining2 φ G₁ G c) (h' : Intertwining2 φ subgroupB G' c') {U U' V : SquareMatrix n (FormalCoordinateData m A)}
    (q : LocalModelGrowth p H μ Λ ψ G G' Γ U U' V) : ∃ S S', LocalModelGrowth p H μ Λ ψ G₁ subgroupB (c'⁻¹ * Γ * c) S S' ((c'.map C)⁻¹ * V * c.map C) ∧
      Intertwining2 ψ S U (c.map C) ∧ Intertwining2 ψ S' U' (c'.map C) := by
  obtain ⟨g, α, α', β, β', rfl, k, e1, e2, rfl, hQCond, rfl⟩ := q
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at k
  have as : ∀ {a b c d : SquareMatrix n (FormalCoordinateData m A)}, a * b = c * d → ∀ X, a * (b * X) = c * (d * X) := fun e X => by rw [← mul_assoc, e, mul_assoc]
  have t : ∀ (u : SquareMatrix n (FormalCoordinateData m A)) (c : SquareMatrix n A), isLatticeAutomorphism H Λ c → isLatticeAutomorphism H Λ u ∧ u.map constantCoeff = 1 →
      isLatticeAutomorphism H Λ ((c.map C)⁻¹ * u * c.map C) ∧ ((c.map C)⁻¹ * u * c.map C).map constantCoeff = 1 := fun u c a b =>
    ⟨bounded_mul4 (bounded_mul4 (nonsing_inv (map_ringHom2 a _)) b.1) (map_ringHom2 a _), by
      rw [Matrix.map_mul, Matrix.map_mul, b.2, mul_one, ← inv_map (bounded_det2 a)]; exact nonsing_inv_mul _ (bounded_det2 a)⟩
  have d0 := congrArg (·.map φ) d
  have d1 := congrArg (·.map (C : A →+* FormalCoordinateData m A)) d
  have d2 := congrArg (·.map ψ) d1
  have d3 : (s.map φ).map C = (s.map C).map ψ := (congrArg (fun f : A →+* FormalCoordinateData m A => s.map f) e).symm
  have hInvMulEq := (nonsing_inv_mul_cancel_left _ _ (bounded_det2 (map_ringHom2 (map_ringHom2 a' C) ψ))).symm.trans (congrArg (_ * ·) (commutesWithCalc_map h' C e).symm)
  simp only [Matrix.map_mul, pScaling_map] at d0 d1 d2
  have hAsE2 := as e2
  simp only [mul_assoc] at hAsE2
  refine ⟨_, ((c'.map C).map ψ)⁻¹ * U' * c'.map C, ⟨(s.map φ)⁻¹ * g * c, _, _, _, _, (map_ringHom2 a φ).1.1.mul_left_cancel (by
    rw [← h, ← mul_assoc, d0, mul_assoc _ (s.map φ), mul_assoc _ g, mul_assoc _ g, mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 b φ))]),
    Set.forall_mem_insert.2 ⟨t _ c a k.1, Set.forall_mem_insert.2 ⟨t _ c' a' k.2.1, Set.forall_mem_insert.2 ⟨t _ s b k.2.2.1,
      Set.forall_mem_singleton.2 (t _ c' a' k.2.2.2)⟩⟩⟩, ?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩ <;>
  simp only [Intertwining2, Matrix.map_mul, inv_map (bounded_det2 a'), inv_map (bounded_det2 (map_ringHom2 b φ)), inv_map (bounded_det2 (map_ringHom2 b C)), d3, hInvMulEq, Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv _ (bounded_det2 (map_ringHom2 (map_ringHom2 b C) ψ)), mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 a C)),
    mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 a' C)), mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 b C)),
    mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 (map_ringHom2 b C) ψ)), mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 (map_ringHom2 a' C) ψ)),
    as e1, hAsE2, as hQCond, d1, as d1, as d2]
theorem pthRootClosed_of_isMaximal (h : (Ideal.span {(p : A)}).IsMaximal) : IsPthRootClosed p A := fun _ d =>
  Ideal.mem_span_singleton.1 (h.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 d))
theorem pthRootClosed_of_saturated {τ : A →+* R} (s : IsSaturated2 p τ) (h : IsPthRootClosed p R) : IsPthRootClosed p A := fun v d => s v (h _ (by simpa using map_dvd τ d))
end

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L N : ℕ} {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {A : Type} [CommRing A]
theorem quotient_mul_map_subtype (b h : SquareMatrix e.s.N e.K) (c : SquareMatrix e.s.N e.W) (N : ℕ) :
    e.iteratedTwist b N (h * c.map e.W.subtype) = e.iteratedTwist b N h * (c.map (e.frobeniusOnValuationRing ^ N : _ →+* _)).map e.W.subtype := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Loc.iteratedTwist, Loc.iteratedTwist, ih, Matrix.map_mul, ← mul_assoc, ← map_pow_map_eq_map_pow_succ]; rfl
namespace LiftTransfer
variable (J : LiftTransfer e) {a a' : normProduct.GaussianRayAgreement e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {j : e.W →+* A}
include J ha'
theorem splitHeight_trans_transport (P : TorsionApproximation p A) {x x' x₂ Γ Y} (h : hasSplitHeight a a' N κ j x x' Γ) (t : isParallelTransport a' (Ideal.span {(p : A)}) x' x₂ Y) :
    hasSplitHeight a a' N κ j x x₂ (Y * Γ) := by
  obtain ⟨z, Z, u, s⟩ := h
  have m := congMod_trans (congMod_symm (t (.id _)).1) (u (.id _)).1
  obtain ⟨Y', t'⟩ := J.exists_lift8 ha' (J.posDef_succ_smul_sub_of_form_le P) m
  exact ⟨z, Y', t', by rw [← mul_assoc, J.transport_unique ha' (J.posDef_succ_smul_sub_of_form_le P) (u (.id _)).1 (J.transport_comp ha' (J.posDef_succ_smul_sub_of_form_le P) (t (.id _)).1 t m t') u]; exact s⟩
include ha
theorem splitHeight_of_transport_inv (ok : LocalHypotheses e) (c : L.Coprime p) (m : κ ∈ levelCongruenceSet D p 3) {φ : A →+* A} (t : HasExpGrowthOnReals e j φ) {G G' Γ x x₂ Y x' k'}
    (pr : Pair p e.H e.μ ⊤ φ N G G' Γ) (u : IsUnit (weightOneMinor e.H e.μ G)) (u' : IsUnit (weightOneMinor e.H e.μ G')) (b : IsLiftedFrobeniusMatrix e a φ x G)
    (F' : isFrobeniusGauge a' φ (G'.map (φ ^ N : A →+* A)) x' k') (y : isParallelTransport a (Ideal.span {(p : A)}) x x₂ Y)
    (h : hasSplitHeight a a' N κ j x x' (k'⁻¹ * frobTwist φ G Γ N)) : hasSplitHeight a a' N κ j x₂ x' (k'⁻¹ * frobTwist φ G Γ N * Y⁻¹) := by
  obtain ⟨φ₀, l₀, b⟩ := b
  have o := Witness.selectedChart_withinBounds e ha l₀
  obtain ⟨hYMem, y2⟩ := J.transport_weight_and_congr ha (J.posDef_succ_smul_sub_of_form_le t.1) (y φ₀).1 y
  obtain ⟨Z, ⟨z, f⟩, -⟩ := (J.hRelation3 t.1).exists_unique_exp_normal_form t.1.1 (base_scale_input t.1) hYMem fun s v q => by
    simpa [one_apply_ne (ne_of_apply_ne (e.H.wt · ⬝ᵥ e.μ) q.ne), Ideal.mem_span_singleton] using y2 s v
  obtain ⟨gPrime, φ', l', f1, f2⟩ := (J.power_series_lift_properties p 0 _ _ J.W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2
  have st : IsSaturated2 p (Polynomial.coeToPowerSeries.ringHom (R := A)) := fun q ⟨g, d⟩ => map_natCast (Polynomial.C : A →+* _) p ▸
    (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun k => ⟨PowerSeries.coeff k g, (Polynomial.coeff_coe q k).symm.trans
      ((congrArg _ d).trans (by rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul]))⟩
  have e0 : φ'.comp Polynomial.coeToPowerSeries.ringHom = Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.eval₂RingHom (Polynomial.C.comp φ) (Polynomial.X ^ p)) := Polynomial.ringHom_ext (by simp [f2]) (by simp [f1])
  obtain ⟨B, _, i, ψ, β, β₁, PB, hPB, hPsiProp, -, s₁, hBetaProp, hBetaOneProp, hFinalCond⟩ := exists_common_frobenius_extension J.torsion_bound_of_projection_inputs J.W.hp.1 ((Commute.isRegular_iff (Commute.all _)).2
    fun q q' d => Polynomial.coe_injective A (gPrime.1.left (by
      have := congrArg Polynomial.coeToPowerSeries.ringHom (show (p : Polynomial A) * q = p * q' from d)
      rwa [map_mul, map_mul, map_natCast] at this)))
    (fun q => Ideal.mem_span_singleton.2 (st _ (by
      rw [map_sub, map_pow]; exact DFunLike.congr_fun e0 q ▸ Ideal.mem_span_singleton.1 (l' _)))) 1 gPrime st e0 (by simp) t.1
    (Polynomial.evalRingHom 1) (by simp)
  obtain ⟨ι, s, hPsiCompIota, c0, s0, c1, s1⟩ : ∃ (ι : A →+* B) (s : B), ψ.comp ι = ι.comp φ ∧ β.comp ι = PowerSeries.C ∧
      PowerSeries.constantCoeff.comp β s = 0 ∧ β₁.comp ι = .id A ∧ β₁ s = 1 := ⟨i.comp Polynomial.C, i Polynomial.X,
    RingHom.ext fun v => (DFunLike.congr_fun hPsiProp _).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun hBetaProp _).trans (by simp),
    (congrArg PowerSeries.constantCoeff (DFunLike.congr_fun hBetaProp Polynomial.X)).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun hFinalCond _).trans (by simp),
    (DFunLike.congr_fun hFinalCond _).trans (by simp)⟩
  have E := J.hRelation3 PB
  have hS1Prop := pthRootClosed_of_saturated s₁ (powerSeries_pRootClosed_of_maximal t.2.2.2 J.W.hp.1.ne_zero)
  have hMapSmul := (IsIrreducibleClosed.map (S := {s | s ⬝ᵥ e.μ = -1 ∧ s ∈ (⊤ : FiniteGrowthAlgebra.AuxVar2 _)}) z ι).smul s
  obtain ⟨K, hKMem, hExistsV, hKEq⟩ : ∃ K : SquareMatrix _ B, isLatticeAutomorphism e.H ⊤ K ∧ (∃ V, isLatticeAutomorphism e.H ⊤ V ∧ hCofWeight p e.H e.μ B * V = K * hCofWeight p e.H e.μ B) ∧
      ∀ τ : B →+* A, τ.comp ι = .id A → K.map τ = ex e.H ((p : A) • τ s • Z) := ⟨_, E.exp_isLatticeAutomorphism (hMapSmul.smul p), ⟨_, E.exp_isLatticeAutomorphism hMapSmul, E.shift_mul_exp hMapSmul⟩,
    fun τ q => (E.map_ex τ _).trans (congrArg _ (funext fun v => by simpa using congrArg (fun y => (p : A) * (τ s * y)) (DFunLike.congr_fun q (Z v))))⟩
  have pB := pair_map pr hPsiCompIota
  have cm : Intertwining2 ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (G.map ι) K := (mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 hKMem ψ))).symm
  have wn : HasIndexFactorization p e.H e.μ ⊤ ((K.map ψ)⁻¹ * (G.map ι * K)) := by
    obtain ⟨V, v, d⟩ := hExistsV
    obtain ⟨g, g1, q⟩ := pB.wn.1
    have d := congrArg (·.map ψ) d
    simp only [Matrix.map_mul, pScaling_map] at d
    exact ⟨_, bounded_mul4 (nonsing_inv (map_ringHom2 v ψ)) (bounded_mul4 g1 hKMem), (map_ringHom2 hKMem ψ).1.1.mul_left_cancel (by
      rw [← cm, ← mul_assoc, ← d, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 v ψ)), q, mul_assoc])⟩
  obtain ⟨⟨w, k⟩, ⟨F, T, hTProp, q⟩, -⟩ := J.W.move o PB hPB hS1Prop (map_of_comp_eq2 b ι hPsiCompIota) wn (nonsing_inv hKMem) (commutesWithCalc_symm_inv cm (bounded_det2 hKMem))
  have hKkTEqOne : K * k * T = 1 := by rw [mul_assoc, q, mul_nonsing_inv _ (bounded_det2 hKMem)]
  have hkInvEqTMulK : k⁻¹ = T * K := inv_eq_left_inv (by rw [mul_assoc]; exact mul_eq_one_comm.1 hKkTEqOne)
  have key : ∀ τ : B →+* A, τ.comp ι = .id A → ∀ x₃ Y₃, isParallelTransport a (Ideal.span {(p : A)}) x x₃ Y₃ → isWeightTriangular e.H e.μ (Y₃ * K.map τ) →
      τ.comp w = x₃ ∧ τ.comp (ι.comp x') = x' ∧ ((k'.map ι)⁻¹ * frobTwist ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (Γ.map ι * K) N * k).map τ =
        k'⁻¹ * frobTwist φ G Γ N * Y₃⁻¹ := fun τ d x₃ Y₃ y₃ f₃ => by
    have t' := map24 hTProp τ (span_natCast_le_comap τ)
    rw [← RingHom.comp_assoc, d] at t'
    obtain ⟨r1, rfl⟩ := J.W.transport_normal_form_unique o (J.posDef_succ_smul_sub_of_form_le t.1) (bounded_det2 (map_ringHom2 hKMem τ)).isRegular t'.1 t' (by
      rw [← Matrix.map_mul, ← hkInvEqTMulK]; exact isWeightTriangular_map (inv10 F.2.1 (bounded_det2 F.1)) τ) (y₃ φ₀).1 (y₃ φ₀) f₃
    refine ⟨r1, by rw [← RingHom.comp_assoc, d]; rfl, ?_⟩
    rw [frobTwist_mul_right cm, ← map_frobTwist_eq hPsiCompIota, ← inv_map (bounded_det2 (frobeniusGauge_iff.1 F').1), ← mul_assoc, ← Matrix.map_mul, mul_assoc, ← inv_eq_left_inv hKkTEqOne,
      Matrix.map_mul, inv_map (isUnit_det_of_left_inverse hKkTEqOne)]
    exact congrArg (fun f : A →+* A => Matrix.map _ f * _) d
  obtain ⟨Y₀, y₀⟩ := J.exists_lift8 ha (J.posDef_succ_smul_sub_of_form_le t.1) (congMod_refl (x := x))
  obtain rfl : Y₀ = 1 := (J.transport_weight_and_congr ha (J.posDef_succ_smul_sub_of_form_le t.1) congMod_refl y₀).1.1.1.mul_eq_left.1
    (J.transport_unique ha (J.posDef_succ_smul_sub_of_form_le t.1) congMod_refl (J.transport_comp ha (J.posDef_succ_smul_sub_of_form_le t.1) congMod_refl y₀ congMod_refl y₀) y₀)
  have c2 : (PowerSeries.constantCoeff.comp β).comp ι = .id A := by rw [RingHom.comp_assoc, c0]; rfl
  obtain ⟨r1, r2, hKeyProp⟩ := key _ c2 x 1 y₀ (by
    rw [hKEq _ c2, s0, zero_smul, smul_zero, TaggedIndex.ex_zero, mul_one]; exact isWeightTriangular_iff_subFamily.2 (diagonal_weightSupported (nonnegDotSubmonoid e.μ).zero_mem _))
  obtain ⟨rLeft, rRight, hKeySpec⟩ := key _ c1 x₂ Y y (by rwa [hKEq _ c1, s1, one_smul])
  have := splitHeight_map (J.lifted_frobTwist_relation (N := N) ok c ha ha' m t (i := ι.comp j) PB hPB s₁ (by rw [← RingHom.comp_assoc, c0]) f1 f2 hBetaOneProp
    ⟨⟨wn, pB.wn.2⟩, upper_mul pB.up (upper_zero_of_automorphism hKMem), computable_nat_mul cm pB.stabilizer_proj_eq_of_cond_indep⟩ (E.isUnit_of_commutesWithCalc PB hPB hS1Prop wn pB.wn.1 cm (bounded_det2 hKMem) (hMapEq12 u ι)) (hMapEq12 u' ι) ⟨φ₀, l₀, F⟩
    (map_frobenius_iterate_comm hPsiCompIota N G' ▸ frobeniusGauge_map F' ι hPsiCompIota) (by rwa [r1, r2, hKeyProp, inv_one, mul_one])) β₁
  rwa [rLeft, rRight, hKeySpec, ← RingHom.comp_assoc, c1] at this
omit ha' in
theorem exists_frobeniusGauge_transport (r : IsRegularCoweight e.toLoc) {G U f k c} (F : isFrobeniusGauge a r.φ₁ G f k) (w : HasIndexFactorization p e.H e.μ ⊤ U) (u : isLatticeAutomorphism e.H ⊤ c) (h : Intertwining2 r.φ₁ U G c) :
    ∃ f' k' Y, isFrobeniusGauge a r.φ₁ U f' k' ∧ isParallelTransport a (Ideal.span {(p : FormalCoordinateData 1 e.W)}) f f' Y ∧ c * (k' * Y) = k := by
  obtain ⟨φ₀, l₀, k1_2, -, G₁, b, q⟩ := F
  obtain ⟨s, ⟨F, Y, t, d⟩, -⟩ := J.W.move (Witness.selectedChart_withinBounds e ha l₀) J.pS (J.hLift25 r) (pthRootClosed_of_saturated r.of_boundedStrip.2.2.2 (pthRootClosed_of_isMaximal r.of_boundedStrip.2.2.1)) b w (bounded_mul4 (nonsing_inv u) k1_2)
    (computable_nat_mul q (commutesWithCalc_symm_inv h (bounded_det2 u)))
  exact ⟨_, _, Y, ⟨φ₀, l₀, F⟩, transport_of_local t, by rw [d, mul_nonsing_inv_cancel_left _ _ (bounded_det2 u)]⟩
end LiftTransfer

set_option maxHeartbeats 1000000 in
theorem sigma_equivariant (J : consistentBlockSum LiftTransfer) (formRelation_main_properties : tubeRelationProperties) (fiber_statement_of_base_inputs : FrobeniusStepPreservesCongruence) : transferAcrossDomain := (J.conj2 (consistentBlockSum.conj2 formRelation_main_properties fiber_statement_of_base_inputs)).mono fun {_ _ p _} e ⟨J, formRelation_main_properties, fiber_statement_of_base_inputs⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, hGamma⟩ P Q P' Q' h₂ _ hStepHyp ⟨⟨k₁, m₁, -, mk⟩, -, s⟩ hPCond hQCond2 hPPrimeProp v' ⟨c', mc', e'⟩ hQPrimeProp
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id hGamma
  obtain ⟨U₀, v⟩ := J.exists_twisted_relation hPPrimeProp
  obtain ⟨c, rfl, ac⟩ : ∃ c : SquareMatrix _ e.W, h₂ = h * c.map e.W.subtype ∧ isLatticeAutomorphism e.H ⊤ c := by
    obtain ⟨k₂, m₂, -, mk'⟩ := hPPrimeProp
    obtain ⟨k₃, m₃, q⟩ := (((formRelation_main_properties.2 P _ b mk).2.2.2.2.1 P' _ b mk').1 hPCond).2
    obtain ⟨c, q', ac⟩ := (J.gamma3 (mul_mem (mul_mem m₁ m₃) (J.gamma3 m₂).1)).2
    exact ⟨c, by rw [q', ← mul_assoc, ← mul_assoc, ← q, mul_assoc, (J.inv_mem4 (mem_G_top_of_integral m₂)).1, mul_one], ac⟩
  obtain ⟨c', rfl, ac'⟩ := (J.gamma3 mc').2
  subst e'
  have c1 := J.intertwining_of_twisted_relations w.1 w.2.2 v.2.2
  have c2 := J.intertwining_of_twisted_relations w'.1 w'.2.2 v'.2.2
  have E := J.hRelation3 J.hasFrobenius
  obtain ⟨d, ad, hd⟩ := E.exists_twisted_conjugate2 J.hasFrobenius.1 (base_scale_input J.hasFrobenius) ac (E.low J.hasFrobenius J.lift13 (pthRootClosed_of_isMaximal (J.maximalIdeal_eq_span_p2 ▸ IsLocalRing.maximalIdeal.isMaximal _)) v.2.1 w.2.1 c1)
  obtain ⟨S, S', a₂, q, q'⟩ := conj (RingHom.ext r.scale2.1.2.2.2) ac ac' ad hd c1 c2 ar
  have p₀ : Pair p e.H e.μ ⊤ e.frobeniusOnValuationRing N U₀ hStepHyp (c'⁻¹ * γ * c) := ⟨⟨v.2.1, v'.2.1⟩, upper_conj_mul (nonsing_inv ac') pr.up ac,
    computable_nat_mul c1 (computable_nat_mul pr.stabilizer_proj_eq_of_cond_indep (commutesWithCalc_symm_inv c2 (bounded_det2 ac')))⟩
  have p₁ := J.arithmetic_action_preserves_curve _ N _ _ _ pr 1 _ _ _ _ r.scale2.1 ar
  have p₂ := J.arithmetic_action_preserves_curve _ N _ _ _ p₀ 1 _ _ _ _ r.scale2.1 a₂
  have hIsUnitOfNotDvd : ∀ G, ¬ (p : FormalCoordinateData 1 e.W) ∣ weightOneMinor e.H e.μ G → IsUnit (weightOneMinor e.H e.μ (G.map r.ι)) := fun G n => by rw [map_det3]; exact baseSubmodule2 n
  have nz : ∀ S G c, HasIndexFactorization p e.H e.μ ⊤ S → HasIndexFactorization p e.H e.μ ⊤ G → Intertwining2 r.φ₁ S G c → isLatticeAutomorphism e.H ⊤ c → ¬ (p : FormalCoordinateData 1 e.W) ∣ weightOneMinor e.H e.μ G →
      ¬ (p : FormalCoordinateData 1 e.W) ∣ weightOneMinor e.H e.μ S := fun S G c a b q u n d => PowerSeriesFrobeniusLifts.nu2 r ((J.hRelation3 r.of_boundedStrip.1).isUnit_of_commutesWithCalc r.of_boundedStrip.1 r.of_boundedStrip.2.1 (pthRootClosed_of_isMaximal r.of_boundedStrip.2.2.1)
    (gateInput_map2 a _) (gateInput_map2 b _) (commutesWithCalc_map q r.ι r.scale2.2.1) (bounded_det2 (map_ringHom2 u _)) (hIsUnitOfNotDvd G n)) (by rw [map_det3]; simpa using map_dvd r.ι d)
  refine ⟨⟨b, _, _, S, S', _, U₀, hStepHyp, _, v, v', by
    rw [mul_assoc, ← Matrix.map_mul, mul_assoc c'⁻¹, mul_nonsing_inv_cancel_left _ _ (bounded_det2 ac'), Matrix.map_mul, ← mul_assoc, t,
      smul_mul_assoc], p₀, a₂, nz _ _ _ p₂.wn.1 p₁.wn.1 q (map_ringHom2 ac _) n, nz _ _ _ p₂.wn.2 p₁.wn.2 q' (map_ringHom2 ac' _) n'⟩,
    rfl, rfl, rfl, hPPrimeProp, hQPrimeProp, fun M hM => ?_⟩
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, hPairRel⟩ := s M hM
  dsimp only at F O F' O' hPairRel
  have ne : ∀ P P' P₁ : CoordinateFamily e, FormAlgebra P P' → Eq P P₁ → FormAlgebra P₁ P' := fun P P' P₁ n q => (formRelation_main_properties.1 _ _ ((formRelation_main_properties.1 _ _ (formRelation_main_properties.1 _ _ n).1).2.1 _ (.inr q))).1
  have hACPrimePow := map_ringHom2 (map_ringHom2 ac' C) (r.φ₁ ^ N)
  obtain ⟨f₂, k₂, Y, F₂, y, rfl⟩ := J.exists_frobeniusGauge_transport ha r F p₂.wn.1 (map_ringHom2 ac C) q
  obtain ⟨f₂', k₂', Y', F₂', y', rfl⟩ := J.exists_frobeniusGauge_transport ha' r F' (gateInput_map2 p₂.wn.2 (r.φ₁ ^ N)) hACPrimePow
    (commutesWithCalc_map q' _ ((pow_succ' r.φ₁ N).symm.trans (pow_succ r.φ₁ N)))
  obtain ⟨P₂, g1, g2, hP2Prop, hP2Spec⟩ := fiber_statement_of_base_inputs M hM a ha P₁ P' b _ h _ _ _ _ _ m O (ne _ _ _ hPCond e1) hPPrimeProp (transport_map2 y constantCoeff (span_natCast_le_comap _))
    (map_ringHom2 (frobeniusGauge_iff.1 F₂).1 _) (isWeightTriangular_map (frobeniusGauge_iff.1 F₂).2.1 _) (by simp only [Matrix.map_mul, mul_assoc]; rfl)
  obtain ⟨Q₂, gQLeft, gQRight, hQ2Prop, hQ2Spec⟩ := fiber_statement_of_base_inputs M hM a' ha' Q₁ Q' b _ _ _ _ _ _ _ m' O' (ne _ _ _ hQCond2 e2) hQPrimeProp (transport_map2 y' constantCoeff (span_natCast_le_comap _))
    (map_ringHom2 (frobeniusGauge_iff.1 F₂').1 _) (isWeightTriangular_map (frobeniusGauge_iff.1 F₂').2.1 _) (by
      simp only [Matrix.map_mul, mul_assoc, quotient_mul_map_subtype, map_frobenius_iterate_comm (frobenius_comp_constantCoeff r)]; rfl)
  refine ⟨P₂, Q₂, a, a', _, _, g1, gQLeft, ha, ha', g2, gQRight, f₂, k₂, f₂', k₂', rfl, rfl, ⟨F₂, hP2Spec⟩, ⟨F₂', hQ2Spec⟩, ?_⟩
  show powerSeriesTransportCongruence a a' r N (Q₂.a * P₂.a⁻¹) f₂ f₂' (k₂'⁻¹ * frobTwist r.φ₁ S ((c'.map C)⁻¹ * Γ * c.map C) N * k₂)
  clear * - J ok F F' y y' hPairRel ha ha' p₁ q hIsUnitOfNotDvd nz n n' m m' g2 hP2Prop hQ2Prop ac' hM
  obtain ⟨k1_2, hFProp, G₁, ⟨φ₀, l₀, b₁⟩, q₁⟩ := frobeniusGauge_iff.1 F
  have w₁ := J.lifted_frame_weight_condition ha J.pS (J.hLift25 r) ⟨φ₀, l₀, b₁⟩
  have hYMem2 := (J.transport_weight_and_congr ha (J.posDef_succ_smul_sub_of_form_le J.pS) (y φ₀).1 y).1
  have hYPrimeMem := (J.transport_weight_and_congr ha' (J.posDef_succ_smul_sub_of_form_le J.pS) (y' (.id _)).1 y').1
  have pp : Pair p e.H e.μ ⊤ r.φ₁ N G₁ G' (Γ * _) := ⟨⟨w₁, p₁.wn.2⟩, upper_mul p₁.up (upper_zero_of_automorphism k1_2), computable_nat_mul q₁ p₁.stabilizer_proj_eq_of_cond_indep⟩
  have F₃ := frobeniusGauge_map F' r.ι r.scale2.2.1
  rw [map_frobenius_iterate_comm r.scale2.2.1] at F₃
  obtain ⟨z, Z, hZProp, s⟩ := J.splitHeight_trans_transport ha' r.of_boundedStrip.1 (J.splitHeight_of_transport_inv ha ha' ok (hM.pow_left 2) (K.levelSet_mul_mem m' (K.levelSet_inv_mem J.monic_relation_bound m)) (of_boundedStrip r)
    (pair_map pp r.scale2.2.1) (hIsUnitOfNotDvd _ (nz _ _ _ w₁ p₁.wn.1 q₁ k1_2 n)) (hIsUnitOfNotDvd _ n')
    ⟨φ₀, l₀, map_of_comp_eq2 b₁ r.ι r.scale2.2.1⟩ F₃ (transport_map2 y r.ι (span_natCast_le_comap _)) (by
      rw [← map_frobTwist_eq r.scale2.2.1, frobTwist_mul_right q₁, ← inv_map (bounded_det2 (frobeniusGauge_iff.1 F').1), ← Matrix.map_mul, ← mul_assoc]; exact hPairRel)) (transport_map2 y' r.ι (span_natCast_le_comap _))
  refine ⟨z, Z, hZProp, adjusted_degree_congr (κ := Q₁.a * P₁.a⁻¹) (congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 hQ2Prop q).computable_nat_mul ?_ (norm_nonneg _) (K.entry_bound_one_of_mem_levelSet m') (K.entry_bound_one_of_mem_levelSet (K.levelSet_inv_mem J.monic_relation_bound g2))) ?_⟩
  · have := ((K.entry_bound_one_of_mem_levelSet (K.levelSet_inv_mem J.monic_relation_bound m)).mul (congruentMod_iff_entry_bounds.1 hP2Prop q).symm zero_le_one (norm_nonneg _)).mul (K.entry_bound_one_of_mem_levelSet (K.levelSet_inv_mem J.monic_relation_bound g2))
      (by positivity) zero_le_one
    rwa [one_mul, mul_one, mul_sub, sub_mul, mul_assoc, K.gen_mul_inv J.monic_relation_bound g2.1, K.gen_inv_mul J.monic_relation_bound m.1, mul_one, one_mul] at this
  rw [← map_frobTwist_eq r.scale2.2.1, frobTwist_mul_right q₁, ← inv_map (bounded_det2 (frobeniusGauge_iff.1 F').1), ← inv_map (bounded_det2 hYMem2), ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul] at s
  convert s using 3
  rw [frobTwist_mul_right q]
  simp only [frobTwist, Matrix.map_mul, inv_map (bounded_det2 (map_ringHom2 ac' C)), Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv _ (bounded_det2 hYMem2), mul_one,
    mul_nonsing_inv_cancel_left _ _ (bounded_det2 hYPrimeMem)]

end PureShimura2.LatticeModel.TriBits
