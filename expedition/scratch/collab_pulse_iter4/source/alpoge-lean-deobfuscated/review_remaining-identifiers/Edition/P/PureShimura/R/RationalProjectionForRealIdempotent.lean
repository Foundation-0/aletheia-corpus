/- Reading edition
Constructs a rational idempotent compatible with the adjoint action that matches a given
real projection, proving commutation with arithmetic elements and trace-based vanishing
criteria via ℚ-linear functionals.
-/

import P.PureShimura.P.ProjectionTwistAndLimitRing
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.KillingDualReconstruction
open Matrix Complex Filter Topology PureShimura2.L ProjectionAlgebra ProjectionLimits Polynomial
variable {D : Datum2} {e : SquareMatrix D.n ℝ} {π g : SquareMatrix D.n ℚ}

theorem reduce2 {R : Type} [CommRing R] {p c : SquareMatrix D.n R} (h : IsAdCompatible p) (hc : c ∈ FinalAssembly D R) :
    ∃ b ∈ Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)), p * b = p * c :=
  h.indicator2 ((Subalgebra.toSubmodule (Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)))).map (LinearMap.mulLeft R p))
    ⟨1, Subalgebra.one_mem _, mul_one p⟩
    (fun x => ⟨_, Algebra.subset_adjoin (R := R) ⟨x, rfl⟩, by
      show p * ad D.L R _ = _
      rw [← h.l, ← mul_assoc, h.id]⟩)
    (fun _ _ _ _ ⟨u, u1, huSpec⟩ ⟨v, v1, v2⟩ => ⟨u * v, Subalgebra.mul_mem _ u1 v1, by
      rw [← huSpec, ← v2]; exact h.mul (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) u1) v⟩) hc
theorem sym {R : Type} [CommRing R] {p : SquareMatrix D.n R} (h : IsAdCompatible p) : pᵀ * killingMatrix2 D.L R = killingMatrix2 D.L R * p := matrix_ext_of_dot_mul_vec fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ← h.r, ← h.l, mul_assoc]
theorem map_mul_realMatrix_right (l : ℝ →ₗ[ℚ] ℚ) (a : SquareMatrix D.n ℚ) : (e * realMatrix a).map l = e.map l * a := Matrix.ext fun i j => by
  simp [mul_apply, realMatrix, mul_comm (e _ _), ← Rat.smul_def, mul_comm (l _)]
theorem map_realMatrix_mul_left (l : ℝ →ₗ[ℚ] ℚ) (a : SquareMatrix D.n ℚ) : (realMatrix a * e).map l = a * e.map l := Matrix.ext fun i j => by
  simp [mul_apply, realMatrix, ← Rat.smul_def]
theorem trace_map_eq_linear_trace (l : ℝ →ₗ[ℚ] ℚ) (a : SquareMatrix D.n ℚ) : (e.map l * a).trace = l (e * realMatrix a).trace := by
  rw [← map_mul_realMatrix_right]; exact (AddMonoidHom.map_trace l _).symm
structure RationalProjectionPair (e : SquareMatrix D.n ℝ) (π : SquareMatrix D.n ℚ) : Prop where
  hProjection11 : IsCompactFactorProjection D e
  ce : IsAdCompatible π
  mul_realMatrix_eq : e * realMatrix π = e
  z : ∀ v, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat v = 0) → π *ᵥ v = 0
  inj : ∀ B B', e.map (algebraMap ℝ ℂ) * ratMatrixMap ℂ B = e.map (algebraMap ℝ ℂ) * ratMatrixMap ℂ B' → π * B = π * B'
theorem blockProjectionMatrix (overflow_le_bucket_capacity : F.SpecialLieStructure) (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (h : IsCompactFactorProjection D e) {U : RationalSubspace D.n} (t : D.IsMinimalLie U D.y₀) (s : D.subspaceSlice U D.y₀ = D.X) :
    ∃ π, RationalProjectionPair e π ∧ ∀ v, π *ᵥ v ∈ U := by
  obtain ⟨π, p1, p2, hPiCommon, hPiShared, hPiResult⟩ := RationalProjection2.consequence_of_common_and_shared overflow_le_bucket_capacity hIdempotentExists flip_conjugate_holds h t s
  exact ⟨π, ⟨h, ⟨(hPiShared π 1 (by rw [p2, map_one, mul_one])).trans (mul_one π), fun v => (hPiResult v).2.symm, fun v => ((hPiResult v).2.trans (hPiResult v).1).symm⟩,
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (by rwa [← RationalProjection2.realMatrix_map_ofReal] at p2)),
    fun v k => hPiCommon v (RationalProjection2.mulVec_eq_zero_of_ad_kill flip_conjugate_holds h k), hPiShared⟩, p1⟩
theorem RationalProjectionPair.perm_apply_eq_of_fixes_torsion (h : RationalProjectionPair e π) (a : padicGL D g) : g * (1 - π) = 1 - π := mulVec_injective (funext fun v => by
  rw [← mulVec_mulVec]
  refine a.2 _ fun y hy => ?_
  have := (h.hProjection11.2 (countable_algebraicClosure_rat ((1 - π) *ᵥ v))).2 y hy
  rwa [← realMatrix_mulVec_cast, mulVec_mulVec _ e, show realMatrix (1 - π) = realMatrix 1 - realMatrix π from map_sub (ratMatrixMap ℝ) _ _, realMatrix_one, mul_sub, mul_one, h.mul_realMatrix_eq, sub_self,
    zero_mulVec, sub_zero, ← realMatrix_one, ← show realMatrix (1 - π) = realMatrix 1 - realMatrix π from map_sub (ratMatrixMap ℝ) _ _, realMatrix_mulVec_cast] at this)
theorem RationalProjectionPair.stabilizer_proj_eq_of_cond_indep (el : SpecialPointStructure2) (h : RationalProjectionPair e π) (a : padicGL D g) : g * π = π * g := by
  have b := isAutomorphism_of_arithmetic el a
  have k : (1 - π)ᵀ * killingMatrix2 D.L ℚ = killingMatrix2 D.L ℚ * (1 - π) := by rw [transpose_sub, transpose_one, sub_mul, mul_sub, one_mul, mul_one, sym h.ce]
  have : (1 - π) * g = 1 - π := ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← k]
    conv_lhs => rw [← h.perm_apply_eq_of_fixes_torsion a, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc gᵀ, harm.killingMatrix2 b.2 (mul_nonsing_inv _ b.1)])
  have := this.trans (h.perm_apply_eq_of_fixes_torsion a).symm
  rwa [sub_mul, mul_sub, one_mul, mul_one, sub_right_inj, eq_comm] at this
theorem RationalProjectionPair.complexMap_mul_proj_eq (h : RationalProjectionPair e π) : e.map (algebraMap ℝ ℂ) * ratMatrixMap ℂ π = e.map (algebraMap ℝ ℂ) := by
  have := congrArg (algebraMap ℝ ℂ).mapMatrix h.mul_realMatrix_eq
  rwa [map_mul, show realMatrix π = ratMatrixMap ℝ π from rfl, algebraMap_mapMatrix_ratMap] at this

theorem RationalProjectionPair.auxNode (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (minLie : F.MinimalLieDomainProperties) (h : RationalProjectionPair e π) : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
    (∀ ε ∈ Set.range fun l : ℝ →ₗ[ℚ] ℚ => e.map l, ∀ b' ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
      (ε * π * b' * b).trace = 0) → π * b = 0 := fun b hb k => by
  obtain ⟨V, t, s⟩ := hull2 minLie D
  obtain ⟨e', i, -, -, n⟩ := hIdempotentExists D
  rw [← RationalProjection2.proj_unique flip_conjugate_holds h.hProjection11 i, ← adjoin_eq_ev h.hProjection11] at n
  have hRealProp := ProjectionLimits.slotOf flip_conjugate_holds h.hProjection11
  have m : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)), realMatrix b ∈ FinalAssembly D ℝ := fun b hb =>
    ratMap_mem_of_mem_adjoin (FinalAssembly D ℝ) (by rintro _ ⟨x, rfl⟩; rw [ratMap_ad_eq_ad_map]; exact ad_mem_adjoin _) hb
  obtain ⟨a, a1, a2⟩ := reduce2 hRealProp (m b hb)
  let W := Submodule.span ℝ ((fun b => e * realMatrix b) '' (Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)) : Set (SquareMatrix D.n ℚ)))
  have w : W * W ≤ W := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨u, u1, rfl⟩, _, ⟨v, v1, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨u * v, mul_mem u1 v1, by simp only [ratMatrixToReal_mul]; exact hRealProp.mul (m u u1) _⟩
  have := (n V t s).2 a a1 fun c hc => by
    have hc : c ∈ FinalAssembly D ℝ := Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hc
    rw [a2, trace_mul_comm, ← mul_assoc, ← hRealProp.stabilizer_proj_eq_of_cond_indep hc]
    refine Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (realMatrix b))) |>.2 ?_
      (hRealProp.indicator2 W (Submodule.subset_span ⟨1, one_mem _, by simp only [realMatrix_one, mul_one]⟩)
        (ProjectionAlgebra.top (W.comap (LinearMap.mulLeft ℝ e ∘ₗ adLinear D.L ℝ)) (algebraMap ℚ ℝ) fun x => Submodule.subset_span
          ⟨_, Algebra.subset_adjoin ⟨x, rfl⟩, by
            show e * realMatrix (ad D.L ℚ _) = e * ad D.L ℝ (countable_algebraicClosure_rat x)
            rw [← h.ce.l, ratMatrixToReal_mul, ← mul_assoc, h.mul_realMatrix_eq, ad_rat_cast_real]⟩) (fun _ _ _ _ u v => w (Submodule.mul_mem_mul u v)) hc)
    rintro _ ⟨u, u1, rfl⟩
    refine (Module.forall_dual_apply_eq_zero_iff ℚ (e * realMatrix u * realMatrix b).trace).1 fun l => ?_
    rw [← k _ ⟨l, rfl⟩ u u1, mul_assoc (e.map l * π), mul_assoc (e.map l), trace_map_eq_linear_trace, ratMatrixToReal_mul, ← mul_assoc, h.mul_realMatrix_eq, ratMatrixToReal_mul, mul_assoc]
  refine (h.inj b 0 ?_).trans (mul_zero π)
  have := congrArg (algebraMap ℝ ℂ).mapMatrix (a2.symm.trans this)
  rwa [map_mul, show realMatrix b = ratMatrixMap ℝ b from rfl, algebraMap_mapMatrix_ratMap, map_zero, ← mul_zero (e.map (algebraMap ℝ ℂ)), ← map_zero (ratMatrixMap ℂ)] at this

theorem RationalProjectionPair.valClosure (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (el : SpecialPointStructure2) (h : RationalProjectionPair e π) {δ δ' : SquareMatrix D.n ℚ} {y x} {η : SquareMatrix D.n ℂ} (a : SubmoduleReindexing D δ y x) (a' : padicGL D δ')
    (b : N.isAutomorphismMatrix D η) (c : η * e.map ofReal = e.map ofReal * η) (d : (e * realMatrix δ').map ofReal * η = η * (e * realMatrix δ).map ofReal) :
    ∃ x', AdPolynomialCompatible π δ x (π * δ') x' := by
  have hComplexProp : IsAdCompatible (e.map (algebraMap ℝ ℂ)) := (ProjectionLimits.slotOf flip_conjugate_holds h.hProjection11).map (algebraMap ℝ ℂ)
  have g1 := fourPermutations hIdempotentExists flip_conjugate_holds el h.hProjection11 ℂ a.1
  have g2 := fourPermutations hIdempotentExists flip_conjugate_holds el h.hProjection11 ℂ a'
  have f : ∀ g, (e * realMatrix g).map ofReal = e.map (algebraMap ℝ ℂ) * ratMatrixMap ℂ g := fun g => by
    rw [← algebraMap_mapMatrix_ratMap (F := ℝ)]; exact map_mul (algebraMap ℝ ℂ).mapMatrix _ _
  rw [f, f] at d
  have k := AdPolynomialCompatible.conj (x := x) hComplexProp b c (by rw [mul_assoc, g1]) (by rw [mul_assoc, g2]) d (AdPolynomialCompatible.self hComplexProp g1.symm)
  have e1 := h.complexMap_mul_proj_eq
  have e2 : ratMatrixMap ℂ π * e.map (algebraMap ℝ ℂ) = e.map (algebraMap ℝ ℂ) := ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← sym (p := ratMatrixMap ℂ π) (h.ce.map (algebraMap ℚ ℂ)), mul_assoc, ← sym hComplexProp, ← mul_assoc, ← transpose_mul, e1])
  have hi := h.inj
  generalize e.map (algebraMap ℝ ℂ) = p at *
  generalize η *ᵥ _ = z at k
  have q : ∀ P, p * aeval (p * ratMatrixMap ℂ δ') P = p * ratMatrixMap ℂ (aeval (π * δ') P) := fun P => by
    have := conj_mul_aeval_of_conj (η := 1) (r := p * ratMatrixMap ℂ δ') (r' := ratMatrixMap ℂ (π * δ')) (by simp) hComplexProp.id (by rw [mul_assoc, g2]) (by
      rw [map_mul, mul_assoc, g2, ← mul_assoc, ← mul_assoc, e1, e2]) (by
      rw [one_mul, mul_one, map_mul, ← mul_assoc, ← mul_assoc, hComplexProp.id, e1]) P
    rwa [one_mul, mul_one, aeval_algHom_apply] at this
  obtain ⟨P₀, h0⟩ := exists_poly_ad_eq_aeval a
  obtain ⟨m, m1, hProjAdEq⟩ : ∃ m, π * m = m ∧ p * ratMatrixMap ℂ m = p * ad D.L ℂ z :=
    ⟨π * aeval (π * δ') P₀, by rw [← mul_assoc, h.ce.id], by rw [map_mul, ← mul_assoc, e1, ← q, (k P₀).2 h0]⟩
  obtain ⟨x', rfl⟩ := exists_ad_of_derivation D.mem (δ := m) fun v => by
    have := hi (ad D.L ℚ (m *ᵥ v)) (m * ad D.L ℚ v - ad D.L ℚ v * m) (by
      rw [map_sub, map_mul, map_mul, ratMap_ad_eq_ad_map, ratMap_ad_eq_ad_map, ← mapMatrix_mulVec_comp, hComplexProp.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc,
        hComplexProp.stabilizer_proj_eq_of_cond_indep (ad_mem_adjoin _), mul_assoc _ p, show (algebraMap ℚ ℂ).mapMatrix m = ratMatrixMap ℂ m from rfl, hProjAdEq, hComplexProp.l, ad_bracket_eq_commutator])
    rwa [h.ce.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc, h.ce.stabilizer_proj_eq_of_cond_indep (ad_mem_adjoin _), mul_assoc _ π, m1] at this
  refine ⟨x', fun P => ⟨fun u => hi _ _ ?_, fun u => hi _ _ (by rw [hProjAdEq, (k P).2 u, q])⟩⟩
  have := conj_mul_aeval_of_conj (η := 1) (r := ad D.L ℂ z) (r' := ratMatrixMap ℂ (ad D.L ℚ x')) (by simp) hComplexProp.id (hComplexProp.stabilizer_proj_eq_of_cond_indep (ad_mem_adjoin _)) (by
    rw [ratMap_ad_eq_ad_map]; exact hComplexProp.stabilizer_proj_eq_of_cond_indep (ad_mem_adjoin _)) (by rw [one_mul, mul_one, hProjAdEq]) P
  rwa [one_mul, mul_one, aeval_algHom_apply, ← (k P).1 u] at this
theorem approxClosure_ratMap (K : Type) [CommRing K] [Algebra ℚ K] {α r x x'} (h : AdPolynomialCompatible π α x r x') :
    AdPolynomialCompatible (ratMatrixMap K π) α x (ratMatrixMap K r) (algebraMap ℚ K ∘ x') := fun P =>
  ⟨fun u => by rw [← ratMap_ad_eq_ad_map, aeval_algHom_apply, ← map_mul, ← (h P).1 u], fun u => by
    rw [← ratMap_ad_eq_ad_map, aeval_algHom_apply, ← map_mul, ← map_mul, (h P).2 u]⟩

end PureShimura2.scaleFactor5.KillingDualReconstruction
