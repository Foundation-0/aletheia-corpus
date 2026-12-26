/- Reading edition
Transfers adjoint-intertwining models defined over a totally real field down to ℚ, using
real embeddings and trace sums, and assembles a column transfer statement producing
rational embedded data with bounded discriminant index.
-/

import P.PureShimura.I.IdempotentDescentToRationalLattice
import P.PureShimura.K.KillingOrthogonalComplementsAndProjections
import P.PureShimura.K.KillingProjectionsAndAnalyticLines
import P.PureShimura.E.ExtendedGaloisImageStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.E.Estimates31
open Matrix Module PureShimura2.L PureShimura2.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : LieLattice2 n} {L' : LieLattice2 m} {ε : SquareMatrix n F}
  {P : Matrix (Fin n) (Fin m) F}

theorem ratCastMatrix_map_ringHom (f : F →+* ℝ) (A : Matrix (Fin m) (Fin k) ℚ) : (hqMem3 F A).map f = hqMem3 ℝ A := Matrix.ext fun _ _ => map_ratCast f _
theorem map_ad_intertwine (f : F →+* ℝ) (l : IsAdjointIntertwiner L' L P) : IsAdjointIntertwiner L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * adLinear L' ℝ (Pi.single i 1) = adLinear L ℝ (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, ad_map_ringHom, mapMatrix_mulVec] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [ad_eq_ad_linear, ad_eq_ad_linear, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem trace_eq_sum_real_embeddings [IsTotallyReal F] : ∃ ρ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ x, (Algebra.trace ℚ F x : ℝ) = ∑ τ, ρ τ x :=
  ⟨fun τ => (IsTotallyReal.complexEmbedding_isReal τ.toRingHom).embedding, fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ComplexEmbedding.IsReal.coe_embedding_apply, Complex.ofReal_ratCast]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))⟩
theorem AuxVar2.point2 [IsTotallyReal F] (h : AuxVar2 L ε P) (l : IsAdjointIntertwiner L' L P) {ι : Matrix (Fin m) (Fin n) ℚ} (e : P * hqMem3 F ι = ε)
    {y : Vec2 n ℝ} (p : y ∈ periodPoints2 L) : hqMem3 ℝ ι *ᵥ y ∈ periodPoints2 L' := by
  obtain ⟨ρ, hρ⟩ := trace_eq_sum_real_embeddings (F := F)
  have key : ∀ f : F →+* ℝ, P.map f * ad L' ℝ (hqMem3 ℝ ι *ᵥ y) = ad L ℝ y * P.map f := fun f => by
    have c : ε.map f ∈ Estimates31.adCentralizer L ℝ := mem_adCentralizer_of_comm_ratCast fun x => by
      rw [← ratCastMatrix_map_ringHom f, ← Matrix.map_mul, ← Matrix.map_mul, ← ad_ratCast_eq_ratCastMatrix_ad, mem_centralizer_iff3.1 h.cf]
    rw [map_ad_intertwine f l, mulVec_mulVec, ← ratCastMatrix_map_ringHom f, ← Matrix.map_mul, e, ad_mulVec_of_mem c, mem_centralizer_iff3.1 c, Matrix.mul_assoc, ← Matrix.map_mul, h.perm_apply_eq_of_fixes_torsion]
  have hAdPowComm : ∀ (f : F →+* ℝ) (s : ℕ), P.map f * ad L' ℝ (hqMem3 ℝ ι *ᵥ y) ^ s = ad L ℝ y ^ s * P.map f := fun f s => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, key, pow_succ, Matrix.mul_assoc]
  have kl : killingMatrix2 L' ℝ = ∑ τ, (P.map (ρ τ))ᵀ * killingMatrix2 L ℝ * P.map (ρ τ) := Matrix.ext fun i j => by
    have := h.ackermann_bound_add_one_le_of_lt l (Pi.single i 1) (Pi.single j 1)
    rw [ratVecCast_single_one, ratVecCast_single_one, mulVec_single_one, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
    rw [Matrix.sum_apply, show killingMatrix2 L' ℝ i j = ((killingMatrix2 L' ℚ).col j i : ℚ) from (Rat.cast_intCast _).symm, this, hρ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Matrix.mul_assoc]
    simp [mul_apply, mulVec, dotProduct, killingMatrix2]
  have d : (killingMatrix2 L' ℝ).det ≠ 0 := fun z => h.det l p ((Int.cast_det (killingMatrix2 L' ℤ)).symm.trans
    (Int.cast_eq_zero.2 (Int.cast_eq_zero.1 ((Int.cast_det (R := ℝ) (killingMatrix2 L' ℤ)).trans z))))
  have hKernelTrivial : ∀ u, (∀ τ, P.map (ρ τ) *ᵥ u = 0) → u = 0 := fun u z => eq_zero_of_mulVec_eq_zero d (by
    rw [kl, sum_mulVec]
    exact Finset.sum_eq_zero fun τ _ => by rw [← mulVec_mulVec, z, mulVec_zero])
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (hKernelTrivial _ fun τ => ?_), ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, hAdPowComm, p.1, Matrix.mul_neg, key, Matrix.neg_mul, sub_self]
  have q : -(killingMatrix2 L' ℝ * (1 + (2 : ℝ) • ad L' ℝ (hqMem3 ℝ ι *ᵥ y) ^ 2)) =
      ∑ τ, (P.map (ρ τ))ᴴ * -(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) * P.map (ρ τ) := by
    rw [kl, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_add (P.map _),
      Matrix.mul_smul, hAdPowComm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [q]
  refine posDef_iff_dotProduct_mulVec.2 ⟨(posSemidef_sum _ fun τ _ => p.2.posSemidef.conjTranspose_mul_mul_same _).1, fun u u0 => ?_⟩
  obtain ⟨τ, hτ⟩ := not_forall.1 (mt (hKernelTrivial u) u0)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun τ _ => (p.2.posSemidef.conjTranspose_mul_mul_same _).dotProduct_mulVec_nonneg u)
    ⟨τ, Finset.mem_univ _, ?_⟩
  have := p.2.dotProduct_mulVec_pos hτ
  rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
theorem AuxVar2.logDeriv2 (h : AuxVar2 L ε P) : ∃ ω : F →+* SquareMatrix m ℚ, ∀ f, P * hqMem3 F (ω f) = f • P := by
  choose ω e using fun f : F => h.exists_uniform_period_probe (f • P)
  simp only [Matrix.mul_smul, h.perm_apply_eq_of_fixes_torsion] at e
  exact ⟨⟨⟨⟨ω, h.eq_of_proj_mul_ratCastMatrix_eq (by rw [e, one_smul, castMatrix_one4, Matrix.mul_one])⟩, fun a b => h.eq_of_proj_mul_ratCastMatrix_eq (by
      rw [e, castMatrix_mul6, ← Matrix.mul_assoc, e, Matrix.smul_mul, e, smul_smul])⟩, h.eq_of_proj_mul_ratCastMatrix_eq (by rw [e, zero_smul, ratCastMatrix_zero, Matrix.mul_zero]),
    fun a b => h.eq_of_proj_mul_ratCastMatrix_eq (by
      rw [e, show hqMem3 F (ω a + ω b) = hqMem3 F (ω a) + hqMem3 F (ω b) from Matrix.ext fun _ _ => Rat.cast_add _ _, Matrix.mul_add, e, e,
        add_smul])⟩, e⟩
theorem isIrreducibleDatum_of_centralizer_division {D : Datum2} (hyPos : D.y₀ ≠ 0) (c : ∀ a ∈ adCentralizer D.L ℚ, a ≠ 0 → ∃ b, a * b = 1) : W.isIrreducibleDatum D := ⟨hyPos, fun U s => by
  obtain ⟨N, v, p⟩ := exists_cell_projection2 (U := U) ⟨mem_connectedComponentIn D.mem, fun x _ => s x, fun x a => mem_real_span_iff_rho_add_central.2 fun φ => by
    rw [functional_comp_ad_mulVec]; exact s _ x a⟩
  obtain ⟨preimage, q⟩ := LinearGroup.cell_projection_iff.1 p
  have m : LinearGroup.queryKey v ∈ adCentralizer D.L ℚ := mem_centralizer_iff3.2 fun z => ext_iff_mulVec.2 fun a => sub_eq_zero.1 (LinearGroup.inf_killing_orthogonal_eq_bot p ⟨?_, ?_⟩)
  rotate_left
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (q _).1 (s z _ (q a).1)
  · have : (LinearGroup.queryKey v * ad D.L ℚ z) *ᵥ a - (ad D.L ℚ z * LinearGroup.queryKey v) *ᵥ a = ad D.L ℚ z *ᵥ ((N : ℚ) • (1 : SquareMatrix D.n ℚ) - LinearGroup.queryKey v) *ᵥ a -
        ((N : ℚ) • (1 : SquareMatrix D.n ℚ) - LinearGroup.queryKey v) *ᵥ ad D.L ℚ z *ᵥ a := by
      simp only [sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul, one_mulVec, ← mulVec_mulVec]
      abel
    rw [this]
    refine sub_mem (LinearGroup.mem_killing_orthogonal_iff.2 fun x b => ?_) (q _).2
    rw [LinearGroup.bounded_generated_field_properties, killing_ad_mulVec_left]
    exact neg_eq_zero.2 (LinearGroup.mem_killing_orthogonal_iff.1 (q a).2 _ (s z x b))
  by_cases z : LinearGroup.queryKey v = 0
  · refine .inl (le_bot_iff.1 fun x a => LinearGroup.inf_killing_orthogonal_eq_bot p ⟨a, ?_⟩)
    have := (q x).2
    rw [z, sub_zero, smul_mulVec, one_mulVec] at this
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 preimage.ne')).1 this
  · obtain ⟨b, e⟩ := c _ m z
    exact .inr (top_le_iff.1 fun x _ => by rw [← one_mulVec x, ← e, ← mulVec_mulVec]; exact (q _).1)⟩

theorem exists_reduction_data [IsTotallyReal F] {D₀ : Datum2} (s : W.isIrreducibleDatum D₀) (j : SquareMatrix D₀.n ℚ → F) (hFirstCond : j 1 = 1)
    (hRingHom : ∀ a ∈ W.boundedIntegralGeneratorData D₀, ∀ b ∈ W.boundedIntegralGeneratorData D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) :
    ∃ (D : Datum2) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* SquareMatrix D.n ℚ), W.isIrreducibleDatum D ∧ D.n ≤ D₀.n * finrank ℚ F ∧
      W.AdmissibleExtension D₀ D ι 1 X ∧ X ≤ ((discr F).natAbs * (killingMatrix2 D₀.L ℤ).det.natAbs) ^ D.n ∧ Set.range ω = W.boundedIntegralGeneratorData D ∧
      (∀ a ∈ W.boundedIntegralGeneratorData D₀, ι * a = ω (j a) * ι) ∧
      Set.range matrixCentralizer = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : Vec2 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ matrixCentralizer x} : Set (Vec2 D.n ℚ)) := by
  obtain ⟨ε, c, id, ε0, e1, e2⟩ := gradedProjector s j hFirstCond fun a u b v => hRingHom a (mem_centralizer_iff3.1 u) b (mem_centralizer_iff3.1 v)
  obtain ⟨m, P, hm, h⟩ := localShiftPoint c id
  obtain ⟨L', l⟩ := h.uniform_points_of_bounds
  obtain ⟨ω, hω⟩ := h.logDeriv2
  obtain ⟨ι, hι⟩ := h.exists_int_matrix (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ periodPoints2 D₀.L) => h.point2 l hι p
  have gen : ∀ f x, P *ᵥ padicVal F (ω f *ᵥ queryKey ι *ᵥ x) = ε *ᵥ (f • padicVal F x) := fun f x => by
    rw [← ratCastMatrix_mulVec, ← ratCastMatrix_mulVec, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have hDecomp : ∀ x w, P *ᵥ padicVal F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ queryKey ι *ᵥ Pi.single i 1 := fun x w q => h.eq_of_proj_mulVec_eq (by
    rw [show padicVal F (∑ i, ω (w i) *ᵥ queryKey ι *ᵥ Pi.single i 1) = ∑ i, padicVal F (ω (w i) *ᵥ queryKey ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [padicVal, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, ratVecCast_single_one])
  have dq := fun x => hDecomp x (P *ᵥ padicVal F x) (by rw [mulVec_mulVec, h.perm_apply_eq_of_fixes_torsion])
  have hPIntertwines : ∀ x, P * hqMem3 F (ad L' ℚ (queryKey ι *ᵥ x)) = hqMem3 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← ad_ratCast_eq_ratCastMatrix_ad, l, ← ratCastMatrix_mulVec, mulVec_mulVec, hι, h.ad_proj_mulVec_mul_eq, ad_ratCast_eq_ratCastMatrix_ad]
  have hAdIntertwines : ∀ x, queryKey ι * ad D₀.L ℚ x = ad L' ℚ (queryKey ι *ᵥ x) * queryKey ι := fun x => h.eq_of_proj_mul_ratCastMatrix_eq (by
    rw [castMatrix_mul6, castMatrix_mul6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPIntertwines, Matrix.mul_assoc _ P, hι, ← ad_ratCast_eq_ratCastMatrix_ad, mem_centralizer_iff3.1 c])
  have ker := (s.2 (LinearMap.ker (queryKey ι).mulVecLin) fun x y (e : queryKey ι *ᵥ y = 0) => show queryKey ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, hAdIntertwines, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show queryKey ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        ratCastMatrix_zero, Matrix.mul_zero])
  have hOmegaMem : ∀ f, ω f ∈ adCentralizer L' ℚ := fun f => mem_centralizer_iff3.2 fun z => h.eq_of_proj_mul_ratCastMatrix_eq (by
    rw [castMatrix_mul6, castMatrix_mul6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← ad_ratCast_eq_ratCastMatrix_ad, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have hOmegaSurj : ∀ ψ ∈ adCentralizer L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * hqMem3 F (ψ * queryKey ι) ∈ adCentralizer D₀.L F := mem_adCentralizer_of_comm_ratCast fun x => by
      rw [Matrix.mul_assoc, ← castMatrix_mul6, Matrix.mul_assoc, hAdIntertwines, ← Matrix.mul_assoc ψ, mem_centralizer_iff3.1 a, Matrix.mul_assoc, castMatrix_mul6,
        ← Matrix.mul_assoc, hPIntertwines, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [adCentralizer_mul_comm D₀.mem b c, ← Matrix.mul_assoc, h.perm_apply_eq_of_fixes_torsion, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← castMatrix_mul6] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, adCentralizer_mul_comm (pt _ D₀.mem) (hOmegaMem t) (hOmegaMem _), adCentralizer_mul_comm (pt _ D₀.mem) a (hOmegaMem _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.eq_of_proj_mul_ratCastMatrix_eq q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, queryKey ι, (killingMatrix2 L' ℤ).det.natAbs, ω, isIrreducibleDatum_of_centralizer_division (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, hAdIntertwines, fun y a => map_mem_hermitianDomain pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, Set.ext fun ψ => ⟨?_, fun a => hOmegaSurj ψ (mem_centralizer_iff3.2 a)⟩, fun a u => h.eq_of_proj_mul_ratCastMatrix_eq ?_,
    Set.Subset.antisymm ?_ ?_⟩
  · have : D₀.y₀ ∈ project2 ((⊥ : RationalSubspace m).comap (queryKey ι).mulVecLin) := mem_realSpan_comap_iff.2 ((show realMatrix (queryKey ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (realSpan_le_iff (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := hOmegaSurj a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, mem_centralizer_iff3.1 (hOmegaMem _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact mem_centralizer_iff3.1 (hOmegaMem f)
  · rw [castMatrix_mul6, castMatrix_mul6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, ← e1 a (mem_centralizer_iff3.2 u),
      adCentralizer_mul_comm D₀.mem c (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 u))]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨P₀, q⟩ := h.int
    rw [hDecomp (matrixCentralizer x) (optionExtend F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [mapMatrix_mulVec, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (optionExtend F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [cast_single_eq_single]; rfl⟩
  · refine (Submodule.span_le (p := LinearMap.range ((Int.castAddHom ℚ).compLeft (Fin m)).toIntLinearMap)).2 ?_
    rintro _ ⟨b, x, rfl⟩
    obtain ⟨x', q⟩ := h.jet_block_map_eq_top fun i => b * (x i : 𝓞 F)
    refine ⟨x', h.eq_of_proj_mulVec_eq (q.trans (Eq.trans (congrArg _ (funext fun i => ?_)) (gen b (matrixCentralizer x)).symm))⟩
    simp [padicVal, matrixCentralizer]

theorem column_transfer_from_rank_embeddings : ColumnTransferFromRankEmbeddings := fun D₀ s f => ⟨((killingMatrix2 D₀.L ℤ).det.natAbs + 1) * (D₀.n * f), fun F _ _ j hf hFirstCond hRingHom => by
  obtain ⟨D, ι, X, ω, a, b, c, d, e⟩ := exists_reduction_data s j hFirstCond hRingHom
  have b' : D.n ≤ D₀.n * f := b.trans (Nat.mul_le_mul_left _ (by convert hf))
  refine ⟨D, ι, X, ω, a, b'.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), c, d.trans ?_, e⟩
  rw [pow_mul, pow_succ']
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
    (Nat.pow_le_pow_right (by positivity) b')⟩

end PureShimura2.E.Estimates31
