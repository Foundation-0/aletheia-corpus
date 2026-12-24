/- Reading edition
Relates l-adic integral matrices to their reductions modulo lʲ, proving extensionality and
congruence criteria, and shows adelic spans and centralizers are preserved by matrices
arising from Galois actions.
-/

import P.PureShimura.R.RealRepresentationEndomorphisms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.Ab
open Matrix PureShimura2.L PureShimura2.HasPermutationExpansion PadicInt PureShimura2.AdicBranch.M
open Siegel2 (MatrixFamily toR intToRat hcLe2 SymplecticIndex)
open E (ComplexSubfield)
open AdicBranch (IsIntegralAutomorph CombinedMaskIndex cartan_form_lie_y)
open LinearGroup.ResidueSubspaceFamily (taggedConsistencyRows basisCombination_map latticeMap_apply)
variable {n g l : ℕ} [hl : Fact l.Prime] {D : Datum2} {C : D.ThetaFamilyData} {y : Vec2 D.n ℝ} {U V : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : Siegel2.CoordinateFamily g}
  {σ σ' : IsIntegralAutomorph} {a : SquareMatrix D.n ℤ_[l]} {b b' : MatrixFamily g ℤ_[l]} {k k' : ComplexSubfield} (P : Place2 l)

def hFlatRep (j : ℕ) : MatrixFamily g ℤ_[l] →+* MatrixFamily g (ZMod (l ^ j)) := (toZModPow j).mapMatrix
lemma padic_matrix_ext_of_reductions (h : ∀ j, hFlatRep j b = hFlatRep j b') : b = b' := Matrix.ext fun k k' => ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma exists_factor_of_reduction_eq {j : ℕ} (h : hFlatRep j b = hFlatRep j b') : ∃ c, b - b' = (l : ℤ_[l]) ^ j • c := by
  choose c e using fun i i' => Ideal.mem_span_singleton.1 ((ker_toZModPow j).le
    ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun (congrFun h i) i')) : toZModPow j (b i i' - b' i i') = 0))
  exact ⟨of c, Matrix.ext e⟩
def BlockStatementFamily (σ : IsIntegralAutomorph) (τ : Siegel2.CoordinateFamily g) (b : MatrixFamily g ℤ_[l]) : Prop :=
  ∃ v, Siegel2.GaloisCompatibleData σ τ τ v ∧ Siegel2.CongruentMod 3 (v 3) 1 ∧ ∀ j, hFlatRep j b = Siegel2.ThetaAndLieBounds.gatherAt _ (v (l ^ j))
lemma exists_padic_matrix_of_reductions {v} (m : Siegel2.GaloisCompatibleData σ τ τ v) : ∃ b : MatrixFamily g ℤ_[l], ∀ j, hFlatRep j b = Siegel2.ThetaAndLieBounds.gatherAt _ (v (l ^ j)) := by
  have h : ∀ k k' i, (l : ℤ) ^ i ∣ v (l ^ (i + 1)) k k' - v (l ^ i) k k' := fun k k' i => dvd_sub_comm.1 (by
    exact_mod_cast m.action_entry_compatible _ _ blockProjectionMatrix (pow_dvd_pow l i.le_succ) k k')
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ l (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ l (h k k') j⟩
section
variable (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds)
include l1 routing_lower_bound
lemma blockStatement_reduction_eq (h : BlockStatementFamily σ τ b) {v} (m : Siegel2.GaloisCompatibleData σ τ τ v) (c : Siegel2.CongruentMod 3 (v 3) 1) (j : ℕ) : hFlatRep j b = Siegel2.ThetaAndLieBounds.gatherAt _ (v (l ^ j)) :=
  h.elim fun _ h => (h.2.2 j).trans (reductions_agree_of_same_action l1 routing_lower_bound m h.1 c h.2.1 blockProjectionMatrix)
lemma hom (i : C.Support2 k y) (le : k ≤ k') (h : ∀ σ ∈ hgLe2 k', ∃ v, Siegel2.GaloisCompatibleData σ τ τ v ∧ Siegel2.CongruentMod 3 (v 3) 1) :
    ∃ (a : hgLe2 k' →* SquareMatrix D.n ℤ_[l]) (b : hgLe2 k' →* MatrixFamily g ℤ_[l]), ∀ σ, CombinedMaskIndex C σ.1 y y (a σ) ∧ BlockStatementFamily σ.1 τ (b σ) := by
  choose a ha using fun σ : hgLe2 k' => exists_padic_rep_of_fixed_field (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => σ.2 z (le m)
  choose v v1 v2 using fun σ : hgLe2 k' => h σ σ.2
  choose b hb using fun σ => exists_padic_matrix_of_reductions (l := l) (v1 σ)
  have o := (Siegel2.GaloisActionOnDomainPoints.galois_composition_and_level_four l1 routing_lower_bound g).2 1 τ (v1 1).src (.inl (Siegel2.ThetaAndLieBounds.congr_iff_reduce_eq.2 rfl))
  rw [(routing_lower_bound g).1, show intToRat (1 : Siegel2.SubFamily g).1 = 1 from Matrix.map_one _ rfl rfl, ((routing_lower_bound g).2.2.1 τ).1] at o
  exact ⟨⟨⟨a, padic_rep_unique (ha 1) (by simpa [EntrywiseAnalyticAt.P.arithmeticAction_one_apply] using mk_one (C := C) (p := l) i.1 (one_mem _))⟩, fun σ σ' =>
    padic_rep_unique (ha _) (combinedMaskIndex_comp (ha σ') (ha σ))⟩, ⟨⟨b, padic_matrix_ext_of_reductions fun j => (blockStatement_reduction_eq l1 routing_lower_bound ⟨_, v1 1, v2 1, hb 1⟩ o (Siegel2.ThetaAndLieBounds.congr_iff_reduce_eq.2 rfl) j).trans
      ((map_one _).trans (map_one _).symm)⟩, fun σ σ' => padic_matrix_ext_of_reductions fun j => (blockStatement_reduction_eq l1 routing_lower_bound ⟨_, v1 _, v2 _, hb _⟩
        ((Siegel2.GaloisActionOnDomainPoints.galois_composition_and_level_four l1 routing_lower_bound g).1 _ _ _ _ _ _ _ (v1 σ') (v1 σ)) (Siegel2.ThetaAndLieBounds.congr_iff_reduce_eq.2 (by
          rw [map_mul, Siegel2.ThetaAndLieBounds.congr_iff_reduce_eq.1 (v2 σ), Siegel2.ThetaAndLieBounds.congr_iff_reduce_eq.1 (v2 σ'), ← map_mul, mul_one])) j).trans (by
            simp only [map_mul, hb])⟩, fun σ => ⟨ha σ, _, v1 σ, v2 σ, hb σ⟩⟩
end
def matrix_point_norm_two_sided : ℤ_[l] →+* ℂ := P.j.comp Coe.ringHom
lemma padicInt_image_mem_valuationSubring (a : ℤ_[l]) : matrix_point_norm_two_sided P a ∈ P.O := (P.int a).2 a.2
lemma prod_mul_pow_eq_prod_updates (z : ℂ) : ∃ j, (l : ℂ) ^ j * z ∈ P.O := by
  have m : ∀ j, (l : ℂ) ^ j ∈ P.O := fun j => pow_mem (natCast_mem _ l) j
  let V := P.O.ofLE ⟨⟨⟨⟨{z | ∃ j, (l : ℂ) ^ j * z ∈ P.O}, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
    rw [pow_add, mul_mul_mul_comm]; exact mul_mem p q⟩⟩, 0, by simp⟩, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
      convert add_mem (mul_mem (m j) p) (mul_mem (m i) q) using 1; ring⟩, 0, by simp⟩, fun ⟨i, p⟩ => ⟨i, by
        rw [mul_neg]; exact neg_mem p⟩⟩ fun z h => ⟨0, by rwa [pow_zero, one_mul]⟩
  have f : ∀ x : P.j.fieldRange, x.1 ∈ V := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨j, h⟩ := pow_unbounded_of_one_lt ‖x‖ (Nat.one_lt_cast.2 hl.out.one_lt)
    refine ⟨j, ?_⟩
    rw [← map_natCast P.j, ← map_pow, ← map_mul, P.int, norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact inv_mul_le_one_of_le₀ h.le (by positivity)
  exact (IsIntegrallyClosed.isIntegral_iff.1 ((P.alg z).isIntegral.map_of_comp_eq (T := V) (P.j.fieldRange.subtype.codRestrict V f)
    (RingHom.id ℂ) rfl)).elim fun b e => (show b.1 = z from e) ▸ b.2
omit hl in
lemma dvd_sub_iff_reduction_eq {N : ℕ} {x z : Vec2 n ℤ} : (∀ i, (N : ℤ) ∣ (x - z) i) ↔ intCastVec (ZMod N) x = intCastVec (ZMod N) z := LinearGroup.IntegralAdjointCasts.forall_dvd_iff_reduce_eq
omit hl in
lemma intCast_mulVec6 (R : Type) [CommRing R] (A : SquareMatrix n ℤ) (x : Vec2 n ℤ) : intCastVec R (A *ᵥ x) = A.map (Int.castRingHom R) *ᵥ intCastVec R x := comp_mulVec_map _ A x
lemma reduce2 {j : ℕ} {w : SquareMatrix D.n ℤ} (h : gatherAt j a = hControl5 _ w) (x : Vec2 D.n ℤ) : toZModPow j ∘ (a *ᵥ intCastVec ℤ_[l] x) = intCastVec _ (w *ᵥ x) := by
  rw [comp_mulVec_map, ringHom_comp_intCast, intCast_mulVec6]
  exact congrArg (· *ᵥ _) h
lemma eq_of_forall_toZModPow_eq {x z : Vec2 n ℤ_[l]} (h : ∀ j, toZModPow j ∘ x = toZModPow j ∘ z) : x = z :=
  funext fun i => ext_of_toZModPow.1 fun j => congrFun (h j) i
lemma map_mulVec_intCast (a : SquareMatrix n ℤ_[l]) (x : Vec2 n ℤ) : a.map (matrix_point_norm_two_sided P) *ᵥ intCastVec ℂ x = matrix_point_norm_two_sided P ∘ (a *ᵥ intCastVec _ x) := by rw [comp_mulVec_map, ringHom_comp_intCast]; rfl
lemma restrictedStabilizer (hAuxInput13 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (t : D.IsMinimalLie U y) (m : CombinedMaskIndex C σ y y a) : degreeBlock U ≤ (degreeBlock U).comap (a.map (matrix_point_norm_two_sided P)).mulVecLin := by
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  obtain ⟨Q, cartanForm_map_one, complement_mul_add⟩ := hom_isSaturated U
  refine complexSpan_le_iff.2 fun x hx => ?_
  have e : intToPadicMatrix Q *ᵥ a *ᵥ intCastVec ℤ_[l] x = a *ᵥ intCastVec ℤ_[l] x := eq_of_forall_toZModPow_eq fun j => by
    obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := hAuxInput13 D C σ y w U m t _ (blockProjectionMatrix (p := l) (j := j)) x hx
    rw [comp_mulVec_map, reduce2 (r j), dvd_sub_iff_reduction_eq.1 dvd_of_hat_eq_zero, ← gatherAt, reduce_cast_int_matrix]
    exact (intCast_mulVec6 _ Q z).symm.trans (congrArg _ (complement_mul_add z hOneLeZ2))
  change a.map (matrix_point_norm_two_sided P) *ᵥ intCastVec ℂ x ∈ degreeBlock U
  rw [map_mulVec_intCast, ← e, comp_mulVec_map, pi_eq_sum_univ' (matrix_point_norm_two_sided P ∘ _), mulVec_sum]
  refine sum_mem fun i _ => ?_
  rw [mulVec_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← sum_single_mul_eq (Int.castRingHom ℂ), show (matrix_point_norm_two_sided P).mapMatrix (intToPadicMatrix Q) = (Int.castRingHom ℂ).mapMatrix Q from
    Matrix.ext fun _ _ => map_intCast (matrix_point_norm_two_sided P) _, ← comp_mulVec_map]
  exact complexSpan_le_iff.1 le_rfl _ (cartanForm_map_one _)
lemma centralizer_span_invariant (t1 : StabilizerFixesCentralizerModLevel) (m : CombinedMaskIndex C σ y y a) : degreeBlock (traceOrthogonalCenter y) ≤ (degreeBlock (traceOrthogonalCenter y)).comap (a.map (matrix_point_norm_two_sided P)).mulVecLin := by
  obtain ⟨w, m', r⟩ := mk_iff.1 m
  refine complexSpan_le_iff.2 fun x hx => ?_
  change a.map (matrix_point_norm_two_sided P) *ᵥ intCastVec ℂ x ∈ degreeBlock (traceOrthogonalCenter y)
  rw [map_mulVec_intCast, show a *ᵥ intCastVec ℤ_[l] x = intCastVec ℤ_[l] x from eq_of_forall_toZModPow_eq fun j => by
    rw [reduce2 (r j), ringHom_comp_intCast]
    exact dvd_sub_iff_reduction_eq.1 fun i => t1 D C σ y w m' x (mem_realSpan_centralizer_iff.1 (cast_mem_realSpan hx.2) y (admissible_minimal_subspace (mem_X_of m).1).2.2) _ i blockProjectionMatrix, ringHom_comp_intCast]
  exact complexSpan_le_iff.1 le_rfl _ hx
lemma entry_close_iff_reduction_eq {j : ℕ} {a b : SquareMatrix n ℤ_[l]} : (∀ i i', ‖cartan_form_lie_y a i i' - cartan_form_lie_y b i i'‖ ≤ ((l : ℝ) ^ j)⁻¹) ↔ gatherAt j a = gatherAt j b := by
  rw [reduce_eq_iff_norm_le, _root_.zpow_neg, zpow_natCast]; rfl
lemma adicSpan_invariant (s : σ ∈ hgLe2 k) (m : CombinedMaskIndex C σ y y a) : projective_height_properties C k y P ≤ (projective_height_properties C k y P).comap (a.map (matrix_point_norm_two_sided P)).mulVecLin := Submodule.span_le.2 (by
  rintro _ ⟨u, G, x, ⟨σ', s', m'⟩, t, ⟨g1, g2⟩, rfl⟩
  obtain ⟨G, rfl⟩ : ∃ G₀, G = cartan_form_lie_y G₀ := ⟨fun i i' => ⟨G i i', sub_add_cancel (G i i') (u (l ^ 0) i i') ▸
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using t 0 i i') (Padic.norm_int_le_one _))⟩, rfl⟩
  obtain ⟨a', m₁, e⟩ := exists_inv2 m
  replace e := mul_eq_one_comm.1 e
  obtain ⟨w, m₂, r⟩ := mk_iff.1 (combinedMaskIndex_comp (combinedMaskIndex_comp m₁ (mk_iff.2 ⟨u, m', fun j => ((entry_close_iff_reduction_eq (b := intToPadicMatrix _)).1 (t j)).trans (reduce_cast_int_matrix _)⟩)) m)
  have q : ∀ a b : SquareMatrix D.n ℤ_[l], cartan_form_lie_y (a * b) = cartan_form_lie_y a * cartan_form_lie_y b := fun a b => Matrix.map_mul (f := Coe.ringHom)
  have cartanForm_map_one : cartan_form_lie_y (1 : SquareMatrix D.n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
  have e' : cartan_form_lie_y a * cartan_form_lie_y a' = 1 := by rw [← q, e, cartanForm_map_one]
  refine Submodule.subset_span ⟨w, _, cartan_form_lie_y a *ᵥ x, ⟨_, mul_mem s (mul_mem (show σ' ∈ hgLe2 k from s') (inv_mem s)), m₂⟩,
    fun j => (entry_close_iff_reduction_eq (b := intToPadicMatrix _)).2 ((r j).trans (reduce_cast_int_matrix _).symm), ⟨?_, ?_⟩, (comp_mulVec_map P.j (cartan_form_lie_y a) x).symm⟩
  · rw [← cartanForm_map_one] at g1 ⊢
    exact entry_close_iff_reduction_eq.2 (by rw [map_mul, map_mul, entry_close_iff_reduction_eq.1 g1, map_one, one_mul, ← map_mul, e, map_one])
  rw [show ad D.L ℚ_[l] (cartan_form_lie_y a *ᵥ x) = cartan_form_lie_y a * ad D.L ℚ_[l] x * cartan_form_lie_y a' from (isHom_intMatrixToReal Coe.ringHom (padic_rep_is_automorphism m).2).ad_mulVec_eq_conj e' x]
  convert (g2.mul_left (cartan_form_lie_y a)).mul_right (cartan_form_lie_y a') using 2 with i
  rw [mul_smul_comm, smul_mul_assoc, show cartan_form_lie_y (a * (G * a')) - 1 = cartan_form_lie_y a * (cartan_form_lie_y G - 1) * cartan_form_lie_y a' by
    rw [q, q, mul_sub, sub_mul, mul_one, e', mul_assoc]]
  exact congrArg _ (Units.conj_pow ⟨_, _, e', mul_eq_one_comm.1 e'⟩ _ _))
omit hl in
lemma degreeBlock_sup : degreeBlock (U ⊔ V) = degreeBlock U ⊔ degreeBlock V := le_antisymm (span_le_of_real_mem fun x m => by
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  rw [ratCast_add, complexify_eq_linear, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨u, p, rfl⟩) (Submodule.subset_span ⟨v, q, rfl⟩))
  (sup_le (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_left))
    (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_right)))
lemma sup_degreeBlock_le_comap (hAuxInput13 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (t1 : StabilizerFixesCentralizerModLevel) (d : isAdmissible y U V) (s : σ ∈ hgLe2 k) (m : CombinedMaskIndex C σ y y a) :
    hSignSq C k y P ⊔ degreeBlock V ≤ (hSignSq C k y P ⊔ degreeBlock V).comap (a.map (matrix_point_norm_two_sided P)).mulVecLin := by
  have hInvariantPair : ∀ {A B : Condition D.n ℂ}, A ≤ A.comap (a.map (matrix_point_norm_two_sided P)).mulVecLin → B ≤ B.comap (a.map (matrix_point_norm_two_sided P)).mulVecLin →
      A ⊔ B ≤ (A ⊔ B).comap (a.map (matrix_point_norm_two_sided P)).mulVecLin := fun p q =>
    sup_le (p.trans (Submodule.comap_mono le_sup_left)) (q.trans (Submodule.comap_mono le_sup_right))
  refine hInvariantPair ?_ (restrictedStabilizer P hAuxInput13 d.1.1 m)
  rw [hSignSq, ← d.2.2.1, degreeBlock_sup]
  exact inf_le_inf (hInvariantPair (restrictedStabilizer P hAuxInput13 d.1.1 m) (restrictedStabilizer P hAuxInput13 d.2.1 m)) (hInvariantPair (adicSpan_invariant P s m) (centralizer_span_invariant P t1 m))
omit hl in
lemma localShiftPoint {m : ℕ} (h : ∀ a, matrixCentralizer a ∈ U → ∃ A, intToRat A = (m : ℚ) • ρ (matrixCentralizer a)) : ∃ B : Fin D.n → MatrixFamily g ℤ,
    (∀ a, matrixCentralizer a ∈ U → intToRat (taggedConsistencyRows ℤ B a) = (m : ℚ) • ρ (matrixCentralizer a)) ∧ ∀ x ∈ degreeBlock U, taggedConsistencyRows ℂ B x = (m : ℂ) • guardedPhi ρ ℂ x := by
  obtain ⟨Q, cartanForm_map_one, complement_mul_add⟩ := hom_isSaturated U
  choose B hB using fun i => h _ (cartanForm_map_one (Pi.single i 1))
  have e : ∀ a, matrixCentralizer a ∈ U → intToRat (taggedConsistencyRows ℤ B a) = (m : ℚ) • ρ (matrixCentralizer a) := fun a p => by
    rw [LinearGroup.ResidueSubspaceFamily.castRat_basisCombination, ← congrArg (fun a => ρ (matrixCentralizer a)) (complement_mul_add a p), LinearGroup.int_cast_mulVec_rat]
    exact LinearMap.congr_fun (g := (m : ℚ) • ρ ∘ₗ (LinearGroup.queryKey Q).mulVecLin) ((Pi.basisFun ℚ _).ext fun i => by
      rw [Pi.basisFun_apply, LinearGroup.ResidueSubspaceFamily.basisCombination_single, hB, LinearGroup.int_cast_mulVec_rat, show matrixCentralizer (Pi.single i 1) = _ from sum_single_mul_eq (Int.castRingHom ℚ) i]; rfl) _
  refine ⟨B, e, (complexSpan_le_iff (W := LinearMap.eqLocus (taggedConsistencyRows ℂ B) ((m : ℂ) • guardedPhi ρ ℂ))).2 fun a p => ?_⟩
  change taggedConsistencyRows ℂ B _ = (m : ℂ) • guardedPhi ρ ℂ _
  rw [intCastVec, ← basisCombination_map, ← intCastVec, ← ratCast_intVector_eq, complexify_ratCast2, linearExtension_ratCast]
  ext i j
  simpa [intToRat] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun (e a p) i) j)
lemma intertwines_on_degreeBlock (hAuxInput13 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (t : D.IsMinimalLie U y) {m : ℕ} (m0 : m ≠ 0) (h : ∀ a, matrixCentralizer a ∈ U → ∃ A, intToRat A = (m : ℚ) • ρ (matrixCentralizer a))
    (hSelfRel : CombinedMaskIndex C σ y y a) {u v} (mu : C.GaloisCompatibleData σ y y u) (hb : ∀ j, hFlatRep j b = Siegel2.ThetaAndLieBounds.gatherAt _ (v (l ^ j))) (localReg : CongruenceCompatible U ρ u v) :
    ∀ x ∈ degreeBlock U, b.map (matrix_point_norm_two_sided P) * guardedPhi ρ ℂ x = guardedPhi ρ ℂ (a.map (matrix_point_norm_two_sided P) *ᵥ x) * b.map (matrix_point_norm_two_sided P) := fun x hx => by
  obtain ⟨B, hBSpec, hBAux⟩ := localShiftPoint h
  obtain ⟨d, d0, localReg⟩ := localReg
  refine smul_right_injective _ ((Nat.cast_ne_zero (R := ℂ)).2 m0) (show (m : ℂ) • _ = (m : ℂ) • _ from ?_)
  rw [← mul_smul_comm, ← hBAux x hx, ← smul_mul_assoc, ← hBAux (a.map (matrix_point_norm_two_sided P) *ᵥ x) (restrictedStabilizer P hAuxInput13 t hSelfRel hx)]
  refine (complexSpan_le_iff (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (matrix_point_norm_two_sided P)) ∘ₗ taggedConsistencyRows ℂ B) (LinearMap.mulRight ℂ (b.map (matrix_point_norm_two_sided P)) ∘ₗ
    taggedConsistencyRows ℂ B ∘ₗ (a.map (matrix_point_norm_two_sided P)).mulVecLin))).2 (fun x hx => ?_) hx
  have e : d • (b * taggedConsistencyRows _ B (intCastVec _ x)) = d • (taggedConsistencyRows _ B (a *ᵥ intCastVec _ x) * b) := (padic_matrix_ext_of_reductions fun j => by
    have hProductPos := Nat.mul_pos d0 (blockProjectionMatrix (p := l) (j := j))
    obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := hAuxInput13 D C σ y u U mu t _ hProductPos x hx
    have c : ∀ x, matrixCentralizer x ∈ U → matrixCentralizer (m • x) ∈ U ∧ intToRat (d • taggedConsistencyRows ℤ B x) = (d : ℚ) • ρ (matrixCentralizer (m • x)) := fun x p => by
      rw [show matrixCentralizer (m • x) = (m : ℚ) • matrixCentralizer x from funext fun i => by simp [matrixCentralizer], map_smul, ← hBSpec x p]
      exact ⟨U.smul_mem _ p, Siegel2.GaloisActionOnDomainPoints.intToRat_smul d _⟩
    have := Siegel2.ThetaAndLieBounds.congr_iff_reduce_eq.1 (localReg _ blockProjectionMatrix _ _ _ _ (c x hx).1 (c z hOneLeZ2).1 (fun i => by
      rw [mulVec_smul, ← smul_sub]; exact (dvd_of_hat_eq_zero i).mul_left m) (c x hx).2 (c z hOneLeZ2).2)
    have r : ∀ x, hFlatRep j (taggedConsistencyRows _ B x) = taggedConsistencyRows _ B (toZModPow (p := l) j ∘ x) := fun x => basisCombination_map _ x
    have r' : ∀ x, Siegel2.ThetaAndLieBounds.gatherAt (l ^ j) (taggedConsistencyRows _ B x) = taggedConsistencyRows _ B (intCastVec _ x) := fun x => basisCombination_map _ x
    simp only [map_mul, map_nsmul, mul_smul_comm, smul_mul_assoc, r, r', hb, ringHom_comp_intCast] at this ⊢
    rwa [reduce2 (gatherAt_eq_of_congr hSelfRel mu hProductPos (dvd_mul_left _ _) LinearGroup.congr_refl2), dvd_sub_iff_reduction_eq.1 fun i => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ d)).trans (dvd_of_hat_eq_zero i)])
  replace e : b * taggedConsistencyRows _ B (intCastVec _ x) = taggedConsistencyRows _ B (a *ᵥ intCastVec _ x) * b :=
    Matrix.ext fun p q => smul_right_injective ℤ_[l] d0.ne' (congrFun (congrFun e p) q)
  change b.map (matrix_point_norm_two_sided P) * taggedConsistencyRows ℂ B (intCastVec ℂ x) = taggedConsistencyRows ℂ B (a.map (matrix_point_norm_two_sided P) *ᵥ intCastVec ℂ x) * b.map (matrix_point_norm_two_sided P)
  rw [map_mulVec_intCast, ← ringHom_comp_intCast (matrix_point_norm_two_sided P), ← basisCombination_map, ← basisCombination_map, ← Matrix.map_mul, ← Matrix.map_mul, e]
lemma extended_group_law_consequences {M : Submodule ℤ_[l] (MatrixFamily g ℤ_[l])} (h : ∀ j, ∃ B ∈ M, hFlatRep j b = hFlatRep j B) : b ∈ M :=
  (Submodule.Quotient.mk_eq_zero M).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := MatrixFamily g ℤ_[l] ⧸ M) (Ideal.span {(l : ℤ_[l])})
    (Ideal.span_singleton_ne_top p_nonunit)).le ((Submodule.mem_iInf _).2 fun j => by
      obtain ⟨B, m, e⟩ := h j
      obtain ⟨c, e⟩ := exists_factor_of_reduction_eq e
      rw [eq_add_of_sub_eq e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero M).2 m, add_zero, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) j) trivial))
variable (U ρ τ k) in
def SubFamily (t : ℕ) : Prop := Siegel2.PrimePowerOrbitLocalSpec (ρ '' U) t ∧ ∀ A, intToRat A ∈ ρ '' U → ∀ N, 0 < N → ∃ B ∈ AddSubgroup.closure
  {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ Siegel2.GaloisCompatibleData σ τ τ v ∧ Siegel2.CongruentMod 3 (v 3) 1 ∧ w = v N}, Siegel2.CongruentMod N (t • A) B
lemma height_bound_of_growth_and_placement (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) {t : ℕ} (h : SubFamily U ρ τ k t) {W : Submodule P.O (MatrixFamily g ℂ)}
    (w : ∀ σ ∈ hgLe2 k, ∀ v, Siegel2.GaloisCompatibleData σ τ τ v → ∃ b, BlockStatementFamily σ τ b ∧ b.map (matrix_point_norm_two_sided P) ∈ W) :
    ∀ x ∈ degreeBlock U, IsIntegralMatrix2 P.O (guardedPhi ρ ℂ x) → (t : ℂ) • guardedPhi ρ ℂ x ∈ W := fun x hx o => by
  let φ : MatrixFamily g ℚ →ₗ[ℚ] SymplecticIndex g × SymplecticIndex g → ℚ := ⟨⟨fun A p => A p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨Q, cartanForm_map_one, complement_mul_add⟩ := hom_isSaturated (U.map (φ ∘ₗ ρ))
  let M : Submodule ℤ_[l] (MatrixFamily g ℤ_[l]) := ⟨W.toAddSubmonoid.comap (matrix_point_norm_two_sided P).mapMatrix, fun c b m => show (c • b).map (matrix_point_norm_two_sided P) ∈ W from Set.mem_of_eq_of_mem
    (Matrix.map_smul' (matrix_point_norm_two_sided P) c b (map_mul (matrix_point_norm_two_sided P))) (W.smul_mem ⟨_, padicInt_image_mem_valuationSubring P c⟩ m)⟩
  have r : ∀ j A, hFlatRep j ((Int.castRingHom ℤ_[l]).mapMatrix A) = Siegel2.ThetaAndLieBounds.gatherAt (g := g) _ A := fun j A => Matrix.ext fun _ _ => map_intCast (toZModPow j) _
  have k : ∀ A, intToRat A ∈ ρ '' U → (t : ℂ) • A.map (Int.cast : ℤ → ℂ) ∈ W := fun A m => by
    have : (Int.castRingHom ℤ_[l]).mapMatrix (t • A) ∈ M := extended_group_law_consequences fun j => by
      obtain ⟨B, m, e⟩ := h.2 A m _ (blockProjectionMatrix (p := l) (j := j))
      obtain ⟨b, p, q⟩ := (AddSubgroup.closure_le ((M.toAddSubgroup.map (hFlatRep j).toAddMonoidHom).comap
        (Siegel2.ThetaAndLieBounds.gatherAt (l ^ j)).toAddMonoidHom)).2 (by
          rintro _ ⟨σ, v, s, m, c, rfl⟩
          exact (w σ s v m).imp fun b p => ⟨p.2, blockStatement_reduction_eq l1 routing_lower_bound p.1 m c j⟩) m
      exact ⟨b, p, (r j _).trans ((Siegel2.ThetaAndLieBounds.congr_iff_reduce_eq.1 e).trans q.symm)⟩
    exact Set.mem_of_eq_of_mem (y := (matrix_point_norm_two_sided P).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (t • A))) (Matrix.ext fun i j =>
      ((map_intCast (matrix_point_norm_two_sided P) (t * A i j)).trans ((Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast t)))).symm) this
  have e : guardedPhi ρ ℂ x = ∑ q : SymplecticIndex g × SymplecticIndex g, guardedPhi ρ ℂ x q.1 q.2 • (of fun i j => Q (i, j) q).map (Int.cast : ℤ → ℂ) := by
    clear o
    induction hx using Submodule.span_induction with
    | mem x m =>
      obtain ⟨x, m, rfl⟩ := m
      obtain ⟨d, A, d0, e⟩ := Siegel2.GaloisActionOnDomainPoints.exists_integral_matrix_multiple (ρ x)
      have e' : ∀ i j, (A i j : ℂ) = d * ρ x i j := fun i j => by
        simpa [intToRat] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun e i) j)
      ext i j
      have := congrArg (Int.cast : ℤ → ℂ) (congrFun (complement_mul_add (fun p => A p.1 p.2) ⟨(d : ℚ) • x, U.smul_mem _ m,
        congrArg φ ((map_smul _ _ _).trans e.symm)⟩) (i, j))
      simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, e', mul_left_comm _ (d : ℂ), ← Finset.mul_sum] at this
      simpa only [complexify_ratCast2, linearExtension_ratCast, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul, mul_comm] using
        (mul_left_cancel₀ (Nat.cast_ne_zero.2 d0.ne') this).symm
    | zero => simp
    | add x z _ _ p q => simpa only [map_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib] using congrArg₂ (· + ·) p q
    | smul c x _ p => simpa only [map_smul, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] using congrArg (c • ·) p
  rw [e, Finset.smul_sum]
  refine sum_mem fun q _ => ?_
  rw [smul_comm]
  obtain ⟨u, m, e⟩ := cartanForm_map_one (Pi.single q 1)
  exact W.smul_mem ⟨_, o q.1 q.2⟩ (k _ ⟨u, m, Matrix.ext fun i j => (congrFun e (i, j)).trans (by simp [intToRat])⟩)

end PureShimura2.BinaryPolynomial2.Ab
