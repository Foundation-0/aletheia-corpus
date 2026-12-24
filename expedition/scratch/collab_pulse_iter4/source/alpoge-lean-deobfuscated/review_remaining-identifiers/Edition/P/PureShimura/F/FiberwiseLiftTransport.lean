/- Reading edition
Develops minors of weight blocks, compatibility of matrix data, transport of split gadgets
under translations and Hecke-type correspondences, and shows fiberwise lift data survives
restriction and transport along covering maps.
-/

import P.PureShimura.C.CoverCompositionAndEtaleness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.N
open Matrix LatticeModel LatticeModel.TriBits LatticeModel.K LatticeModel.A
open Datum2 hiding mk
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : degreeFactor2 p W m} {H : Transfer4.WeightedLieData n l} {μ : Fin l → ℤ} {g g' G G' : SquareMatrix n A}
theorem exists_lower_of_finite_union {ι : Type} [Fintype ι] (d : U.Db) {𝒪 : ι → Set (U.S →+* W)} (h : U.Lower2 {z | ∃ i, z ∈ 𝒪 i}) : ∃ i, U.Lower2 (𝒪 i) := by
  by_contra! k
  simp only [degreeFactor2.Lower2, not_forall] at k
  choose f a b using k
  obtain ⟨i, -, t⟩ := Ideal.IsPrime.prod_mem_iff.1 (Ideal.mem_span_singleton.2 (h (∏ i, f i) fun z s ⟨i, o⟩ =>
    (a i z s o).trans (map_dvd z (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))))
  exact b i (Ideal.mem_span_singleton.1 t)
def withTensor (U : degreeFactor2 p W m) {τ : Fin m → U.S} (h : isEtaleModP p (eval₂Hom U.j τ)) : degreeFactor2 p W m := ⟨U.S, U.j, τ, U.pad, h⟩
theorem minor_det_mul (h : ∀ k j, H.wt k ⬝ᵥ μ ≠ 1 → H.wt j ⬝ᵥ μ = 1 → g' k j = 0) : weightOneMinor H μ (g * g') = weightOneMinor H μ g * weightOneMinor H μ g' := by
  refine (congrArg det (Matrix.ext fun i j => ?_)).trans (det_mul _ _)
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i => H.wt i ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := Finset.univ) fun (k : {i // ¬ _}) _ => by rw [h k j k.2 j.2, mul_zero], add_zero]
  rfl
theorem minor_unit_iff (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (o : (p : A) = 0) (n : HasIndexFactorization p H μ ⊤ G) (f : isWeightTriangular H μ g) (u : IsUnit g.det) (f' : isWeightTriangular H μ g')
    (u' : IsUnit g'.det) (h : G' * g = g' * G) : IsUnit (weightOneMinor H μ G) ↔ IsUnit (weightOneMinor H μ G') := by
  have k : ∀ {g g' : SquareMatrix _ A}, isWeightTriangular H μ g' → weightOneMinor H μ (g * g') = _ := fun f =>
    minor_det_mul fun k j a b => f k j (b ▸ (abs_le.1 (w k)).2.lt_of_ne a)
  have v : ∀ {g : SquareMatrix _ A}, isWeightTriangular H μ g → IsUnit g.det → IsUnit (weightOneMinor H μ g) := fun f u => .of_mul_eq_one_right _ (by
    rw [← k f, nonsing_inv_mul _ u, weightOneMinor, submatrix_one _ Subtype.val_injective, det_one])
  obtain ⟨t, -, rfl⟩ := n
  have s := (k f).symm.trans ((congrArg _ h).trans (minor_det_mul fun k j a _ => by
    have := (abs_le.1 (w k)).2
    rw [hCofWeight, diagonal_mul, o, zero_pow (by omega), zero_mul]))
  exact ⟨fun a => isUnit_of_mul_isUnit_left (s ▸ (v f' u').mul a :), fun a => isUnit_of_mul_isUnit_right (s ▸ a.mul (v f u) :)⟩
end

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : LevelStructure2 e L} {b b' : LevelStructure2 e L'} {c : LevelStructure2 e L''}
  {α α' β β' : SquareMatrix D.n ℚ} {U : LocalChart4 e} {A : Type} [CommRing A] {y y' y'' : Vec2 D.n ℝ} {k k' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {E E' : EnvironmentMatrix e}
  {ξ : a.R →+* e.w.V} {baseHom2 : a'.R →+* e.w.V} {Γ : SquareMatrix e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R}
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
theorem compatible_trans {x : a.R →+* A} {x' x'' s t} (h : TriBits a b x x' s) (k : TriBits b c x' x'' t) : TriBits a c x x'' (t * s) :=
  fun φ φ' d => PureShimura2.IsPrimrecBoundedIndex.connection_trans (h φ (.id _) d) (k _ φ' d)
theorem compatible_symm2 {x : a.R →+* A} {x'} (h : TriBits a b x x' (g.1.map x)) : TriBits b a x' x (g⁻¹.1.map x) :=
  fun φ φ' d => inv_eq_left_inv (X.map_inv_mul_eq_one (g := g) x) ▸ gaugeRelation_symm_of_isUnit (.of_mul_eq_one _ (X.map_mul_inv_eq_one2 x)) (h φ' φ d)
theorem hint (h : IsBoundedIsogeny D D (p ^ j) α) (q) : densityProperty q 1 (auxWidth p α) := (entry_bound_of_admissible h).mono (by rw [Nat.cast_pow, norm_pow, hNormLeR fact_prime, one_pow, inv_one])
variable (D j) in
theorem weightLevelSet [NeZero L] : ∃ k : SquareMatrix D.n (ZMod L) → SquareMatrix D.n (HasBoundedProjectiveCoords p), ∀ α, IsBoundedIsogeny D D (p ^ j) α → ∃ s, congruentModAwayFromP L (auxWidth p α) (k s) :=
  ⟨fun s => auxWidth p (((p : ℚ) ^ j)⁻¹ • s.map fun v => ((v.val : ℤ) : ℚ)), fun α h => by
    obtain ⟨Z, z⟩ := (absoluteHeight_iff.1 h).2.2.2.2.1
    refine ⟨Z.map Int.cast, congruentMod_of_eqv fact_prime ⟨j, Z.map (· / L), ?_⟩⟩
    rw [smul_sub, smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 fact_prime.ne_zero)), ← Nat.cast_pow, ← z]
    ext i l
    simp only [Transfer4.queryKey, Matrix.sub_apply, map_apply, Matrix.smul_apply, smul_eq_mul, ZMod.val_intCast]
    exact_mod_cast sub_eq_of_eq_add' (Int.emod_add_mul_ediv _ _).symm⟩
theorem conj_translate (c : d.Coprime p) (h : IsBoundedIsogeny D D d β) (h' : IsBoundedIsogeny D D d β') : IsInvariantFamily e N α y → IsInvariantFamily e N (β' * α * β⁻¹) (translateWitt β y) :=
  fun ⟨_, _, _, τ, w, r1, r2, hImageEq, evalFour, hRAux, hGrowth, hCoordEq, hThetaEstimate, hAuxBound⟩ => ⟨_, _, _, τ, w, c.mul_left r1, isogeny_trans h r2, isogeny_trans h' hImageEq,
    by rw [evalFour, rational_action_mul], hRAux, hGrowth, hCoordEq, hThetaEstimate, by rw [mul_assoc, ← mul_assoc β⁻¹, admissible_inv_mul h, one_mul, mul_assoc, hAuxBound, mul_assoc]⟩
theorem exists_translate_gadget (t : IsSplitGadget e N a a' k α y ξ baseHom2 Γ) (u : a.On2 ξ y' E) (u' : a'.On2 baseHom2 y'' E') :
    ∃ β, y'' = translateWitt β y' ∧ IsSplitGadget e N a a' k β y' ξ baseHom2 Γ ∧ (IsInvariantFamily e N α y → IsInvariantFamily e N β y') := by
  obtain ⟨h, cg, F, F', v, v', t⟩ := t
  obtain ⟨γ, m, rfl, rfl⟩ := (X.chart_iff_exists_congruence v).1 u
  obtain ⟨γ', m', rfl, rfl⟩ := (X.chart_iff_exists_congruence v').1 u'
  have s : translateWitt (castMap2 γ') (translateWitt α y) = translateWitt (castMap2 γ' * α * (castMap2 γ)⁻¹) (translateWitt (castMap2 γ) y) := by rw [rational_action_mul, X.translate_inv_translate (height_of_mem_congruence m), rational_action_mul]
  refine ⟨_, s, ⟨by simpa using isogeny_trans (isogeny_trans (height_of_mem_congruence m') h) (admissible_inv (height_of_mem_congruence m)), sameValueAt_trans ?_ cg, E, E', u, s ▸ u', ?_⟩,
    conj_translate (Nat.coprime_one_left p) (height_of_mem_congruence m) (height_of_mem_congruence m')⟩
  · have := congr_mul_right (fun q => (hint (p := p) h q).densityOne_mul (entry_bound_one_castInt γ⁻¹)) (congruent_one_of_mem_congruence m' fact_prime)
    rw [one_mul] at this
    have := sameValueAt_trans this (congruentMod_mul_left (hint h) (congruent_one_of_mem_congruence (inv_mem m) fact_prime))
    rwa [mul_one, ← adelic_map_mul, ← adelic_map_mul, ← castGL_inv, ← mul_assoc] at this
  · refine X.mul_right_cancel_of_hom (height_of_mem_congruence m) ?_
    rw [Matrix.mul_assoc _ E, ← t, Matrix.smul_mul, Matrix.mul_assoc E', Matrix.mul_assoc E', ← rat_cast_int_matrix_mulVec, ← rat_cast_int_matrix_mulVec, mul_assoc,
      admissible_inv_mul (height_of_mem_congruence m), mul_one]
variable (κ : X.KeyAssumptions e) (three_dvd_three_mul : 3 ∣ L)
include κ three_dvd_three_mul
theorem gadget_param_unique (hDetermining : PureShimura2.E.SourceSlot D) (t : IsSplitGadget e N a a' k α y ξ baseHom2 Γ) (t' : IsSplitGadget e N a a' k' α' y ξ baseHom2 Γ) (s : translateWitt α y = translateWitt α' y) : α = α' := by
  obtain ⟨-, -, F, F', v, v', t⟩ := t
  obtain ⟨-, -, _, _, u, u', t'⟩ := t'
  obtain rfl := X.frame_unique_of_three_dvd κ.monic_relation_bound three_dvd_three_mul u v
  obtain rfl := X.frame_unique_of_three_dvd κ.monic_relation_bound three_dvd_three_mul u' (s ▸ v')
  have t := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (fact_prime (p := p)).ne_zero)) (t.trans t'.symm)
  refine Matrix.ext fun i j => sub_eq_zero.1 (congrFun (hDetermining (fun i => α i j - α' i j) fun y m => funext fun i => ?_) i)
  have := ((a'.fr _ _ _ v').2.1.2.2.1 (permutationTags (countable_algebraicClosure_rat fun i => α i j - α' i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, permutationTags, countable_algebraicClosure_rat, mul_sub, sub_eq_zero, Matrix.mul_apply] using congrFun₂ t r j) y m
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ i).trans (B.ad_map_ringHom Complex.ofRealHom y ▸ congrFun this i))
theorem gadget_pullback (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (l : 3 ∣ L') (u : a.On2 ξ y E) (u' : a'.On2 baseHom2 (translateWitt α y) E')
    (t : IsSplitGadget e N b b' k α y (ξ.comp η) (baseHom2.comp η') Γ) (cg : congruentModAwayFromP L (auxWidth p α) k') {Γ'} (s : Γ' = g'⁻¹.1.map baseHom2 * (Γ * g.1.map ξ)) :
    IsSplitGadget e N a a' k' α y ξ baseHom2 Γ' := by
  subst s
  obtain ⟨h, -, F, F', v, v', t⟩ := t
  obtain rfl := X.frame_unique_of_three_dvd κ.monic_relation_bound l (X.on_over_trivial κ.monic_relation_bound three_dvd_three_mul o u) v
  obtain rfl := X.frame_unique_of_three_dvd κ.monic_relation_bound l (X.on_over_trivial κ.monic_relation_bound three_dvd_three_mul o' u') v'
  refine ⟨h, cg, E, E', u, u', ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← t, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.map_mul, X.map_inv_mul_eq_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem gadget_transport (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : IsBoundedIsogeny D D d β) (h' : IsBoundedIsogeny D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : IsBoundedIsogeny D D (p ^ j) α) (r' : IsBoundedIsogeny D D (p ^ j) (β' * α * β⁻¹)) (u : IsSplitGadget e N a a' k α' y ξ baseHom2 Γ) (cg : congruentModAwayFromP L (auxWidth p α) k) {Γ'}
    (s : Γ' = g'.1.map baseHom2 * (Γ * g⁻¹.1.map ξ)) :
    IsSplitGadget e N b b' (auxWidth p (β' * α * β⁻¹)) (β' * α' * β⁻¹) (translateWitt β y) (ξ.comp η) (baseHom2.comp η') Γ' := by
  subst s
  obtain ⟨k, cg', E, E', w, w', u⟩ := u
  obtain ⟨F, z, s⟩ := X.on_over_transport κ.monic_relation_bound three_dvd_three_mul o w
  obtain ⟨F', z', s'⟩ := X.on_over_transport κ.monic_relation_bound three_dvd_three_mul o' w'
  have cg := sameValueAt_trans cg' (sameValueAt_symm cg)
  have hInvConj : ∀ γ, β * γ⁻¹ * β'⁻¹ = (β' * γ * β⁻¹)⁻¹ := fun γ => by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (admissible_mul_inv h), mul_assoc]
  have c1 := X.congr_conj l h h' cg
  have c2 := X.congr_conj l h' h (congruentMod_iff_entry_bounds.2 fun q => entry_bound_inv_sub (congruentMod_iff_entry_bounds.1 cg q) (norm_nonneg _) (padic_inv_mul_of_admissible k) (padic_mul_inv_of_admissible r)
    (hint (admissible_inv k) q) (hint (admissible_inv r) q))
  simp only [← adelic_map_mul] at c1
  simp only [← adelic_map_mul, hInvConj] at c2
  refine ⟨X.height_of_coprime (mul_right_comm d _ d ▸ isogeny_trans (isogeny_trans h' k) (admissible_inv h)) (c.mul_left c) (fun q => (congruentMod_iff_entry_bounds.1 c1 q).entry_bound_one_of_close (norm_natCast_le_one5 q _)
    (hint r' q)) fun q => (congruentMod_iff_entry_bounds.1 c2 q).entry_bound_one_of_close (norm_natCast_le_one5 q _) (hint (admissible_inv r') q), c1, F, F', z, ?_, X.mul_right_cancel_of_hom h ?_⟩
  · rwa [rational_action_mul, X.translate_inv_translate h, rational_action_mul]
  · rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc (g'.1.map baseHom2), mul_assoc Γ, X.map_inv_mul_eq_one, mul_one,
      Matrix.map_mul, Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← rat_cast_int_matrix_mulVec, ← rat_cast_int_matrix_mulVec, mul_assoc, admissible_inv_mul h, mul_one]
omit three_dvd_three_mul
variable (ha : a ∈ e.𝒜 L)
include ha
theorem exists_point_after_specialization (e1 : ThetaTruncationEstimates) (e2 : NormalizedThetaEstimates) (e3 : ChartDerivationBasis) (complexDimension2 : U.Db) {x : a.R →+* U.S} {w} (s : w ∈ U.coefficientSpace) (o : a.On2 ((e.ι.comp w).comp x) y E)
    (z : U.S →+* e.w.V) (t : z.comp U.j = e.ι) : ∃ y E, a.On2 (z.comp x) y E := by
  obtain ⟨n, ε, _, h⟩ := constantLift (exists_rat_point_near κ.output _) e1 e2 e3 U
  obtain ⟨i, (u : ε i = 1)⟩ := exists_idempotent_eq_one2 h.1 (connected_of_ideal_prime U.pad.2.toIsHausdorff complexDimension2) (.id _)
  exact eq_on_idempotent_component ha h x (i := i) (u ▸ map_one _) (u ▸ map_one _) (t.trans (filteredWindow s).symm) o
theorem frobenius_matrix_mod_p (P : TorsionApproximation p A) {ψ φ x G} (l : Lift p ψ) (l' : normProduct.Lift a φ) (h : IsLiftedFrobeniusMatrix e a ψ x G) {B : Type} [CommRing B] (o : (p : B) = 0)
    (z : A →+* B) : G.map z = (e.Φ a φ).map (z.comp x) := by
  obtain ⟨Y, t, rfl⟩ := κ.lifted_frame_spec ha P l h l'
  rw [Matrix.map_mul, show Y.map z = (1 : SquareMatrix _ A).map z from Matrix.ext fun i j => sub_eq_zero.1 ((map_sub z _ _).symm.trans
    (span_natCast_le_comap z (I := ⊥) o ((κ.transport_weight_and_congr ha (κ.posDef_succ_smul_sub_of_form_le P) t.1 (X.transport_of_local t)).2 i j))), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
theorem minor_unit_invariant (c : d.Coprime p) (h : IsBoundedIsogeny D D d β) (x : a.R →+* U.S) {φ φ'} (l : normProduct.Lift a φ) (l' : normProduct.Lift b φ') :
    IsUnit (weightOneMinor e.H e.μ ((e.Φ a φ).map x)) ↔ IsUnit (weightOneMinor e.H e.μ ((e.Φ b φ').map (x.comp η))) := by
  have P : TorsionApproximation p a.R := ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩
  have k : ∀ G : SquareMatrix _ U.S, IsUnit (weightOneMinor e.H e.μ G) ↔ IsUnit (weightOneMinor e.H e.μ (G.map (mk (pIdeal p U.S)))) := fun G => by
    rw [weightMinor_map]; exact ⟨(·.map _), det_unit_and_eq_inv_mul_vec (U.pad.2.le_jacobson_bot _)⟩
  obtain ⟨G, u⟩ := κ.exists_lifted_frame ha P l (.id _)
  obtain ⟨G', u'⟩ := κ.exists_lifted_frame hb P l ((RingHom.id _).comp η)
  have t := congrArg (·.map ((mk (pIdeal p U.S)).comp x)) (κ.lifted_frames_pullback_intertwined ha P l hb c h o u u')
  simp only [Matrix.map_mul, frobenius_matrix_mod_p κ ha P l l u projection_zero_of_neg_eigenvector, frobenius_matrix_mod_p κ hb P l l' u' projection_zero_of_neg_eigenvector] at t
  obtain ⟨s, as, v⟩ := (Witness.selectedChart_withinBounds e ha l).wn
  rw [k, k]
  exact minor_unit_iff (abs_weight_dot_le_one2 e.toTaggedSlotIndex) projection_zero_of_neg_eigenvector ⟨_, map_ringHom2 as ((mk _).comp x), (congrArg (·.map ((mk (pIdeal p U.S)).comp x)) v).trans
    (Matrix.map_mul.trans (by rw [pScaling_map]))⟩ (isWeightTriangular_map (X.over_lowerTriangular o) ((mk _).comp x)) (bounded_det2 (map_ringHom2 (X.over_automorphism o) _))
    (isWeightTriangular_map (X.over_lowerTriangular o) (((mk _).comp x).comp φ)) (bounded_det2 (map_ringHom2 (X.over_automorphism o) _)) t
theorem ext (quarterMin : AdmissibleExtension) (e1 : ThetaTruncationEstimates) (x : b.R →+* U.S) (z : U.S →+* e.W) (ζ : a.R →+* e.W) (t : ζ.comp η = z.comp x) :
    ∃ (T : LocalChart4 e) (π : _) (x' : a.R →+* T.S) (w : T.S →+* e.W), harm U T π ∧ T.Db ∧ x'.comp η = π.comp x ∧ w.comp π = z ∧ w.comp x' = ζ := by
  have w := exists_rat_point_near κ.output e.toLoc
  obtain ⟨B, _, i, y, P, f, k, r⟩ := quarterMin p _ _ U.S η w.1 ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ (etale_of_over κ ha hb o) x U.pad.1
  obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := r _ z ζ w.2.1.2 t
  obtain ⟨T, π, v, hm, complexDimension2, rfl⟩ := composeLeft (U := U.up _ P f) w e1 w.2.1.2 w.2.2.1.isPrime v
  exact ⟨T, π.comp i, π.comp y, v, hm, complexDimension2, congrArg π.comp k, rfl, rfl⟩
theorem compatible_of_over (x : a.R →+* U.S) : TriBits a b x (x.comp η) (g.1.map x) :=
  (Witness.exists_frobeniusLift e ha).elim fun _ l => gaugeRelation_of_over (Witness.selectedChart_withinBounds e ha l) o U.pad x
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (e3 : ChartDerivationBasis) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : SquareMatrix e.s.N U.S}
omit κ ha hb in
theorem mul_supported (z : U.S →+* A) (s : SquareMatrix _ a'.R) (u : SquareMatrix e.s.N a.R) : (s.map x' * (G * u.map x)).map z =
    s.map (z.comp x') * (G.map z * u.map (z.comp x)) := Matrix.map_mul.trans (congrArg _ Matrix.map_mul)
include ha' hb' e3 three_dvd_three_mul
theorem fiberwise_lift_restrict [NeZero L] (l : 3 ∣ L') (o : Over a b η g 1) (o' : Over a' b' η' g' 1) (complexDimension2 : U.Db) (fa : QuasiperiodicLift b N b' k U (x.comp η) (x'.comp η') G)
    (on : ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → (∃ y E, a.On2 (z.comp x) y E) ∧ ∃ y E, a'.On2 (z.comp x') y E) :
    ∃ τ, ∃ h : isEtaleModP p (eval₂Hom U.j τ), ∃ k', QuasiperiodicLift a N a' k' (withTensor U h) x x' (g'⁻¹.1.map x' * (G * g.1.map x)) := by
  obtain ⟨k, hk⟩ := weightLevelSet (p := p) (L := L) D (2 * N)
  obtain ⟨ψ, lb⟩ := Witness.exists_frobeniusLift e hb
  obtain ⟨i, down2⟩ := exists_lower_of_finite_union complexDimension2 (𝒪 := fun i => {z | ∃ α y, IsInvariantFamily e N α y ∧ IsSplitGadget e N a a' (k i) α y ((e.ι.comp z).comp x)
      ((e.ι.comp z).comp x') ((g'⁻¹.1.map x' * (G * g.1.map x)).map (e.ι.comp z))}) (fa.down2.mono fun z s ⟨α, y, hbMem, t⟩ => by
    obtain ⟨⟨_, _, u⟩, _, _, u'⟩ := on _ (filteredWindow s)
    obtain ⟨α, rfl, t, hTEq⟩ := exists_translate_gadget t (X.on_over_trivial κ.monic_relation_bound three_dvd_three_mul o u) (X.on_over_trivial κ.monic_relation_bound three_dvd_three_mul o' u')
    obtain ⟨i, cg⟩ := hk α t.1
    exact ⟨i, α, _, hTEq hbMem, gadget_pullback κ three_dvd_three_mul o o' l u u' t cg (mul_supported _ _ _)⟩)
  exact ⟨_, etale_coord_comp κ ha ha X.over_refl e3 fa.nb.1.1, k i, ⟨⟨fun _ => rfl, fun z j => (on z j).1⟩, fun φ l =>
    (minor_unit_invariant κ ha hb o (Nat.coprime_one_left p) absoluteHeight_self x l lb).2 (fa.nb.2 ψ lb)⟩, down2,
    compatible_trans (compatible_trans (compatible_of_over κ ha hb o x) fa.fl) (compatible_symm2 (compatible_of_over κ ha' hb' o' x'))⟩
theorem fiberwise_lift_transport (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : IsBoundedIsogeny D D d β) (h' : IsBoundedIsogeny D D d β') (o : Over a b η g β) (o' : Over a' b' η' g' β')
    (r : IsBoundedIsogeny D D (p ^ j) α) (r' : IsBoundedIsogeny D D (p ^ j) (β' * α * β⁻¹)) (fa : QuasiperiodicLift a N a' k U x x' G) (cg : congruentModAwayFromP L (auxWidth p α) k) :
    ∃ τ, ∃ h : isEtaleModP p (eval₂Hom U.j τ), QuasiperiodicLift b N b' (auxWidth p (β' * α * β⁻¹)) (withTensor U h) (x.comp η) (x'.comp η')
      (g'.1.map x' * (G * g⁻¹.1.map x)) := by
  obtain ⟨φ, la⟩ := Witness.exists_frobeniusLift e ha
  refine ⟨_, etale_coord_comp κ ha hb o e3 fa.nb.1.1, ⟨⟨fun _ => rfl, fun z j => ?_⟩, fun φ' l => (minor_unit_invariant κ ha hb o c h x la l).1 (fa.nb.2 φ la)⟩,
    fa.down2.mono fun z _ ⟨_, _, hbMem, u⟩ => ⟨_, _, conj_translate c h h' hbMem, gadget_transport κ three_dvd_three_mul c l h h' o o' r r' u cg (mul_supported _ _ _)⟩,
    compatible_trans (compatible_trans (compatible_symm2 (compatible_of_over κ ha hb o x)) fa.fl) (compatible_of_over κ ha' hb' o' x')⟩
  obtain ⟨_, _, u⟩ := fa.nb.1.2 z j
  exact ⟨_, (X.on_over_transport κ.monic_relation_bound three_dvd_three_mul o u).imp fun _ => And.left⟩
omit κ ha hb ha' hb' e3 three_dvd_three_mul

theorem algebraic_of_fiber_relation (output : boundedFiberWitnesses) (quarterMin : AdmissibleExtension) (e1 : ThetaTruncationEstimates) (e2 : NormalizedThetaEstimates) (e3 : ChartDerivationBasis) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) (quasiperiodic_lift_properties_of_inputs : QuasiperiodicLiftProperties) : scaledIntegralityTransitivity :=
  (((codeBit_closed output).conj2 (Q := fun {D _ _ _} _ => PureShimura2.E.SourceSlot D) (of_forall_large_prime fun D _ _ _ e s _ => (model_bound_of_growth_and_coordinates D _ s e.hundred_le_lam).1)).conj2 quasiperiodic_lift_properties_of_inputs).mono
    fun {D _ p _} e ⟨⟨κ, hDetermining⟩, quasiperiodic_lift_properties_of_inputs⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', hCoprimeAlt, h'⟩ r r'
      M hCoprime19 a ha a' ha' ξ baseHom2 E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ IsBoundedIsogeny D D d β ∧ IsBoundedIsogeny D D d β' :=
    ⟨_, cd.mul_left hCoprimeAlt, X.hom_degree_mul h h'.1, mul_comm d' d ▸ X.hom_degree_mul h' h.1⟩
  obtain ⟨L, hLCoprimeP, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (hCoprime19.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← rational_action_mul, r, rational_action_mul] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, admissible_mul_inv h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := cast_val_of_dvd κ (ξ := z.comp x) hb ha hCoprime19 cd h hLCoprimeP l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := cast_val_of_dvd κ (ξ := z.comp x') hb' ha' hCoprime19 cd h' hLCoprimeP l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, complexDimension2, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : LocalChart4 e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      harm U T π ∧ T.Db ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, hFirstExtension, rfl, rfl⟩ := ext κ m hb o quarterMin e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, complexDimension2, hSecondExtension, rfl, rfl⟩ := ext κ m' hb' o' quarterMin e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, complexDimension2, congrArg π.comp hFirstExtension.symm, hSecondExtension.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.coefficientSpace := (hm.comp_j_eq w).symm.trans s
  have fa := (quasiperiodic_lift_properties_of_inputs M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change IsSplitGadget e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have three_dvd_three_mul := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.pos_of_coprime hLCoprimeP))
  obtain ⟨_, hExtensionAux, k, fa⟩ := fiberwise_lift_restrict κ three_dvd_three_mul m hb m' hb' e3 (dvd_mul_right _ _) o o' complexDimension2 fa fun z j =>
    ⟨exists_point_after_specialization κ m e1 e2 e3 complexDimension2 s v z j, exists_point_after_specialization κ m' e1 e2 e3 complexDimension2 s v' z j⟩
  have t := gadget_pullback κ three_dvd_three_mul o o' (dvd_mul_right _ _) v v' t congr_refl2 (mul_supported (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (quasiperiodic_lift_properties_of_inputs L hLCoprimeP c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (filteredWindow s)
  obtain ⟨_, e', t', -⟩ := exists_translate_gadget t' v v'
  obtain rfl := gadget_param_unique κ three_dvd_three_mul hDetermining t t' e'
  obtain ⟨_, _, fa⟩ := fiberwise_lift_transport κ three_dvd_three_mul m ha m' ha' e3 cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, gadget_transport κ three_dvd_three_mul cd l' h h' q q' r r' t congr_refl2 (mul_supported (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩

end PureShimura2.FrobeniusChartsAndTransfer.N
