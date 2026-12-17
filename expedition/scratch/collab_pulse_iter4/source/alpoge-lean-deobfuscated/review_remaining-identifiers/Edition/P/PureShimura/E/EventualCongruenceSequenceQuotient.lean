/- Reading edition
Builds the ring of bounded-denominator rational sequences modulo sequences eventually
divisible by every modulus, and transfers matrix identities and automorphism properties
from coordinatewise to the quotient.
-/

import P.PureShimura.R.RationalProjectionForRealIdempotent
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.KillingDualReconstruction
open Matrix Complex Filter Topology PureShimura2.L ProjectionAlgebra ProjectionLimits
def ReducedFourVertexData : Subalgebra ℚ (ℕ → ℚ) where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∀ m, ∃ z : ℤ, d * x m = z}
  mul_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨z * z', by push_cast; rw [← h, ← h', Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨d' * z + d * z', by push_cast; rw [← h, ← h', Pi.add_apply]; ring⟩⟩
  algebraMap_mem' := fun q => ⟨q.den, q.den_pos, fun _ => ⟨q.num, q.den_mul_eq_num⟩⟩
def negligibleIdeal : Ideal ReducedFourVertexData where
  carrier := {x | ∀ M : ℕ, 0 < M → ∀ᶠ m in atTop, ∃ z : ℤ, x.1 m = M * z}
  add_mem' := fun a b M h => ((a M h).and (b M h)).mono fun _ ⟨⟨z, u⟩, z', v⟩ =>
    ⟨z + z', (congrArg₂ (· + ·) u v).trans (by push_cast; ring)⟩
  zero_mem' := fun _ _ => .of_forall fun _ => ⟨0, by simp⟩
  smul_mem' := fun ⟨c, d, d0, hc⟩ x a M h => (a (M * d) (mul_pos h d0)).mono fun m ⟨z, u⟩ => by
    obtain ⟨w, v⟩ := hc m
    exact ⟨w * z, (congrArg (c m * ·) u).trans (by push_cast; rw [← v]; ring)⟩
abbrev ReducedSequenceQuotient := ReducedFourVertexData ⧸ negligibleIdeal
abbrev mk : ReducedFourVertexData →+* ReducedSequenceQuotient := Ideal.Quotient.mk negligibleIdeal
def ev (m : ℕ) : ReducedFourVertexData →+* ℚ := (Pi.evalRingHom _ m).comp ReducedFourVertexData.val.toRingHom
def intSequenceHom : (ℕ → ℤ) →+* ReducedFourVertexData := ((Int.castRingHom ℚ).compLeft ℕ).codRestrict ReducedFourVertexData fun x => ⟨1, one_pos, fun m => ⟨x m, by simp⟩⟩
def hControl5 (N m : ℕ) : (ℕ → ℤ) →+* ZMod N := (Int.castRingHom _).comp (Pi.evalRingHom _ m)
def matrix_point_norm_two_sided : (ℕ → ℤ) →+* ReducedSequenceQuotient := mk.comp intSequenceHom
abbrev queryKey {n : ℕ} (R : Type) [CommRing R] : SquareMatrix n ℤ →+* SquareMatrix n R := (Int.castRingHom R).mapMatrix
def matrixOfSequence {n : ℕ} (B : ℕ → SquareMatrix n ℤ) : SquareMatrix n (ℕ → ℤ) := of fun i j m => B m i j
variable {n : ℕ} {D : Datum2} {e : SquareMatrix D.n ℝ} {π : SquareMatrix D.n ℚ}
theorem ext {A B : SquareMatrix n ReducedFourVertexData} (h : ∀ m, (ev m).mapMatrix A = (ev m).mapMatrix B) : A = B :=
  Matrix.ext fun i j => Subtype.ext (funext fun m => congrFun₂ (h m) i j)
theorem ev_mapMatrix_matrixOfSequence (B : ℕ → SquareMatrix n ℤ) (m) : (ev m).mapMatrix (intSequenceHom.mapMatrix (matrixOfSequence B)) = queryKey ℚ (B m) := rfl
theorem mapMatrix_cast {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : SquareMatrix n ℤ) : f.mapMatrix (queryKey R A) = queryKey S A :=
  Matrix.ext fun _ _ => map_intCast f _
theorem eventually_eq_of_norm_eq {x y} (h : matrix_point_norm_two_sided x = matrix_point_norm_two_sided y) {N} (hPos13 : 0 < N) : ∀ᶠ m in atTop, hControl5 N m x = hControl5 N m y :=
  (Ideal.Quotient.eq.1 h N hPos13).mono fun m ⟨z, u⟩ => ((ZMod.intCast_eq_intCast_iff_dvd_sub (y m) (x m) N).2 ⟨z, by
    have : (x m : ℚ) - y m = N * z := u
    exact_mod_cast this⟩).symm
theorem hFirstCond {A B : SquareMatrix n (ℕ → ℤ)} (h : matrix_point_norm_two_sided.mapMatrix A = matrix_point_norm_two_sided.mapMatrix B) {N} (hPos13 : 0 < N) :
    ∀ᶠ m in atTop, (hControl5 N m).mapMatrix A = (hControl5 N m).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all] at h ⊢
  exact fun i j => eventually_eq_of_norm_eq (h i j) hPos13
theorem sameValueAt_iff_reduce_eq {N : ℕ} {A B : SquareMatrix n ℤ} : sameValueAt N A B ↔ queryKey (ZMod N) A = queryKey (ZMod N) B :=
  (forall₂_congr fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).symm.trans eq_comm)).trans Matrix.ext_iff
theorem roundedWeight_le_scaled {N N' : ℕ} (h : N ∣ N') : D.level2 N' ≤ D.level2 N := Subgroup.closure_mono fun _ a =>
  ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem congr_one_of_mem_congruence {N : ℕ} {β} (h : β ∈ D.level2 N) : queryKey (ZMod N) β.1 = 1 := (sameValueAt_iff_reduce_eq.1 (((canonical_heights_holds3 D N).1 β).1 h).2).trans (map_one _)
theorem controlled_approx_of_same_point {A B : SquareMatrix D.n ReducedFourVertexData} (h : ∀ N, 0 < N → 3 ∣ N → ∀ᶠ m in atTop, ∃ β ∈ D.level2 N,
    (ev m).mapMatrix A = castMap2 β * (ev m).mapMatrix B) : mk.mapMatrix A = mk.mapMatrix B := Matrix.ext fun i j =>
  Ideal.Quotient.eq.2 fun M M0 => by
    choose d d0 z hz using fun k => (B k j).2
    refine (h (3 * M * ∏ k, d k) (mul_pos (mul_pos three_pos M0) (Finset.prod_pos fun k _ => d0 k))
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mono fun m ⟨β, b, c⟩ => ?_
    choose t ht using (((canonical_heights_holds3 D _).1 β).1 b).2 i
    choose s hs using fun k => Finset.dvd_prod_of_mem d (Finset.mem_univ k)
    refine ⟨∑ k, 3 * s k * t k * z k m, ?_⟩
    show ((ev m).mapMatrix A - (ev m).mapMatrix B) i j = _
    rw [c, ← sub_one_mul, show castMap2 β - 1 = queryKey ℚ (β.1 - 1) by rw [map_sub, map_one]; rfl, mul_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (((β.1 - 1) i k : ℤ) : ℚ) * (B k j).1 m = _
    rw [ht, hs k, ← hz]; push_cast; ring
theorem commutesAd_of_forall_eval {A : SquareMatrix D.n ReducedFourVertexData} (h : ∀ m, harm D.L ((ev m).mapMatrix A)) : harm D.L A := fun x => ext fun m => by
  rw [map_mul, map_mul, ad_map_ringHom, ad_map_ringHom, ← mapMatrix_mulVec_comp, h m]
theorem isAutomorphism_of_congruence_sequence (el : SpecialPointStructure2) (κ : ℕ → IntGL D.n) (h : ∀ m, κ m ∈ D.level2 3) : N.isAutomorphismMatrix D (intSequenceHom.mapMatrix (matrixOfSequence fun m => (κ m).1)) :=
  ⟨isUnit_det_of_right_inverse (B := intSequenceHom.mapMatrix (matrixOfSequence fun m => (κ m)⁻¹.1)) (ext fun m => by
    rw [map_mul, map_one, ev_mapMatrix_matrixOfSequence, ev_mapMatrix_matrixOfSequence, ← map_mul, Units.mul_inv, map_one]), commutesAd_of_forall_eval fun m => (isAutomorphism_of_arithmetic el ((el D).2.2.1 _ (h m))).2⟩

theorem powAct (hIdempotentExists : AlgebraicIdempotentExists) (flip_conjugate_holds : CompactProjectionLaws) (el : SpecialPointStructure2) (fx : CommutationCriterion) (slotDegree : LiftingStatement3) (minLie : F.MinimalLieDomainProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity) (h : RationalProjectionPair e π) {V} (t : D.IsMinimalLie V D.y₀)
    (s : D.subspaceSlice V D.y₀ = D.X) (hFlatRep : ∀ v, π *ᵥ v ∈ V) {ν} (T : AuxiliaryBounds D e ν) (a : ℕ → ℕ) (a0 : ∀ m, 0 < a m ∧ 3 ∣ a m)
    (a1 : ∀ N, 0 < N → ∀ᶠ m in atTop, N ∣ a m) : ∃ u, N.isAutomorphismMatrix D u ∧ u * (1 - ratMatrixMap ReducedSequenceQuotient π) = 1 - ratMatrixMap ReducedSequenceQuotient π ∧ ∀ g, padicGL D g →
      ∀ A : SquareMatrix D.n ReducedFourVertexData, (∀ m, (ev m).mapMatrix A = ν (a m) g) → mk.mapMatrix A * u = u * ratMatrixMap ReducedSequenceQuotient g := by
  have h0 : ∀ g, padicGL D g → ∃ A : SquareMatrix D.n ReducedFourVertexData, ∀ m, (ev m).mapMatrix A = ν (a m) g := fun g k => by
    choose β _ b using fun m => (T.mem 3 g k).2 (a m) (a0 m).1 dvd_rfl (a0 m).2
    exact ⟨intSequenceHom.mapMatrix (matrixOfSequence fun m => (β m).1) * ratMatrixMap ReducedFourVertexData (ν 3 g), fun m => by rw [map_mul, b, mapMatrix_ratCast]; rfl⟩
  choose! R hR using h0
  obtain ⟨c, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (frameworkInput D).2.2 ⊤ D.y₀ ⟨t.1.1, fun _ _ _ _ => trivial, mem_realSpan_top⟩⟩
  obtain ⟨e', i, -, hIndexEq, -⟩ := hIdempotentExists D
  rw [← RationalProjection2.proj_unique flip_conjugate_holds h.hProjection11 i] at hIndexEq
  have hMulClosed : ∀ {g g'}, padicGL D g → padicGL D g' → padicGL D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have mu : ∀ g g', padicGL D g → padicGL D g' → mk.mapMatrix (R (g * g')) = mk.mapMatrix (R g) * mk.mapMatrix (R g') := fun g g' k k' => by
    rw [← map_mul]
    refine controlled_approx_of_same_point fun N hPos13 hNRight => ?_
    obtain ⟨N', hNPrime, hLevelLe, hMulCondition⟩ := T.mul N g g' hPos13 hNRight k k'
    refine (a1 N' hNPrime).mono fun m d => ?_
    obtain ⟨β, c1, c2⟩ := hMulCondition _ (a0 m).1 d
    obtain ⟨β₁, hBetaProdMem, hBetaProdEq⟩ := (T.mem N _ (hMulClosed k k')).2 _ (a0 m).1 hNRight (hLevelLe.trans d)
    obtain ⟨β₂, hBetaMem, hBetaEq⟩ := (T.mem N _ k).2 _ (a0 m).1 hNRight (hLevelLe.trans d)
    refine ⟨β₁ * β * β₂⁻¹, mul_mem (mul_mem hBetaProdMem c1) (inv_mem hBetaMem), ?_⟩
    rw [map_mul, hR _ (hMulClosed k k'), hR _ k, hR _ k', hBetaProdEq, c2, hBetaEq, ← mul_assoc (castMap2 (_ * _)), ← mul_assoc (castMap2 (_ * _)),
      show castMap2 (β₁ * β * β₂⁻¹) * castMap2 β₂ = castMap2 β₁ * castMap2 β from (cast_integral_matrix_mul _ _).symm.trans (by rw [inv_mul_cancel_right, cast_integral_matrix_mul]; rfl)]
    simp only [mul_assoc]
  have cp : ∀ (z : SquareMatrix D.n ℚ) (A : SquareMatrix D.n ReducedFourVertexData), (∀ m, (ev m).mapMatrix A * z = z * (ev m).mapMatrix A) →
      mk.mapMatrix A * ratMatrixMap ReducedSequenceQuotient z = ratMatrixMap ReducedSequenceQuotient z * mk.mapMatrix A := fun z A k => by
    rw [← mapMatrix_ratCast mk, ← map_mul, ← map_mul]
    exact congrArg _ (ext fun m => by rw [map_mul, map_mul, mapMatrix_ratCast]; exact k m)
  have hMappedCe : IsAdCompatible (ratMatrixMap ReducedSequenceQuotient π) := h.ce.map (algebraMap ℚ ReducedSequenceQuotient)
  have G : ∀ g, padicGL D g → ratMatrixMap ReducedSequenceQuotient g * ratMatrixMap ReducedSequenceQuotient π = ratMatrixMap ReducedSequenceQuotient π * ratMatrixMap ReducedSequenceQuotient g := fun g k => by rw [← map_mul, h.stabilizer_proj_eq_of_cond_indep el k, map_mul]
  have G' : ∀ g, padicGL D g → mk.mapMatrix (R g) * ratMatrixMap ReducedSequenceQuotient π = ratMatrixMap ReducedSequenceQuotient π * mk.mapMatrix (R g) := fun g k =>
    cp _ _ fun m => by rw [hR g k]; exact h.stabilizer_proj_eq_of_cond_indep el (T.mem _ g k).1
  obtain ⟨u, u1, -, hUCondition, u4⟩ := exists_unit_intertwining_projection (p := ratMatrixMap ReducedSequenceQuotient π) el slotDegree fx t s h.ce (fun x => Submodule.subset_span ⟨_, hFlatRep x, rfl⟩) cm
    self_mem_nhdsWithin rfl G _ (h.auxNode hIdempotentExists flip_conjugate_holds minLie) (fun g => mk.mapMatrix (R g)) fun g k _ => ⟨⟨by
      choose β hLevelLe hMulCondition using fun m => (T.int _ (a0 m).1 (a0 m).2 1 (one_mem _)).1
      have g1 := (el D).2.2.1 1 (one_mem _)
      have := (mapMatrix_mem mk (isAutomorphism_of_congruence_sequence el β hLevelLe)).1
      rw [← show R (castMap2 1) = intSequenceHom.mapMatrix (matrixOfSequence fun m => (β m).1) from ext fun m => (hR _ g1 m).trans (hMulCondition m), show castMap2 (1 : IntGL D.n) = g * g⁻¹ from
        cast_integral_matrix_one.trans (mul_nonsing_inv _ (isAutomorphism_of_arithmetic el k).1).symm, mu _ _ k ((el D).2.1 g k).1, det_mul] at this
      exact isUnit_of_mul_isUnit_left this, (homogeneous_mapMatrix_iff _ _).2 fun j => congrArg _ (commutesAd_of_forall_eval (fun m => by
        rw [hR g k]; exact (isAutomorphism_of_arithmetic el (T.mem _ g k).1).2) _)⟩, G' g k, fun g' k' _ _ => by rw [mu g g' k k'], fun q hq f => by
      obtain ⟨δ, η, d1, d2, d3, hDeltaAux, hEtaAux⟩ := T.shiftOverlap g q hq k f
      choose κ k1_2 β k2 hLower8 using fun m => hEtaAux _ (a0 m).1 (a0 m).2
      have hMappedKappa := mapMatrix_mem mk (isAutomorphism_of_congruence_sequence el κ k1_2)
      have hPiCompatibility := cp π (intSequenceHom.mapMatrix (matrixOfSequence fun m => (κ m).1)) fun m => h.stabilizer_proj_eq_of_cond_indep el ((el D).2.2.1 _ (k1_2 m))
      have hLinearCompatibility := fun l : ℝ →ₗ[ℚ] ℚ => cp (e.map l) (intSequenceHom.mapMatrix (matrixOfSequence fun m => (κ m).1)) fun m => (map_realMatrix_mul_left l _).symm.trans
        ((congrArg (·.map l) (hIndexEq _ ((el D).2.1 _ ((el D).2.2.1 _ (k1_2 m))).2.1)).trans (map_mul_realMatrix_right l _))
      have hMatrixComparison := controlled_approx_of_same_point (A := R g * intSequenceHom.mapMatrix (matrixOfSequence fun m => (κ m).1)) (B := intSequenceHom.mapMatrix (matrixOfSequence fun m => (κ m).1) * ratMatrixMap ReducedFourVertexData δ)
        fun N hPos13 _ => (a1 N hPos13).mono fun m d => ⟨β m, roundedWeight_le_scaled d (k2 m), by
          rw [map_mul, map_mul, hR g k, hLower8, mapMatrix_ratCast, ev_mapMatrix_matrixOfSequence, mul_assoc, show castMap2 (κ m)⁻¹ * queryKey ℚ (κ m).1 = 1 from (cast_integral_matrix_inv_products _).2,
            mul_one, show castMap2 (β m * κ m) = castMap2 (β m) * queryKey ℚ (κ m).1 from cast_integral_matrix_mul _ _, mul_assoc]; rfl⟩
      rw [map_mul, map_mul, mapMatrix_ratCast] at hMatrixComparison
      generalize mk.mapMatrix (intSequenceHom.mapMatrix (matrixOfSequence fun m => (κ m).1)) = w at hMappedKappa hPiCompatibility hLinearCompatibility hMatrixComparison
      refine ⟨?_, fun x b => ?_⟩
      · rintro _ ⟨l, rfl⟩
        have t1 : (e * realMatrix δ).trace = (e * realMatrix g).trace := ofReal_injective (by
          have := congrArg (fun M => (M * η⁻¹).trace) hDeltaAux
          simp only [mul_nonsing_inv_cancel_right _ _ d2.1] at this
          rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ d2.1] at this
          exact (AddMonoidHom.map_trace ofRealHom _).trans (this.trans (AddMonoidHom.map_trace ofRealHom _).symm))
        show (ratMatrixMap ReducedSequenceQuotient (e.map l) * _).trace = algebraMap ℚ ReducedSequenceQuotient (e.map l * π * g).trace
        rw [← mul_nonsing_inv_cancel_right w (ratMatrixMap ReducedSequenceQuotient (e.map l) * _) hMappedKappa.1, mul_assoc _ _ w, mul_assoc _ _ w, ← hPiCompatibility, ← mul_assoc _ w, hMatrixComparison,
          mul_assoc w, ← mul_assoc _ w, ← hLinearCompatibility, trace_mul_comm, mul_assoc w, nonsing_inv_mul_cancel_left _ _ hMappedKappa.1, ← map_mul, ← map_mul,
          h.stabilizer_proj_eq_of_cond_indep el d1, mul_assoc, trace_map_eq_linear_trace, ratMatrixToReal_mul, ← mul_assoc e, h.mul_realMatrix_eq, ← t1, ← h.mul_realMatrix_eq, mul_assoc, ← ratMatrixToReal_mul, ← trace_map_eq_linear_trace, h.mul_realMatrix_eq]
        exact (AddMonoidHom.map_trace (algebraMap ℚ ReducedSequenceQuotient) _).symm
      · obtain ⟨x', c⟩ := h.valClosure hIdempotentExists flip_conjugate_holds el b d1 d2 d3 hDeltaAux
        exact ⟨_, AdPolynomialCompatible.conj hMappedCe hMappedKappa hPiCompatibility (by rw [map_mul, mul_assoc, G δ d1]) (by rw [mul_assoc, G' g k]) (by
          rw [mul_assoc, hMatrixComparison, map_mul, ← mul_assoc, ← hPiCompatibility, mul_assoc]) (approxClosure_ratMap ReducedSequenceQuotient c)⟩⟩
  refine ⟨u, u1, hUCondition, fun g k A hA => ?_⟩
  obtain rfl : A = R g := ext fun m => (hA m).trans (hR g k m).symm
  have v1 := congrArg (ratMatrixMap ReducedSequenceQuotient) (h.perm_apply_eq_of_fixes_torsion k)
  have v2 := congrArg mk.mapMatrix (ext (A := R g * ratMatrixMap ReducedFourVertexData (1 - π)) (B := ratMatrixMap ReducedFourVertexData (1 - π)) fun m => by
    rw [map_mul, mapMatrix_ratCast, hR g k]; exact h.perm_apply_eq_of_fixes_torsion (T.mem _ g k).1)
  rw [map_mul, mapMatrix_ratCast] at v2
  rw [map_mul] at v1
  rw [map_sub, map_one] at v1 v2
  rw [← mul_one (_ * u), ← mul_one (u * _), ← add_sub_cancel (ratMatrixMap ReducedSequenceQuotient π) 1, add_sub_assoc', add_sub_assoc, mul_add, mul_add,
    u4 g k self_mem_nhdsWithin, mul_assoc _ u (1 - _), hUCondition, v2, mul_assoc u _ (1 - _), v1, hUCondition]

end PureShimura2.scaleFactor5.KillingDualReconstruction
