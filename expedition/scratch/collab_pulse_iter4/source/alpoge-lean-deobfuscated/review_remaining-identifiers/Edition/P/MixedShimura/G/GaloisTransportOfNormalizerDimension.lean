/- Reading edition
Studies matrices whose lower rows are scalar multiples of identity, and uses modular
reductions of Galois transport matrices to show normalizer dimensions cannot increase
under transport.
-/

import P.MixedShimura.P.ParabolicNormalizerCharacterization
import P.MixedShimura.F.FrameEstimatesAndTorsionCompatibility

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open MixedShimura2.Special2 (beta2 depth4)
open ThetaMatrixArithmetic (IntLatticeEnd queryKey)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def HasScalarLowerRows {R : Type} [CommRing R] (c : R) (A : MatrixFamily (g + r) R) : Prop :=
  ∀ j i, A (.inr (Fin.natAdd g j)) i = if .inr (Fin.natAdd g j) = i then c else 0
theorem HasScalarLowerRows.mul {R : Type} [CommRing R] {c d : R} {A B : MatrixFamily (g + r) R} (a : HasScalarLowerRows c A) (b : HasScalarLowerRows d B) : HasScalarLowerRows (c * d) (A * B) :=
  fun j i => by simp only [mul_apply, a j, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, b j, mul_ite,
    mul_zero]
theorem HasScalarLowerRows.map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {c : R} {A : MatrixFamily (g + r) R} (a : HasScalarLowerRows c A) :
    HasScalarLowerRows (f c) (f.mapMatrix A) := fun j i => (congrArg f (a j i)).trans (by rw [apply_ite f, map_zero])
theorem kernelApprox_num {c : ℚ} {A : MatrixFamily (g + r) ℤ} (a : HasScalarLowerRows c (queryKey A)) : HasScalarLowerRows c.num A := fun j i =>
  (congrArg Rat.num (a j i)).trans (apply_ite Rat.num _ _ _)
theorem transport_kernelApprox_one {σ} {T T' : CoordinateFamily (g + r)} {u} (mk : GaloisThetaTransport2 σ T T' u) (N : ℕ) : HasScalarLowerRows 1 (u N) := fun j i => by
  rw [mk.row, Pi.single_apply]
  exact if_congr eq_comm rfl rfl
def kernelApproxSubmodule (g r : ℕ) : Submodule ℚ (MatrixFamily (g + r) ℚ) where
  carrier := {A | ∃ c, HasScalarLowerRows c A}
  zero_mem' := ⟨0, fun _ _ => (ite_self _).symm⟩
  add_mem' := fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, fun j i => by rw [Matrix.add_apply, a, b, ite_add_ite, add_zero]⟩
  smul_mem' := fun t _ ⟨c, a⟩ => ⟨t * c, fun j i => by rw [Matrix.smul_apply, a, smul_eq_mul, mul_ite, mul_zero]⟩

theorem transpose_J_mulVec_low {R : Type} [CommRing R] (A : MatrixFamily (g + r) R) (j : Fin r) :
    (Aᵀ * J _ R) *ᵥ low R g j = A (.inr (Fin.natAdd g j)) := by
  ext i
  simp [low, J, mul_apply, one_apply]

theorem low_eigen_iff_kernelApprox {R : Type} [CommRing R] {A B : MatrixFamily (g + r) R} (h : Bᵀ * J _ R = J _ R * A) (c : R) :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ HasScalarLowerRows c B := forall_congr' fun j => by
  rw [← funext_iff, show (fun i => if .inr (Fin.natAdd g j) = i then c else 0) = (c • 1 : MatrixFamily (g + r) R) (.inr (Fin.natAdd g j)) from
    funext fun i => by simp [one_apply], ← transpose_J_mulVec_low B, ← transpose_J_mulVec_low (c • 1), h, transpose_smul, transpose_one, smul_one_mul,
    smul_mulVec, ← mulVec_mulVec, ← mulVec_smul]
  refine ⟨congrArg _, fun h => ?_⟩
  simpa [← mul_assoc, J_squared, neg_mulVec, mulVec_smul] using congrArg (J _ R *ᵥ ·) h

theorem base_block_mul {R : Type} [CommRing R] {A B : MatrixFamily (g + r) R} {c d : R} (hA : ∀ j, A *ᵥ low R g j = c • low R g j)
    (hB : HasScalarLowerRows d B) : castBlock (A * B) = castBlock A * castBlock B := by
  have ne : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h
    simp at this
    omega
  ext a b
  have : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (hA j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)
    rcases a with a | a <;> simpa [low, ne] using this
  rcases b with b | b <;> simp [castBlock, mul_apply, Fin.sum_univ_add, this, hB _, (ne _ _).symm]

theorem conj_preserves_symplectic_lie {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V a ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (ha : aᵀ * ω + ω * a = 0) :
    (k • V)ᵀ * ω = ω * U ∧ (U * a * V)ᵀ * ω + ω * (U * a * V) = 0 := by
  have hU := mul_eq_one_comm.1 hV
  have e1 : (k • V)ᵀ * ω = ω * U := by
    rw [transpose_smul, smul_mul_assoc, ← mul_smul_comm, ← hk, mul_assoc, ← mul_assoc, ← transpose_mul, hU, transpose_one, one_mul]
  have e2 : Uᵀ * ω = k • ω * V := by rw [← hk, mul_assoc, hU, mul_one]
  refine ⟨e1, ?_⟩
  rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, e2, ← mul_assoc ω, ← mul_assoc ω, ← e1, transpose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, ← smul_add, ← mul_add]
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ha, zero_mul, mul_zero, smul_zero]

theorem finrank_le_of_maps_steps {G : ℕ} {u u' : ℕ → MatrixFamily G ℤ} {𝔩 liePrime : Lie G} (h : ∀ N, 0 < N → CongruentMod N (u' N * u N) 1)
    (hc : IsModularlyIntertwined u (intStep 𝔩) (intStep liePrime)) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ liePrime := by
  have h1 := congr_iff_reduce_eq.1 (h 2 two_pos)
  rw [map_mul, map_one] at h1
  have h2 := mul_eq_one_comm.1 h1
  rw [← Nat.pow_le_pow_iff_right one_lt_two, ← ThetaAndLieBounds.T.card_reduction_eq_pow two_pos, ← ThetaAndLieBounds.T.card_reduction_eq_pow two_pos]
  exact Nat.card_le_card_of_injective (fun x => ⟨gatherAt 2 (u 2) * x * gatherAt 2 (u' 2), by
      obtain ⟨_, ⟨A, hA⟩, rfl⟩ := x
      obtain ⟨B, hB, e⟩ := hc 2 two_pos A hA
      refine ⟨⟨B, hB⟩, show gatherAt 2 B = gatherAt 2 (u 2) * gatherAt 2 A * gatherAt 2 (u' 2) from ?_⟩
      rw [← map_mul, congr_iff_reduce_eq.1 e, map_mul, mul_assoc, h2, mul_one]⟩) fun x y e => Subtype.ext (by
    have := congrArg (fun z => gatherAt 2 (u' 2) * z.1 * gatherAt 2 (u 2)) e
    simpa only [← mul_assoc, h1, one_mul, mul_assoc _ (gatherAt 2 (u' 2)) (gatherAt 2 (u 2)), mul_one] using this)

def centralizerSubmodule2 (τ : CoordinateFamily g) : Submodule ℚ (MatrixFamily g ℚ) := Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (intStep (Siegel2.partner τ)))

theorem exists_decomp_of_reduce_eq {G L : ℕ} {W : Submodule ℚ (MatrixFamily G ℚ)} {x y : MatrixFamily G ℤ} (h : queryKey y ∈ W) (e : gatherAt L x = gatherAt L y) {t : MatrixFamily G ℚ}
    (ht : t = queryKey x) : ∃ w ∈ W, ∃ z, t = w + queryKey ((L : ℤ) • z) := by
  obtain ⟨z, rfl⟩ := ThetaMatrixArithmetic.matrix_congr_iff_exists_smul.1 (congr_iff_reduce_eq.2 e)
  exact ⟨_, h, z, ht.trans (ThetaMatrixArithmetic.intMatrixToRat_add _ _)⟩

theorem conj_commutator_eq {R : Type} [Ring R] {U V A Y Z W : R} (hVU3 : V * U = 1) (hUV3 : U * V = 1) (c0 : V * Z = Y * V)
    (c1 : U * (A * Y - Y * A) = W * U) : U * A * V * Z - Z * (U * A * V) = W := by
  linear_combination (norm := noncomm_ring) U * A * c0 + hUV3 * (Z * U * A * V) - U * c0 * (U * A * V) -
    U * Y * hVU3 * (A * V) + c1 * V + W * hUV3

theorem smul_conj_eq_add {R : Type} [Ring R] {U V A B B' ψ : R} {m : ℤ} (hUV3 : U * V = 1) (c1 : U * B = B' * U)
    (c2 : U * (m • A - B) = ψ * U) : m • (U * (A * V)) = B' + ψ := by
  rw [← mul_one (B' + ψ), ← hUV3, ← mul_assoc (B' + ψ), add_mul, ← c1, ← c2, ← mul_add, add_sub_cancel, mul_smul_comm,
    smul_mul_assoc, mul_assoc]

theorem transport_symplectic_mod {σ} {T T' : CoordinateFamily (g + r)} {u} (mk : GaloisThetaTransport2 σ T T' u) {L : ℕ} (h : 0 < L) {V A : MatrixFamily (g + r) ℤ}
    (hVU3 : gatherAt L V * gatherAt L (u L) = 1) (sp : IsInfinitesimallySymplectic (intToRat A)) : ∃ k : ℤ, (k • gatherAt L V)ᵀ * J _ _ = J _ _ * gatherAt L (u L) ∧
      gatherAt L ((u L * A * V)ᵀ * J _ ℤ + J _ ℤ * (u L * A * V)) = gatherAt L 0 := by
  have le_span_of_integral_closure : Aᵀ * J _ ℤ + J _ ℤ * A = 0 := ThetaAndLieBounds.T.intToRat_injective (by
    rw [ThetaAndLieBounds.T.intToRat_add, ThetaAndLieBounds.T.rat_matrix_mul, ThetaAndLieBounds.T.rat_matrix_mul, ThetaAndLieBounds.T.intToRat_J]
    exact sp.trans (map_zero ThetaMatrixArithmetic.intMatrixToRatHom).symm)
  obtain ⟨k, -, hk⟩ := mk.mul L h
  have j : gatherAt L (J (Fin (g + r)) ℤ) = J _ _ := Matrix.map_J _ _
  have t : ∀ y : MatrixFamily (g + r) ℤ, gatherAt L yᵀ = (gatherAt L y)ᵀ := fun _ => rfl
  have := congrArg (gatherAt L) le_span_of_integral_closure
  simp only [congr_iff_reduce_eq, map_mul, map_zsmul, map_add, map_zero, j, t] at hk this ⊢
  exact ⟨k, conj_preserves_symplectic_lie (J_squared _ _) hk hVU3 this⟩

theorem transport_upperBlock_mod {σ} {T T' : CoordinateFamily (g + r)} {u} (mk : GaloisThetaTransport2 σ T T' u) {L : ℕ} (h : 0 < L) {V A : MatrixFamily (g + r) ℤ}
    (hVU3 : gatherAt L V * gatherAt L (u L) = 1) (hV : HasScalarLowerRows 1 V) (p : IsParabolicInfinitesimal (intToRat A)) {d : ℤ} (hA : HasScalarLowerRows d A) :
    gatherAt L (castBlock (u L)) * gatherAt L (castBlock V) = 1 ∧ gatherAt L (castBlock (u L * A * V)) = gatherAt L (castBlock (u L)) * (gatherAt L (castBlock A) * gatherAt L (castBlock V)) := by
  obtain ⟨k, s1, -⟩ := transport_symplectic_mod mk h hVU3 p.1
  obtain ⟨-, c, hc⟩ := p
  have r' := hV.map (Int.castRingHom (ZMod L))
  have lo := (low_eigen_iff_kernelApprox s1 k).2 fun j i => (congrArg (k • ·) (r' j i)).trans (by split_ifs <;> simp)
  refine ⟨(base_block_mul lo r').symm.trans ((congrArg castBlock (mul_eq_one_comm.1 hVU3)).trans
    (submatrix_one _ ((Fin.castAdd_injective _ _).sumMap (Fin.castAdd_injective _ _)))), ?_⟩
  rw [← map_mul, mul_assoc, show castBlock A * castBlock V = castBlock (A * V) from ThetaAndLieBounds.T.intToRat_injective ((ThetaAndLieBounds.T.rat_matrix_mul _ _).trans
    ((congrArg castBlock (ThetaAndLieBounds.T.rat_matrix_mul _ _)).trans (base_block_mul hc (hV.map (Int.castRingHom ℚ)))).symm)]
  exact (congrArg castBlock (map_mul (gatherAt L) _ _)).trans (base_block_mul lo ((hA.mul hV).map (Int.castRingHom (ZMod L))))

theorem exists_scaled_conj_mem (f : Frame) {σ} {τ τ' : CoordinateFamily g} {u} (mk : GaloisCompatibleData σ τ τ' u) {𝔩 liePrime} (hl : IsOptimalLieSubalgebra 𝔩 τ) (hl' : IsOptimalLieSubalgebra liePrime τ')
    {a : MatrixFamily g ℤ} (h : ∃ b ∈ 𝔩, intToRat a - b ∈ IntLatticeEnd (-hcLe2 τ)) : ∃ m : ℕ, 0 < m ∧ ∀ L, 0 < L → ∃ y, queryKey y ∈ liePrime.toSubmodule ⊔ centralizerSubmodule2 τ' ∧
      ∀ V, gatherAt L (u L) * V = 1 → (m : ℤ) • (gatherAt L (u L) * (gatherAt L a * V)) = gatherAt L y := by
  obtain ⟨b, hb, en⟩ := h
  obtain ⟨m, B, m0, hB⟩ := ThetaMatrixArithmetic.exists_integral_matrix_multiple b
  obtain ⟨𝔨, t, htProp, -, -, le, -⟩ := (f.hScaleBound20 g σ _ _ _ mk).2 𝔩 hl.1
  have kl := ((f.lift_spec4 g 𝔨 _).2 t).2.2 liePrime _ hl'.1.1 (hl'.2.2 ▸ fun x hx => ⟨hx.1, ThetaAndLieBounds.T.lie_image_span_mono (le hl.2.1) hx.2⟩)
  obtain ⟨⟨w, -, hwProp⟩, a3⟩ := f.orbit_spec g σ _ _ _ mk
  obtain ⟨φ, hPhiFst, hPhiSnd⟩ := a3 (intToRat ((m : ℤ) • a - B)) (by
    rw [ThetaAndLieBounds.T.intToRat_sub, ThetaAndLieBounds.T.intToRat_smul, show intToRat B = _ from hB.symm, Int.cast_natCast, ← smul_sub, ThetaAndLieBounds.T.toR_smul,
      mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (neg_injective ((neg_mul _ _).symm.trans (en.trans (mul_neg _ _)))))
  obtain ⟨ψ, rfl, hψ⟩ := exists_integral_conjugate_of_congruences mk.action_entry_compatible hwProp hPhiFst
  refine ⟨m, m0, fun L hLie2 => ?_⟩
  obtain ⟨B', h1, c1⟩ := htProp L hLie2 B (show queryKey B ∈ 𝔩 from hB ▸ 𝔩.smul_mem _ hb)
  have c2 := hψ L hLie2
  simp only [congr_iff_reduce_eq, map_mul, map_sub, map_zsmul] at c1 c2
  refine ⟨B' + ψ, ?_, fun V hV => (smul_conj_eq_add hV c1 c2).trans (map_add _ _ _).symm⟩
  rw [ThetaMatrixArithmetic.intMatrixToRat_add]
  exact Submodule.add_mem_sup (kl h1) ((mem_commutant_iff_commute f mk.tgt _).1 ((neg_mul _ _).trans ((congrArg _ hPhiSnd).trans (mul_neg _ _).symm)))

theorem maps_steps_normalizer (x : Ext) {σ} {T T' : CoordinateFamily (g + r)} {u} (mk : GaloisThetaTransport2 σ T T' u) {𝔲 : Sub r} (hyPolar : depth4 𝔲) :
    IsModularlyIntertwined u (intStep (beta2 𝔲 T)) (intStep (beta2 𝔲 T')) := by
  obtain ⟨u', mk', hInverse5⟩ := ((x.is_galois_of_algebraic_alg_closed.2.1 g r).1 σ T T' u mk).1
  obtain ⟨𝔩, hl⟩ := (frame_estimate_of_power_bounds x.fr g _ mk.pure.src).2.2.1
  obtain ⟨liePrime, hl'⟩ := (frame_estimate_of_power_bounds x.fr g _ mk.pure.tgt).2.2.1
  replace hInverse5 : ∀ L, 0 < L → gatherAt L (u' L) * gatherAt L (u L) = 1 := fun L h => by
    simpa only [map_mul, map_one] using congr_iff_reduce_eq.1 (hInverse5 L h)
  intro N hN A hA
  obtain ⟨p, co, en⟩ := (mem_normalizer_iff_conditions x mk.src hyPolar hl _).1 hA
  obtain ⟨d, row⟩ : ∃ d, HasScalarLowerRows d A := p.2.elim fun c hc => ⟨_, kernelApprox_num ((low_eigen_iff_kernelApprox (A := -queryKey A)
    ((eq_neg_of_add_eq_zero_left p.1).trans (mul_neg _ _).symm) (-c)).1 fun j => by
      rw [neg_mulVec, neg_smul]; exact congrArg _ (hc j))⟩
  obtain ⟨e, e0, H⟩ := approx (fun L => u L * A * u' L) (intStep (beta2 𝔲 T')) fun y H => by
    have hyProp : IsInfinitesimallySymplectic y := H _ (LinearMap.mulRight ℚ (J _ ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap +
      LinearMap.mulLeft ℚ (J _ ℚ)) ⊥ 1 one_pos fun L hLie2 => exists_decomp_of_reduce_eq (map_zero ThetaMatrixArithmetic.intMatrixToRatHom)
        (transport_symplectic_mod mk hLie2 (hInverse5 L hLie2) p.1).choose_spec.2 (by
          clear * -
          rw [ThetaMatrixArithmetic.intMatrixToRat_add, ThetaMatrixArithmetic.intMatrixToRat_mul _ (J _ ℤ), ThetaMatrixArithmetic.intMatrixToRat_mul (J _ ℤ), show queryKey (J _ ℤ) = _ from ThetaAndLieBounds.T.intToRat_J, Nat.cast_one, one_smul]
          rfl)
    refine (mem_normalizer_iff_conditions x mk.tgt hyPolar hl' y).2 ⟨hyProp, ?_⟩ (fun Y hY => ?_) ?_
    · obtain ⟨c, hc⟩ := H _ LinearMap.id (kernelApproxSubmodule g r) 1 one_pos fun L hLie2 => exists_decomp_of_reduce_eq (L := L) (W := kernelApproxSubmodule g r)
        ⟨_, (((transport_kernelApprox_one mk L).mul row).mul (transport_kernelApprox_one mk' L)).map (Int.castRingHom ℚ)⟩ rfl (one_smul ℚ _)
      exact ⟨-c, fun j => neg_injective (by
        rw [← neg_mulVec, neg_smul, neg_neg]
        exact (low_eigen_iff_kernelApprox ((eq_neg_of_add_eq_zero_left hyProp).trans (mul_neg _ _).symm) c).2 hc j)⟩
    · obtain ⟨m, Z, m0, hZProp⟩ := ThetaMatrixArithmetic.exists_integral_matrix_multiple Y
      refine H _ (LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y) (specialHull 𝔲 T').toSubmodule m m0 fun L hLie2 => ?_
      clear H
      obtain ⟨Y₀, h0, c0⟩ := (x.is_galois_of_algebraic_alg_closed.2.2 g r _ _ _ _ 𝔲 mk' hyPolar).2 L hLie2 Z (Set.mem_of_eq_of_mem hZProp.symm
        ⟨(specialHull 𝔲 T').smul_mem _ hY.1, Submodule.smul_mem _ (m : ℚ) hY.2⟩)
      obtain ⟨W, h1, c1⟩ := (x.is_galois_of_algebraic_alg_closed.2.2 g r _ _ _ _ 𝔲 mk hyPolar).2 L hLie2 (A * Y₀ - Y₀ * A) (by
        rw [ThetaAndLieBounds.T.intToRat_sub, ThetaAndLieBounds.T.rat_matrix_mul, ThetaAndLieBounds.T.rat_matrix_mul]; exact co _ h0)
      refine exists_decomp_of_reduce_eq (x := u L * A * u' L * Z - Z * (u L * A * u' L)) h1.1 ?_ ?_
      · simp only [congr_iff_reduce_eq, map_mul, map_sub] at c0 c1 ⊢
        exact conj_commutator_eq (hInverse5 L hLie2) (mul_eq_one_comm.1 (hInverse5 L hLie2)) c0 c1
      · clear * - hZProp
        change _ = intToRat _
        rw [ThetaAndLieBounds.T.intToRat_sub, ThetaAndLieBounds.T.rat_matrix_mul _ Z, ThetaAndLieBounds.T.rat_matrix_mul Z, show intToRat Z = _ from hZProp.symm, mul_smul_comm, smul_mul_assoc,
          ← smul_sub]
        rfl
    · obtain ⟨m, m0, h⟩ := exists_scaled_conj_mem x.fr mk.pure hl hl' (a := castBlock A) en
      obtain ⟨b', hb', a, ha, e⟩ := Submodule.mem_sup.1 (H _ ⟨⟨castBlock, fun _ _ => rfl⟩, fun _ _ => rfl⟩
        (liePrime.toSubmodule ⊔ centralizerSubmodule2 (tau2 T')) m m0 fun L hLie2 => (h L hLie2).elim fun y h =>
          have q := transport_upperBlock_mod mk hLie2 (hInverse5 L hLie2) (transport_kernelApprox_one mk' L) p row
          exists_decomp_of_reduce_eq (x := (m : ℤ) • castBlock (u L * A * u' L)) h.1 ((map_zsmul _ _ _).trans ((congrArg _ q.2).trans (h.2 _ q.1)))
            (ThetaAndLieBounds.T.intToRat_smul m _).symm)
      exact ⟨b', hb', Set.mem_of_eq_of_mem (sub_eq_iff_eq_add'.2 e.symm) ((mem_commutant_iff_commute x.fr mk.pure.tgt a).2 ha)⟩
  obtain ⟨y, hy, c1⟩ := H N hN
  refine ⟨y, hy, congr_iff_reduce_eq.2 ?_⟩
  have d := dvd_mul_left N e
  rw [map_mul, map_mul, ← congr_iff_reduce_eq.1 c1, map_mul, map_mul, ← congr_iff_reduce_eq.1 (mk.action_entry_compatible N _ (by positivity) d),
    ← congr_iff_reduce_eq.1 (mk'.action_entry_compatible N _ (by positivity) d), mul_assoc _ (gatherAt N (u' N)), hInverse5 N hN, mul_one]

theorem normalizer_dim_transport : NormalizerConsequenceFromExt := fun x _ g r σ T T' u 𝔲 mk hyPolar => by
  obtain ⟨u', mk', hInverse5⟩ := ((x.is_galois_of_algebraic_alg_closed.2.1 g r).1 σ T T' u mk).1
  obtain ⟨u'', -, huProp⟩ := ((x.is_galois_of_algebraic_alg_closed.2.1 g r).1 _ _ _ _ mk').1
  exact ⟨(finrank_le_of_maps_steps hInverse5 (maps_steps_normalizer x mk hyPolar)).antisymm (finrank_le_of_maps_steps huProp (maps_steps_normalizer x mk' hyPolar)), maps_steps_normalizer x mk hyPolar⟩

end MixedShimura2.MixedArithmeticBounds
