/- Reading edition
Collects linear algebra facts over ℚ and ℝ, including injectivity on a subspace via
dimension, compatibility of casts with matrix products, and agreement of linear maps on
real spans.
-/

import P.PureShimura.S.SymplecticLieAlgebraIntegralBasis

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.ResidueSubspaceFamily
open Matrix HermitianTransfer.B Module
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex SubFamily IsInfinitesimallySymplectic siegelProof hcLe2 intToRat toR CongruentMod)
variable {n n' : ℕ}
theorem injOn_iff_finrank_le_map (f : Vec2 n ℚ →ₗ[ℚ] Vec2 n' ℚ) (U : RationalSubspace n) : Set.InjOn f U ↔ finrank ℚ U ≤ finrank ℚ (U.map f) := by
  have := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at this
  rw [Set.injOn_iff_injective]
  change Function.Injective (f.domRestrict U) ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega
theorem rat_cast_mulVec_real (α : Matrix (Fin n') (Fin n) ℚ) (x : Vec2 n ℚ) : countable_algebraicClosure_rat (α *ᵥ x) = realMatrix α *ᵥ countable_algebraicClosure_rat x :=
  funext ((Rat.castHom ℝ).map_mulVec α x)
theorem intCast_mulVec_eq_smul_mulVec {A : Matrix (Fin n') (Fin n) ℤ} {α : Matrix (Fin n') (Fin n) ℚ} {d : ℚ} (e : A.map (Int.cast : ℤ → ℚ) = d • α)
    (a : Vec2 n ℤ) : matrixCentralizer (A *ᵥ a) = d • α *ᵥ matrixCentralizer a :=
  (funext ((Int.castRingHom ℚ).map_mulVec A a)).trans ((congrArg (· *ᵥ matrixCentralizer a) e).trans (smul_mulVec _ _ _))
theorem eq_on_span_of_eq_on {V : Type} [AddCommGroup V] [Module ℝ V] {U : RationalSubspace n} {f f' : Vec2 n ℝ →ₗ[ℝ] V} (h : ∀ x ∈ U, f (countable_algebraicClosure_rat x) = f' (countable_algebraicClosure_rat x))
    {z} (m : z ∈ project2 U) : f z = f' z := LinearMap.eqOn_span' (Set.forall_mem_image.2 h) m

theorem torsion_card_eq_of_base_change : SiegelPairingReduction := by
  rintro m0 k hIgnore hGraph sp hScaleChain hPermutationExpansion S D g U ρ σ y y' u τ τ' v ⟨r1, r2, hImageEq, hEval, r, hRAux, hGrowth⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := exists_basis_of_siegelModel s
  obtain ⟨T, t, ex⟩ := hScaleChain g E _ π s
  obtain ⟨w, hWitnessSpec, a⟩ := ex σ τ τ' v m' c
  obtain ⟨l, hl⟩ := (taggedConsistencyRows ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.basisCombination_injective)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, taggedConsistencyRows ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.exists_coords_of_symplectic (hEval x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ project2 U, taggedConsistencyRows ℝ b (realMatrix α *ᵥ z) = r z := fun z => eq_on_span_of_eq_on (f := taggedConsistencyRows ℝ b ∘ₗ (realMatrix α).mulVecLin) fun x p => by
    rw [hRAux, ← e x p, toReal_basisCombination, rat_cast_mulVec_real]; rfl
  obtain ⟨U', β, ⟨hSubspaceSpec, -, hMapSpec⟩, hDeltaLe, hTensorSpec, hCertificate, -⟩ := hGraph D E (correspondenceOfDatum (S.C D)) T σ U α y y' u _ _ w (hPermutationExpansion g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.basisCombination_injective (by rw [h.monoElt, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (hEval x p).2 x' p']),
      h.basisCombination_injective (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : countable_algebraicClosure_rat x ∈ project2 U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← hGrowth _ o, h.monoElt, rat_cast_mulVec_real, e' _ o, h.hcLe2 τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m hWitnessSpec
  obtain ⟨u', wf, -⟩ := (m0 D (correspondenceOfDatum (S.C D)) σ y y' u m).1
  obtain ⟨w', wf', -⟩ := (m0 E T σ _ _ w hWitnessSpec).1
  have i : Set.InjOn β.mulVecLin U' := (injOn_iff_finrank_le_map _ _).2 (hTensorSpec.trans_le (((injOn_iff_finrank_le_map α.mulVecLin U).1 fun x p x' p' z =>
    hImageEq p p' ((e x p).symm.trans ((congrArg _ z).trans (e x' p')))).trans
      (k E w w' wf' _ _ (((hIgnore D E u u' w w' α wf wf').2 U U' β hCertificate hDeltaLe).1 ((k D u u' wf U U' hDeltaLe).2.2.2.2 hTensorSpec.le).1).1).1))
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := hCertificate
  refine ⟨U', taggedConsistencyRows ℚ b ∘ₗ β.mulVecLin, ⟨hSubspaceSpec, m'.tgt, fun x p x' p' z => i p p' (h.basisCombination_injective z), fun x p => ⟨h.repMatrix _, fun x' p' =>
    (congrArg (taggedConsistencyRows ℚ b) ((hMapSpec x p).1 x' p')).trans (h.monoElt _ _)⟩, taggedConsistencyRows ℝ b ∘ₗ (realMatrix β).mulVecLin,
    fun x => (congrArg (taggedConsistencyRows ℝ b) (rat_cast_mulVec_real β x).symm).trans (toReal_basisCombination _).symm, fun x p => ?_⟩, hDeltaLe, d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · change _ * taggedConsistencyRows ℝ b (realMatrix β *ᵥ x) - taggedConsistencyRows ℝ b (realMatrix β *ᵥ x) * _ = (2 : ℝ) • taggedConsistencyRows ℝ b (realMatrix β *ᵥ _)
    rw [h.hcLe2 τ' m'.tgt, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← h.monoElt]
    exact congrArg (fun y => (2 : ℝ) • taggedConsistencyRows ℝ b y) (eq_on_span_of_eq_on (f := (ad E.L ℝ (π τ')).mulVecLin ∘ₗ (realMatrix β).mulVecLin)
      (f' := (realMatrix β).mulVecLin ∘ₗ (ad D.L ℝ y').mulVecLin)
      (fun x p => (congrArg (ad E.L ℝ (π τ') *ᵥ ·) (rat_cast_mulVec_real β x).symm).trans (hMapSpec x p).2) p)
  · refine Siegel2.CongruenceAndGaloisLifting.matrix_congr_trans (a N o (A₀ *ᵥ x) A _ (by rw [hA, intCast_mulVec_eq_smul_mulVec eA, map_smul, e _ p]) (castRat_basisCombination _))
      (Siegel2.CongruenceAndGaloisLifting.congrMod_mul ?_ (Siegel2.CongruenceAndGaloisLifting.matrix_congr_refl _ _))
    obtain rfl : B = taggedConsistencyRows ℤ b (B₀ *ᵥ x') := intToRat_injective (by rw [hB, castRat_basisCombination, intCast_mulVec_eq_smul_mulVec eB, map_smul]; rfl)
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.action_entry_compatible N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, latticeMap_apply, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end PureShimura2.LinearGroup.ResidueSubspaceFamily
