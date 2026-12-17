/- Reading edition
Derives a compatibility relation for paired matchings and combines several matching and
positivity hypotheses to establish a permutation expansion statement, with exact content
depending on external predicates.
-/

import P.PureShimura.G.GaloisCompatibilityHypotheses
import P.PureShimura.R.RationalLinearMapsAndSpanExtension
import P.PureShimura.G.GraphSubspacesOfProductDomains
import P.PureShimura.C.CongruenceReductionAndTraceArguments

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.ResidueSubspaceFamily
open Matrix HermitianTransfer.B Module
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex SubFamily IsInfinitesimallySymplectic siegelProof hcLe2 intToRat toR CongruentMod)
open SubmoduleModel in
theorem restrictedStabilizer (hCombined3 : IntegralScalingHeightBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (m0 : FrobeniusNorm) (k : K) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (productCompatibility_holds : ProductCompatibility3) {D D' : Datum2} {T : GaloisCorrespondence2 D} {T' : GaloisCorrespondence2 D'} {σ U α y u y₁ v}
    (pa : Pair T T') (r : UniformPowerComparison D D' U α y y₁) (m : T.GaloisCompatibleData σ y y u) (m' : T'.GaloisCompatibleData σ y₁ y₁ v) : congruentIntertwinerOn u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pa
  obtain ⟨g1, -, hgSpec⟩ := productCompatibility_holds D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ y₁ v m').1
  have mp := (i σ _ _ fun N => shiftedVertexProduct e (u N) (v N)).2 ⟨y, y, u, y₁, y₁, v, m, m', rfl, rfl, fun _ _ => congr_refl2⟩
  have c := CoordinateAgreement.integer_steps_of_galois_flat hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag co mp (((hgSpec U α G g).2.2 y y₁).2 r)
  rw [mapsSubspace_iff_baseChange (P.wf _ _ _ _ mp).2.2.2.1, seq_block_diag_comm] at c
  refine (intertwinerOn_iff_baseChange w.c w'.c).2 fun z a => And.right (a := smooth_hypersurfaces_result u *ᵥ z ∈ hStab2 U) ?_
  rw [← mem_graph_extend_iff g, ← block_diagonal_mulVec_pair]
  exact c _ ((mem_graph_extend_iff g).2 ⟨a, rfl⟩)

theorem compatible_of_reduction (hCombined3 : IntegralScalingHeightBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (m0 : FrobeniusNorm) (k : K) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (productCompatibility_holds : ProductCompatibility3) (sp : SiegelModelExists) (scaleChain : GaloisConjugationStatement) (hOrderAux : HasPermutationExpansion) : HasPermutationExpansion.CongruenceOfGaloisCompatibility := by
  rintro S D g U ρ σ y u τ v ⟨r1, r2, hImageEq, evalFour, r, hRAux, hGrowth⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := exists_basis_of_siegelModel s
  obtain ⟨T, t, ex⟩ := scaleChain g E _ π s
  obtain ⟨w, hwSpec, a⟩ := ex σ τ τ v m' c
  obtain ⟨l, hl⟩ := (taggedConsistencyRows ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.basisCombination_injective)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, taggedConsistencyRows ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.exists_coords_of_symplectic (evalFour x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ project2 U, taggedConsistencyRows ℝ b (realMatrix α *ᵥ z) = r z := fun z => eq_on_span_of_eq_on (f := taggedConsistencyRows ℝ b ∘ₗ (realMatrix α).mulVecLin) fun x p => by
    rw [hRAux, ← e x p, toReal_basisCombination, rat_cast_mulVec_real]; rfl
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := restrictedStabilizer hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag productCompatibility_holds (α := α) (hOrderAux g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.basisCombination_injective (by rw [h.monoElt, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (evalFour x p).2 x' p']),
      h.basisCombination_injective (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : countable_algebraicClosure_rat x ∈ project2 U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← hGrowth _ o, h.monoElt, rat_cast_mulVec_real, e' _ o, h.hcLe2 τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m hwSpec
  obtain ⟨u', wf, -⟩ := (m0 D (correspondenceOfDatum (S.C D)) σ y y u m).1
  refine ⟨d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · refine Siegel2.CongruenceAndGaloisLifting.matrix_congr_trans (a N o (A₀ *ᵥ x) A _ (by rw [hA, intCast_mulVec_eq_smul_mulVec eA, map_smul, e _ p]) (castRat_basisCombination _))
      (Siegel2.CongruenceAndGaloisLifting.congrMod_mul ?_ (Siegel2.CongruenceAndGaloisLifting.matrix_congr_refl _ _))
    obtain rfl : B = taggedConsistencyRows ℤ b (B₀ *ᵥ x') := intToRat_injective (by rw [hB, castRat_basisCombination, intCast_mulVec_eq_smul_mulVec eB, map_smul, e _ p'])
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
