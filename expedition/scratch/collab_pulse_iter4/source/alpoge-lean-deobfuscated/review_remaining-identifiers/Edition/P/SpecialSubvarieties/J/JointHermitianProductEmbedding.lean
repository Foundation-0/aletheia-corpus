/- Reading edition
Builds a rational Lie algebra of block matrices from two embeddings, describes its
rational and complex members, and proves the admissible extension statement for the joint
period map.
-/

import P.SpecialSubvarieties.T.ThetaDataAxiomsAndReductions
import P.SpecialPoints.R.RationalHeightArithmetic
import P.SpecialSubvarieties.L.LieRepresentationAndKillingFormIdentities
import P.MixedShimura.B.BlockLieActionsAndProductLoci

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp.poly7
open Matrix Complex PureShimura2 MixedShimura3 HermitianTransfer.B MixedShimura2.BlockLieProducts MixedShimura2.LT.BlockSum
open Siegel2 (CoordinateFamily MatrixFamily Lie SymplecticIndex hcLe2 siegelProof)
open MixedShimura2 (siegelBlockMatrices left_auxiliary_condition_proof reindexedBlockDiagonal local_rules toC degreeBlock)
open GrowthBounds (E Le)
open PureShimuraBounds2.B (heightAtMost_mul heightAtMost_sum heightAtMost_mono HasCompatibleGaloisLift)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ}

theorem graph_eq_of_rank_zero (h4 : MixedShimura2.ComplexStructureEquivariance) {T : CoordinateFamily (g' + 0)} (h : T ∈ siegelBlockMatrices g' 0) : MixedShimura2.inducedMap T = local_rules (hcLe2 T) := by
  have e : ∀ p : SymplecticIndex g', (MixedShimura2.e3 g' 0).symm p = .inl p := fun p => (MixedShimura2.e3 g' 0).symm_apply_eq.2 (by rcases p with p | p <;> rfl)
  rw [(h4 _ _ T h).2.2.1]
  ext p q
  change fromBlocks _ _ _ _ ((MixedShimura2.e3 g' 0).symm p) ((MixedShimura2.e3 g' 0).symm q) = _
  rw [e, e]
  rfl
theorem exists_int_factorial_mul {ι : Type} {b : ℕ} {f : ι → ℚ} (h : ∀ i, PureShimuraBounds2.HeightAtMost2 b (f i)) :
    ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = b.factorial * f i ∧ |k i| ≤ (b.factorial * b : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)
theorem heightAtMost_of_flagWeights (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) {b : ℕ} {q : ℚ} (h : PureShimuraBounds2.flagWeightsSatisfy b q) : PureShimuraBounds2.HeightAtMost2 b q := by
  obtain ⟨P, a, b', c, e⟩ := h
  obtain ⟨u, v⟩ := (algebraic_height_properties b q ⟨P, a, b', c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  rw [Int.abs_eq_natAbs] at v
  exact ⟨Nat.cast_le.1 v, u⟩
variable {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲) (c : HermitianTransfer.PeriodRepresentation B.D.L B.D.y₀ (g' + 0) m)
def hNormSmul : Fin n ⊕ Fin m → MatrixFamily ((g + g') + (r + 0)) ℚ :=
  Sum.elim (fun i => left_auxiliary_condition_proof (e.ρ (Pi.single i 1)) (∑ k, e.α k i • c.ρ k)) fun k => left_auxiliary_condition_proof 0 (c.z k)
def twistedBlock (R : Type) [Field R] (x : Vec2 n R) (w : Vec2 m R) : MatrixFamily ((g + g') + (r + 0)) R :=
  left_auxiliary_condition_proof (∑ i, x i • (e.ρ (Pi.single i 1)).map (Rat.cast : ℚ → R)) (rhoLinear R c (e.α.map (Rat.cast : ℚ → R) *ᵥ x) + zCombination R c w)
theorem sum_smul_eq_twistedBlock (R : Type) [Field R] [CharZero R] (v : Fin n ⊕ Fin m → R) :
    ∑ a, v a • (hNormSmul e c a).map (Rat.cast : ℚ → R) = twistedBlock e c R (v ∘ .inl) (v ∘ .inr) := matrix_ext_of_reindexed_entries fun p q => by
  simp only [twistedBlock, Matrix.sum_apply, Matrix.smul_apply, map_apply, Fintype.sum_sum_type, hNormSmul, Sum.elim_inl, Sum.elim_inr, symplecticBlockSum_apply_equiv]
  rcases p with p | p <;> rcases q with q | q <;>
    simp [rho_linear_apply, central_linear_apply, Matrix.sum_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem block_rat_eq (x : Vec2 n ℚ) (w : Vec2 m ℚ) : twistedBlock e c ℚ x w = left_auxiliary_condition_proof (e.ρ x) (rhoLinear ℚ c (e.α *ᵥ x) + zCombination ℚ c w) := by
  refine congrArg (left_auxiliary_condition_proof · _) ?_
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul e.ρ _ _).symm
theorem mem_span_range_iff {A} : A ∈ Submodule.span ℚ (Set.range (hNormSmul e c)) ↔ ∃ x w, A = left_auxiliary_condition_proof (e.ρ x) (rhoLinear ℚ c (e.α *ᵥ x) + zCombination ℚ c w) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans ((sum_smul_eq_twistedBlock e c ℚ v).trans (block_rat_eq e c _ _))⟩,
    fun ⟨x, w, h⟩ => ⟨Sum.elim x w, ((sum_smul_eq_twistedBlock e c ℚ (Sum.elim x w)).trans (block_rat_eq e c x w)).trans h.symm⟩⟩
def logHeight2 : Lie ((g + g') + (r + 0)) := { Submodule.span ℚ (Set.range (hNormSmul e c)) with
  lie_mem' := fun {A A'} h h' => by
    obtain ⟨x, w, rfl⟩ := (mem_span_range_iff e c).1 h
    obtain ⟨x', w', rfl⟩ := (mem_span_range_iff e c).1 h'
    refine (mem_span_range_iff e c).2 ⟨ad D.L ℚ x *ᵥ x', 0, ?_⟩
    rw [Ring.lie_def, symplecticBlockSum_mul, symplecticBlockSum_mul, blockSum_sub_blockSum, commutator_rho_add_central, map_zero, add_zero (rhoLinear ℚ c _), (e.monoElt x).2.2, mulVec_mulVec, mulVec_mulVec,
      (e.monoElt x).2.1] }
theorem mem_complexify_iff {A} : A ∈ degreeBlock (logHeight2 e c) ↔ ∃ x w, A = twistedBlock e c ℂ x w := by
  have : degreeBlock (logHeight2 e c) = Submodule.span ℂ (Set.range fun a => toC (hNormSmul e c a)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨A, h, rfl⟩
      obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun a => v a, Matrix.ext fun p q => ?_⟩
      simp only [toC, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, Submodule.subset_span (s := Set.range (hNormSmul e c)) ⟨a, rfl⟩, rfl⟩
  rw [this, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans (sum_smul_eq_twistedBlock e c ℂ v)⟩, fun ⟨x, w, h⟩ => ⟨Sum.elim x w, (sum_smul_eq_twistedBlock e c ℂ _).trans h.symm⟩⟩
theorem preserves_of_mem (locUnif : Siegel2.LocalUniformization) : ∀ A ∈ logHeight2 e c, MixedShimura2.IsParabolicInfinitesimal A := fun A h => by
  obtain ⟨x, w, rfl⟩ := (mem_span_range_iff e c).1 h
  obtain ⟨a, t, b⟩ := (e.monoElt x).1
  exact ⟨blockSum_form_condition_iff.2 ⟨a, generated_lie_is_symplectic c locUnif _ ((mem_lie_span_iff_rho_add_central c _).2 ⟨_, _, rfl⟩)⟩, t, (blockSum_low_action_iff t).2 ⟨b, fun j => j.elim0⟩⟩
theorem sizeAtMost_imageSet (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) {R : ℕ} (s : separatedImageBound e R) (z : PureShimuraBounds2.hermitianDataHeightAtMost c R) : MixedShimura2.SizeAtMost2 (logHeight2 e c) (E 2 R) := by
  have b : GrowthBounds.ScaleAtLeast65536 R := s.2.2.1.1.1
  have p : 65536 ≤ R := b
  have l : R ≤ (R * R + R * R) ^ R := (show R ≤ R * R + R * R by nlinarith).trans (Nat.le_self_pow (by omega) _)
  have h0 : PureShimuraBounds2.HeightAtMost2 ((R * R + R * R) ^ R) 0 := ⟨Nat.zero_le _, le_trans (show 1 ≤ R by omega) l⟩
  have h : ∀ a u, PureShimuraBounds2.HeightAtMost2 ((R * R + R * R) ^ R) (hNormSmul e c a (Prod.fst u) u.2) := fun a ⟨u, v⟩ => by
    obtain ⟨u, rfl⟩ := (symplecticSumEquiv g r g' 0).surjective u
    obtain ⟨v, rfl⟩ := (symplecticSumEquiv g r g' 0).surjective v
    rcases a with i | k <;> simp only [hNormSmul, Sum.elim_inl, Sum.elim_inr, symplecticBlockSum_apply_equiv] <;> rcases u with u | u <;> rcases v with v | v
    exacts [heightAtMost_mono (heightAtMost_of_flagWeights algebraic_height_properties (s.2.2.2.2.1 i u v)) l, h0, h0, by
      rw [fromBlocks_apply₂₂, Matrix.sum_apply]
      exact heightAtMost_mono (heightAtMost_sum _ fun k => heightAtMost_mul (heightAtMost_of_flagWeights algebraic_height_properties (s.2.2.2.1 k i)) (z.2.2.1 k u v))
        (Nat.pow_le_pow_right (by nlinarith) (by simpa using s.2.2.1.1.2.1.1)), h0, h0, h0, heightAtMost_mono (z.2.2.2 k u v) l]
  have A : ∀ {j}, Le j R R := Le.pairSub le_rfl
  have N := GrowthBounds.up (k := 2) (GrowthBounds.le_E_one_of_Le b (Le.mul (Le.factorial3 (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A))
    (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A)))
  generalize (R * R + R * R) ^ R = b at h N
  refine ⟨1, fun _ => one_mulVec _, Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨k, hk⟩ := exists_int_factorial_mul (h a)
  have f : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.factorial_ne_zero
  rw [← inv_smul_smul₀ f (hNormSmul e c a)]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(logHeight2 e c).smul_mem _ (Submodule.subset_span (s := Set.range (hNormSmul e c)) ⟨a, rfl⟩),
    of fun u v => k (u, v), fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 N), ?_⟩)
  have o : Siegel2.intToRat (1 : Siegel2.SubFamily ((g + g') + (r + 0))).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1
theorem of_real_period_eq (x : Vec2 B.D.n ℝ) : local_rules (c.coordinateEmbedding2 x) = rhoLinear ℂ c ((2 : ℂ) • permutationTags x) + zCombination ℂ c fun k => c.t k := Matrix.ext fun p q => by
  simp [double_eq_add, local_rules, permutationTags, rho_linear_apply, central_linear_apply, Matrix.sum_apply, Finset.mul_sum, mul_assoc]
variable {c} (h4 : MixedShimura2.ComplexStructureEquivariance) {τ : Vec2 B.D.n ℝ → CoordinateFamily (g' + 0)} (hCompatible12 : HasCompatibleGaloisLift c τ)
include h4 hCompatible12
theorem weightedSupportSum_mem_and_eq {μ : Vec2 n ℂ} (h : μ ∈ MixedShimura3.hermitianDomain2 D μ₀) : reindexedBlockDiagonal (e.σ μ).1 (τ (e.σ μ).2) ∈ siegelBlockMatrices (g + g') (r + 0) ∧
    MixedShimura2.inducedMap (reindexedBlockDiagonal (e.σ μ).1 (τ (e.σ μ).2)) = twistedBlock e c ℂ ((2 * I) • μ) fun k => c.t k := by
  obtain ⟨a1, a2, a3⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  obtain ⟨b1, b2⟩ := hCompatible12 _ a1.2
  have t : τ (e.σ μ).2 ∈ siegelBlockMatrices g' 0 := ⟨b1.1.1, b1.1⟩
  have u := (siegelBlockSum_mem_mixed_iff _ _).2 ⟨a1.1, t⟩
  refine ⟨u, ?_⟩
  rw [complexStructure_siegelBlockSum h4 _ _ u, graph_eq_of_rank_zero h4 t, b2, of_real_period_eq, a2, a3, twistedBlock, mulVec_smul, smul_smul, Finset.smul_sum]
  exact congrArg (left_auxiliary_condition_proof · _) (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)
theorem mem_domain_of_twistedBlock (l1 : Siegel2.coefficientNorm2) (periodPoints2 : HermitianTransfer.DomainPointsHaveHermitianLifts) {Y : CoordinateFamily ((g + g') + (r + 0))} (h : Y ∈ siegelBlockMatrices (g + g') (r + 0)) {μ : Vec2 n ℂ} {w : Vec2 m ℂ}
    (u : MixedShimura2.inducedMap Y = twistedBlock e c ℂ ((2 * I) • μ) w) : μ ∈ MixedShimura3.hermitianDomain2 D μ₀ ∧ reindexedBlockDiagonal (e.σ μ).1 (τ (e.σ μ).2) = Y := by
  obtain ⟨s, T, rfl⟩ := matrixBlock h4 h u
  obtain ⟨a1, a2⟩ := (siegelBlockSum_mem_mixed_iff _ _).1 h
  obtain ⟨b1, b2⟩ := blockSum_injective ((complexStructure_siegelBlockSum h4 _ _ h).symm.trans u)
  have t : T ∈ siegelProof (g' + 0) := a2.2
  rw [graph_eq_of_rank_zero h4 a2] at b2
  generalize hy : e.α.map (Rat.cast : ℚ → ℂ) *ᵥ (2 * I) • μ = y at b2
  obtain ⟨x, x1, -, hxSpec⟩ := periodPoints2 _ _ _ _ _ c B.D.mem T ⟨t, hcLe2 T, (mem_real_span_iff_rho_add_central c _).2 ⟨fun i => (y i).re, fun i => (w i).re,
    Matrix.ext fun p q => by simpa [local_rules, rho_linear_apply, central_linear_apply, Matrix.sum_apply] using congrArg re (congrFun₂ b2 p q)⟩,
    (((l1 _).1 T t).2.2.2.2 _).2 rfl⟩
  rw [hxSpec, of_real_period_eq] at b2
  have c1 := rho_argument_eq_mod_centralizer c B.D.mem (central_commutes_rho c _) (central_commutes_rho c _) b2
  rw [← hy, mulVec_smul, ← smul_smul] at c1
  obtain ⟨d1, d2⟩ := (e.pt μ (s, x)).2 ⟨⟨a1, x1⟩, smul_right_injective _ two_ne_zero c1, b1.trans (by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm)⟩
  rw [← d2]
  exact ⟨d1, congrArg (reindexedBlockDiagonal s) ((l1 _).2.1 (hCompatible12 x x1).1.1 t ((hCompatible12 x x1).2.trans hxSpec.symm))⟩
omit h4 hCompatible12

theorem admissible_extension_exists (l1 : Siegel2.coefficientNorm2) (locUnif : Siegel2.LocalUniformization) (h4 : MixedShimura2.ComplexStructureEquivariance) (periodPoints2 : HermitianTransfer.DomainPointsHaveHermitianLifts) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) : BoundedAdmissibleExtensionExists := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s z hCompatible12 _ _ _ _
  have f := fun μ => weightedSupportSum_mem_and_eq (g' := g') (c := c) (μ := μ) e h4 hCompatible12
  have k := fun μ h => (mem_complexify_iff (g' := g') e c).2 ⟨_, _, (f μ h).2⟩
  have o := mem_connectedComponentIn h₀
  refine ⟨logHeight2 (g' := g') e c, ⟨(f _ o).1, preserves_of_mem e _ locUnif, k _ o⟩, sizeAtMost_imageSet e _ algebraic_height_properties s z, Set.ext fun Y => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, w, u⟩ := (mem_complexify_iff e _).1 ((Submodule.sub_mem_iff_left _ (k _ o)).1 h.2)
    rw [← smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero) x] at u
    exact ⟨_, mem_domain_of_twistedBlock (g' := g') (c := c) e h4 hCompatible12 l1 periodPoints2 h.1 u⟩
  · rintro ⟨μ, h, rfl⟩
    exact ⟨(f μ h).1, sub_mem (k μ h) (k _ o)⟩
end ShimuraComponentBounds.IsProductDecomp.poly7
