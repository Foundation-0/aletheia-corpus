/- Reading edition
Assembles torus-conjugate data into exact admissibility of the level-function family,
giving a dimension-preserving model for the extended representation and orthogonality for
disjoint index embeddings.
-/

module
public import P.CoordinateModels.C.CoreTransferOfModularEmbeddingsPart2
public import P.CoordinateModels.E.ExtendedRepConesAndInvariancePart2
public import P.CoordinateModels.M.ModularEmbeddingThreePointBoundsPart2
import P.CoordinateModels.N.NondegenerateDigitsAndPrimitiveVectorsPart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 D) {U : Set ℝ}
  (hU : IsOpen U) (hI : U ⊆ admissibleWindow p) {lam : ℝ≥0} (ok : withinBounds p (indicatorWeight U) lam)
namespace Scheme2
include hU hI ok

theorem extended_rep_torus_conjugate_condition (m : ℕ) (ι : ℕ ↪ ℕ) : IsGaussianEmbedding m (logInner p (indicatorWeight U) (indicatorWeight U)) (S.extendedRep (indicatorWeight U) lam ι) :=
  ⟨S.extendedRep_valid ok, S.flat_subcone_generated_by_extended_rep ok, S.matchedGenerated_of_mem_split_cone ok, fun g => (S.base_proof hU hI ok g).1,
    fun g => (S.base_proof hU hI ok g).2⟩

theorem exists_equivariant_realization (m : ℕ) (ι : ℕ ↪ ℕ) :
    ∃ (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))) (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel)
      (hφ : FiniteRankModel.PreservesDim φ),
      ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N :=
  CoordinateModels.exists_equivariant_realization (S.extended_rep_torus_conjugate_condition hU hI ok m ι) (S.matrixDimInvariant_lifted_tags ok) fun l _ hj => S.exists_opposite_orthogonal_on ok l hj

omit hU hI in
private theorem rename_linePoint_filtration {m : ℕ} (ι : ℕ ↪ ℕ) (g : RenamingGroup) {a : LevelVector p m} (ha : IsPrimitive2 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.extendedRep (indicatorWeight U) lam ι (linearCombo a i) = S.G (indicatorWeight U) (m + 1) i (rename2 g (coordForm ι a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg _ _), S.finiteBlockFiltration_linePoint ok.pf ha hi]
  exact (S.up_symmetric ok.pf hi).eqv g _ (nondegenerate_of_primitive (ι := ι) ha)

omit hU hI in
private theorem gram_eq_zero_of_disjoint_embeddings {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : Condition p m}
    {N' : Condition p m'} (hN : isTame N) (hN' : isTame N') :
    pairing2 (S.extendedRep (indicatorWeight U) lam ι N) (S.extendedRep (indicatorWeight U) lam ι' N') = 0 := by
  obtain ⟨auxWitness, d, on⟩ := S.extendedRep_polar_supported (ι := ι) ok hN
  obtain ⟨-, d', hOnPrime⟩ := S.extendedRep_polar_supported (ι := ι') ok hN'
  exact gram_eq_zero_of_disjoint_support (disjoint_initialCoordSet_of_avoids h _ _ d d') auxWitness on hOnPrime

variable [NeZero p]

omit hU hI in
private theorem reduced_generator_eq_single_comb {m n : ℕ} (hm : m < n) {L : SampleDomain → ZMod (p ^ n)}
    (hL : Uniform2 fun ω (_ : Unit) => L ω) {i : Fin n} (hi : (i : ℕ) ≤ m) :
    S.G (indicatorWeight U) (m + 1) (i + 1) (reduce2 p (m + 1) ∘ L) =
      S.primePowerCombination (indicatorWeight U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.weightedGeneratorSum_single ok.pf hL, ← S.generator_up (Nat.succ_le_succ hi) hm]

theorem flattenFinEquiv {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ)
    (E : σ × Bool → SampleDomain → ZMod (p ^ n)) (hj : ∀ β, j β < n) (hE : Uniform2 fun ω α => E α ω) :
    Nonempty (BlockData (S.primePowerCombination (indicatorWeight U) n) (logInner p (indicatorWeight U) (indicatorWeight U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := exists_injective_variable_code hj hE
  choose Ω X φ hφ e using fun β => S.exists_equivariant_realization hU hI ok (j β) (ι β)
  have move : ∀ β N, isTame N → FiniteRankModel.mapFiltration ((W.act.hom g).comp (φ β)) ((hφ β).comp (W.hActDim g) Unit)
      ((X β).ζ N) = g • S.extendedRep (indicatorWeight U) lam (ι β) N := fun β N hN => by rw [← e β N hN]; rfl
  have hTrueComponentEq : ∀ β, rename2 g (coordForm (ι β) (basisVector 1 : LevelVector p (j β))) = reduce2 p (j β + 1) ∘ E (β, true) :=
    fun β => by rw [coordForm, linear_form_single_one]; exact hg β true
  refine ⟨⟨Ω, X, fun β => (W.act.hom g).comp (φ β), fun β => (hφ β).comp (W.hActDim g),
    fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [move β N hN, move β' N' hN', inner_smul_smul2]
    exact S.gram_eq_zero_of_disjoint_embeddings ok (fun l l' h => ne (sep β β' l l' h)) hN hN'
  · rw [move β _ (.inl (linePoint_fg _ _)), S.rename_linePoint_filtration ok _ g (basis_image_zero_add_smul_one _) (Nat.succ_le_succ hi),
      ← S.reduced_generator_eq_single_comb ok (hj β) (nondegenerate_sheared_pair_first hE β y) hi]
    refine congrArg _ (funext fun ω => ?_)
    have h0 := congrFun (hg β false) ω
    have h1 := congrFun (hg β true) ω
    simp only [coordForm, linear_form_add, linear_form_smul, linear_form_single_one, rename2, Function.comp_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Bool.toNat_false, Bool.toNat_true] at h0 h1 ⊢
    rw [reduce_add (hj β), reduce_mul (hj β), h0, h1]
  · rw [move β _ (.inl (linePoint_fg _ _)), S.rename_linePoint_filtration ok _ g basis_image_one_vector (Nat.succ_le_succ hi), hTrueComponentEq]
    exact S.reduced_generator_eq_single_comb ok (hj β) (nondegenerate_pair_second hE β) hi

theorem exact (n : ℕ) : IsAdmissibleZeta (S.primePowerCombination (indicatorWeight U) n) (logInner p (indicatorWeight U) (indicatorWeight U)) :=
  ⟨ok.pos, ⟨_, _, S.scheme_tensor_admissible ok.pf ok.le⟩, fun _ a hE => S.comb_matchedGenerated ok.pf hE a,
    fun j E hj hE => S.flattenFinEquiv hU hI ok j E hj hE⟩

end Scheme2
end AuxiliaryTheory.CoordinateModels
