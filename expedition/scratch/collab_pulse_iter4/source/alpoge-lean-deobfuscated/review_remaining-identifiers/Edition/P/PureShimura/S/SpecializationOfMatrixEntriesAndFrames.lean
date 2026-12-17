/- Reading edition
Extends entrywise specialization of function-field elements to matrices, determinants and
inverses, and uses it to identify elements, compare automorphisms and solve eigenvector
conditions at regular points.
-/

import P.PureShimura.D.DerivationFramePullbackAlongAutomorphisms
import P.PureShimura.S.StarSymmetryOfAnnihilatedVectors
import P.PureShimura.D.DerivationsOfMatricesAndFrameTransport
import P.PureShimura.J.JetCompatibilityUnderRingMaps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.P
open Matrix Finset Complex Filter Topology PureShimura2.L
open scaleFactor5 (LocalAlgebraicChart)
open normProduct (ratMatrixToComplex)
open MatrixGroup (AlgNumbers AuxiliaryBounds TorsionExponents)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (mem_periodPoints_of_mem_domain)
variable {D : Datum2} {K : LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {n N : ℕ} {c : FiniteCoords μ n} {y : Vec2 D.n ℝ} {ι κ κ' : Type}
local notation "complexScalarMap" => algebraMap ℂ (DifferentialFieldModel.M μ)

variable (μ y) in
def entrywiseSpecializes (S : Matrix ι κ μ.M) (S' : Matrix ι κ ℂ) : Prop := ∀ i j, consistentBlockSum μ y (S i j) (S' i j)
section
variable (hy : y ∈ D.X)
include hy
theorem entrywiseSpecializes.mul [Fintype κ] {S : Matrix ι κ μ.M} {S'} {T : Matrix κ κ' μ.M} {T'} (h : entrywiseSpecializes μ y S S') (h' : entrywiseSpecializes μ y T T') :
    entrywiseSpecializes μ y (S * T) (S' * T') := fun i j => consistentBlockSum.sum2 hy (fun k => (h i k).mul hy (h' k j)) univ
theorem entrywiseSpecializes.const (S : Matrix ι κ ℂ) : entrywiseSpecializes μ y (S.map complexScalarMap) S := fun i j => consistentBlockSum.const hy (S i j)
theorem consistentBlockSum.ofReal_dotProduct [Fintype κ] {u v : κ → μ.M} {u' v'} (h : ∀ i, consistentBlockSum μ y (u i) (u' i)) (h' : ∀ i, consistentBlockSum μ y (v i) (v' i)) :
    consistentBlockSum μ y (u ⬝ᵥ v) (u' ⬝ᵥ v') := consistentBlockSum.sum2 hy (fun k => (h k).mul hy (h' k)) univ
theorem consistentBlockSum.int (z : ℤ) : consistentBlockSum μ y z z := (congrArg (consistentBlockSum μ y · _) (map_intCast complexScalarMap z)).mp (consistentBlockSum.const hy _)
theorem entrywiseSpecializes.det {S : SquareMatrix N μ.M} {S'} (h : entrywiseSpecializes μ y S S') : consistentBlockSum μ y S.det S'.det := by
  rw [det_apply', det_apply']
  exact consistentBlockSum.sum2 hy (fun σ => (consistentBlockSum.int hy _).mul hy (consistentBlockSum.abelianProd hy (fun i => h _ _) univ)) univ
theorem entrywiseSpecializes.continuous_ad {s : Fin N → SquareMatrix N μ.M} {s'} (h : ∀ i, entrywiseSpecializes μ y (s i) (s' i)) {u u'} (h' : ∀ i, consistentBlockSum μ y (u i) (u' i)) :
    entrywiseSpecializes μ y (continuous_ad s u) (continuous_ad s' u') := fun i j => by
  rw [matrixSubring2.continuous_ad, matrixSubring2.continuous_ad, Matrix.sum_apply, Matrix.sum_apply]
  exact consistentBlockSum.sum2 hy (fun k => (h' k).mul hy (h k i j)) univ
theorem entrywiseSpecializes.one2 : entrywiseSpecializes μ y (1 : SquareMatrix N μ.M) 1 := (congrArg (entrywiseSpecializes μ y · 1) (Matrix.map_one _ (map_zero complexScalarMap) (map_one complexScalarMap))).mp (.const hy 1)
theorem entrywiseSpecializes.inv2 {S : SquareMatrix N μ.M} {S'} (h : entrywiseSpecializes μ y S S') (d : S'.det ≠ 0) : IsUnit S.det ∧ entrywiseSpecializes μ y S⁻¹ S'⁻¹ := by
  have e := h.det hy
  have u : IsUnit S.det := Ne.isUnit fun z => d (e.2.symm.trans (z ▸ (consistentBlockSum.topPath hy).2))
  have m := inv_mem' (μ.O y).toSubring (mul_nonsing_inv S u) (fun i j => (h i j).1)
    (((μ.hom y hy).2.2.2 _ e.1).1 (e.2.trans_ne d))
  have := h.mul hy (T' := S⁻¹.map (μ.val y)) fun i j => ⟨m i j, rfl⟩
  rw [mul_nonsing_inv S u] at this
  rw [inv_eq_right_inv (Matrix.ext fun i j => (this i j).2.symm.trans (entrywiseSpecializes.one2 hy i j).2)]
  exact ⟨u, fun i j => ⟨m i j, rfl⟩⟩
theorem eq_of_eventually_same_value {a a' : μ.M} (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, consistentBlockSum μ x a z ∧ consistentBlockSum μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, consistentBlockSum μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.neg2 m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
theorem eventually_mem_local_ring [Finite ι] {a : ι → μ.M} (h : ∀ i, a i ∈ μ.O y) : ∀ᶠ x in 𝓝[D.X] y, ∀ i, a i ∈ μ.O x :=
  eventually_all.2 fun i => ((μ.hom y hy).2.2.2 _ (h i)).2.2.1
theorem exists_specializing_frame : ∃ S : SquareMatrix D.n μ.M, ∀ x ∈ D.X, entrywiseSpecializes μ x S (EntrywiseAnalyticAt.P.E D x) := by
  refine ⟨1 + ad D.L μ.M (K.B.map complexScalarMap *ᵥ μ.v) + complexScalarMap 2⁻¹ • (ad D.L μ.M (K.B.map complexScalarMap *ᵥ μ.v) * ad D.L μ.M (K.B.map complexScalarMap *ᵥ μ.v)),
    fun x m i j => ?_⟩
  have Z : entrywiseSpecializes μ x (ad D.L μ.M (K.B.map complexScalarMap *ᵥ μ.v)) (ad D.L ℂ (K.B *ᵥ K.cd x)) :=
    entrywiseSpecializes.continuous_ad m (fun k i j => consistentBlockSum.int m _) fun k => consistentBlockSum.ofReal_dotProduct m (entrywiseSpecializes.const m K.B k) (μ.hom x m).2.1
  rw [EntrywiseAnalyticAt.P.E, ← (K.bij.2 x m).2.2, Datum2.e2, sq]
  exact ((entrywiseSpecializes.one2 m i j).add m (Z i j)).add m ((consistentBlockSum.const m _).mul m (Z.mul m Z i j))
end
theorem exists_common_point [Fintype ι] (a : ι → μ.M) : ∃ y ∈ D.X, ∀ i, a i ∈ μ.O y := by
  choose b b1 b2 first_index_card_le_two_pow_T using fun i => (μ.hom _ EntrywiseAnalyticAt.P.base_point_mem_domain).2.2.1 (a i)
  obtain ⟨x, p, m, q, r⟩ := ((not_eventually.1 (mt ((μ.hom _ EntrywiseAnalyticAt.P.base_point_mem_domain).2.2.2 _ (prod_mem fun i (_ : i ∈ univ) => b1 i)).2.2.2.2.1
    (prod_ne_zero_iff.2 fun i _ => b2 i))).and_eventually (.and self_mem_nhdsWithin
      ((eventually_mem_local_ring EntrywiseAnalyticAt.P.base_point_mem_domain b1).and (eventually_mem_local_ring EntrywiseAnalyticAt.P.base_point_mem_domain first_index_card_le_two_pow_T)))).exists
  refine ⟨x, m, fun i => inv_mul_cancel_left₀ (b2 i) (a i) ▸ mul_mem (((μ.hom x m).2.2.2 _ (q i)).1 fun z => p ?_) (r i)⟩
  exact (consistentBlockSum.abelianProd m (fun i => ⟨q i, rfl⟩) univ).2.trans (prod_eq_zero (mem_univ i) z)
theorem eq_of_specializations {a a' : μ.M} (h : ∀ y ∈ D.X, a ∈ μ.O y → consistentBlockSum μ y a' (μ.val y a)) : a = a' :=
  let ⟨y, m, p⟩ := exists_common_point fun _ : Unit => a
  eq_of_eventually_same_value m (((eventually_mem_local_ring m p).and self_mem_nhdsWithin).mono fun x q => ⟨_, ⟨q.1 (), rfl⟩, h x q.2 (q.1 ())⟩)
theorem automorphism_unique_of_compatible {α : SquareMatrix D.n ℚ} {π π' : μ.M ≃ₐ[ℂ] μ.M} (p : μ.IsPullback2 α π) (p' : μ.IsPullback2 α π') (a : μ.M) : π a = π' a :=
  eq_of_specializations fun y m o => have o' := ((p' a).2 y m).1.2 (((p a).2 y m).1.1 o)
    ⟨o', (((p' a).2 y m).2 o').trans (((p a).2 y m).2 o).symm⟩
theorem row_invariant_of_fixed_coords {α : SquareMatrix D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M} (u : IsUnit (ratMatrixToComplex α).det) (p : μ.IsPullback2 α π) (h : ∀ b, π (c.t b) = c.t b)
    (w : List (Fin n)) (b : Fin n) : (π ∘ c.row w b) ᵥ* (ratMatrixToComplex α).map complexScalarMap = c.row w b := by
  have e : (pull c u p).δ = c.δ := funext fun j => Derivation.ext fun a => by
    rw [derivation_expand_in_frame c]
    simp [fun i => (congrArg ((pull c u p).δ j) (h i)).symm.trans ((pull c u p).dt j i)]
  rw [← pull_row_eq c u p]
  exact funext fun k => by rw [FiniteCoords.row, e]; exact congrArg (fun z => w.foldr _ (μ.ξ _ z)) (h b)
theorem realized_jet_row_eq {A : Type} [CommRing A] {P : isChartPlace A N n} {φ : A →+* μ.M} {𝓔} (h : Real c P φ 𝓔) (w : List (Fin n)) (b : Fin n) :
    (φ ∘ P.jets w b) ᵥ* 𝓔 = c.row w b := by
  induction w with
  | nil => exact (h.co b).2.2.1
  | cons i w ih =>
    refine Eq.trans ?_ ((derivation_vecMul ((c.δ i).restrictScalars ℤ) _ 𝓔).symm.trans (congrArg (c.δ i ∘ ·) ih))
    rw [show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (h.co i).2.2.2, ← vecMul_vecMul, ← add_vecMul]
    exact congrArg (· ᵥ* 𝓔) (funext fun k => (map_add φ _ _).trans (congrArg₂ _ ((h.co i).2.1 _) (φ.map_vecMul _ _ k)))
theorem exists_right_inverse_of_full_rank {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} (h : E.rank = N) : ∃ X : Matrix (Fin m) (Fin N) F, E * X = 1 := by
  obtain ⟨g, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun F).symm))
  exact ⟨LinearMap.toMatrix' g, ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e x⟩
theorem rank_eq_of_right_inverse {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (h : E * X = 1) : E.rank = N :=
  le_antisymm (rank_le_height E) ((show N = (E * X).rank by rw [h, rank_one, Fintype.card_fin]).trans_le (rank_mul_le_left _ _))

theorem hPoint4 (idealUnit : PureShimura2.N.domainAutomorphismProperties) (aevalTower_aeval_scaled : DerivationFromBoundedRelations) (r : c.weightedSimplex y) {z : Vec2 D.n ℂ} (h0 : ∀ b, (μ.val y ∘ c.row [] b) ⬝ᵥ z = 0)
    (h1 : ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ z = if i = b then -1 else 0) : ∃ p, D.complexAdjoint y *ᵥ p = I • p ∧ ad D.L ℂ (-p) ^ 3 = 0 ∧
      PureShimura2.N.isAutomorphismMatrix D (D.e2 (-p)) ∧ D.e2 (-p) *ᵥ (-I • permutationTags y) = -I • permutationTags y + p ∧ stripRegion D (z - (-I • permutationTags y + p)) := by
  obtain ⟨k, v⟩ := (aevalTower_aeval_scaled D K μ n c).2 y r
  have e := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain r.1) (z - -I • permutationTags y)
  have hAdjMulVecZero : D.complexAdjoint y *ᵥ permutationTags y = 0 := funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (ad_mul_vec_antisymm (permutationTags y) (permutationTags y)) k)
  have q := (k (z - -I • permutationTags y)).2.1.1 fun w b l => match w, l with
    | [], _ => by
      rw [dotProduct_sub, h0, dotProduct_smul, (k _).1.2 (by simp [FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.holoProj_mulVec_eq, hAdjMulVecZero]) [] b le_rfl, smul_zero, sub_zero]
    | [i], _ => by rw [dotProduct_sub, h1, dotProduct_smul, v]; split_ifs <;> simp
  generalize D.bracket2 y *ᵥ (z - -I • permutationTags y) = p at e q
  have e' : D.complexAdjoint y *ᵥ -p = I • -p := by rw [mulVec_neg, e, smul_neg]
  have hAdCubeZero : ad D.L ℂ (-p) ^ 3 = 0 := ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.cube_apply_eq_zero (E := (D.complexAdjoint y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ResidueVector (mem_periodPoints_of_mem_domain r.1)) (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.shift e') x
  have a : ad D.L ℂ (-p) *ᵥ (-I • permutationTags y) = p := by
    rw [mulVec_smul, ad_mul_vec_antisymm, show ad D.L ℂ (permutationTags y) *ᵥ -p = _ from e', neg_smul_neg, smul_smul, I_mul_I, neg_smul_neg, one_smul]
  refine ⟨p, e, hAdCubeZero, (idealUnit D).1 _ hAdCubeZero, ?_, by rwa [← sub_sub]⟩
  rw [Datum2.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a, ad_neg, neg_mulVec,
    show ad D.L ℂ p *ᵥ p = 0 from funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (ad_mul_vec_antisymm p p) k), neg_zero, smul_zero,
    add_zero]

variable {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {ψ : T.F →+* μ.M} (hIgnore : hasSplitHeight μ o m ψ) {x : T.X}
theorem iota_injective : Function.Injective T.ι := IsFractionRing.injective _ _
theorem ext_iota (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem homogeneous_algebraMap (c : AlgNumbers) : T.extendedDegree 0 (algebraMap AlgNumbers T.R c) := fun s x => by simp
theorem z_mem_invariants (i : m.κ) : m.z i ∈ T.fixedPoints m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem isUnit_det_group_matrix (g : T.G) : IsUnit (ratMatrixToComplex (o.mat g)).det := isUnit_det_of_right_inverse (B := ratMatrixToComplex (o.mat g⁻¹))
  ((Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans (by rw [← map_mul, mul_inv_cancel, map_one]; simp))
theorem invariant_of_val {g : T.G} {π} (p : encodedChartWitness g π) (h : g ∈ m.Γ) {a z} (v : Val m.Γ x a z) : π a = a := by
  obtain ⟨j, f, f1, f', f2, -, -, z0, e, -⟩ := v
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) e
  rw [map_mul, ext_iota, ext_iota, ← p] at this
  exact T.φ.injective (mul_right_cancel₀ ((map_ne_zero_iff _ iota_injective).2 fun z => z0 (by rw [z, map_zero]))
    (((congrArg (fun s => _ * T.ι s) (f2 _ (inv_mem h)).symm).trans this).trans ((congrArg _ (f1 _ (inv_mem h))).trans e.symm)))
theorem exists_value_frame_coord (a : complementDigitSum m n) (h : a.Support2 x) (b : Fin n) : ∃ z, Val m.Γ x (a.t b) z :=
  have z0 := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨_, 1, _, z_mem_invariants _, _, z_mem_invariants _, m.hOneLeZ2 _, m.hOneLeZ2 _, z0, by
    rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ iota_injective).2 fun z => z0 (by rw [z, map_zero]))], div_mul_cancel₀ _ z0⟩
include hIgnore
theorem automorphism_fixes_image (va : DiscreteValueAndLogHeightBounds) {g : T.G} (h : g ∈ m.Γ) {π} (p : μ.IsPullback2 (o.mat g) π) {a z} (v : Val m.Γ x a z) : π (ψ a) = ψ a := by
  obtain ⟨π₀, q, -⟩ := (va T).2.1 g
  obtain ⟨π', p1, p2⟩ := hIgnore.pull g π₀ q
  rw [automorphism_unique_of_compatible p p1, ← p2, invariant_of_val q h v]
variable {L : Subring T.F} (hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z)
include hL
theorem image_mem_local_ring (f : L) : ψ f ∈ μ.O (o.pr x) := let ⟨_, h⟩ := (hL _).1 f.2; ((hIgnore.val _ _ _).1 (val_bot4 h)).1
theorem inv_mem5 (va : DiscreteValueAndLogHeightBounds) (f : L) (h : μ.val (o.pr x) (ψ f) ≠ 0) : f.1⁻¹ ∈ L := by
  obtain ⟨L', ε, a, b⟩ := (va T).1 m.Γ x
  obtain ⟨z, v⟩ := (hL _).1 f.2
  obtain ⟨p, e⟩ := (a _ _).1 v
  exact (hL _).2 ⟨_, (a _ _).2 ⟨b ⟨_, p⟩ (e.trans_ne (((hIgnore.val _ _ _).1 (val_bot4 v)).2 ▸ h)), rfl⟩⟩
theorem exists_linear_relation2 [Fintype κ] (a : κ → μ.M) (h : ∀ j, a j ∈ μ.O (o.pr x) ∧ ∀ γ ∈ m.Γ, ∀ π, μ.IsPullback2 (o.mat γ) π → π (a j) = a j) :
    ∃ (k : ℕ) (z : Fin k → ℂ) (g : Fin k → L) (f : Fin k → κ → L), LinearIndependent AlgNumbers z ∧
      (∃ i, μ.val (o.pr x) (ψ (g i)) ≠ 0) ∧ ∀ j, a j * ∑ i, z i • ψ (g i) = ∑ i, z i • ψ (f i j) := by
  classical
  have hy : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
  have hSpanEqAdjoin : Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) = (Algebra.adjoin ℂ (L.map ψ : Set μ.M)).toSubmodule := by
    rw [Algebra.adjoin_eq_span, ← Set.ext hL]
    exact congrArg (fun s : Submonoid μ.M => Submodule.span ℂ (s : Set μ.M)) (Submonoid.closure_eq (L.map ψ).toSubmonoid).symm
  choose g g1 g2 hComp10 using fun j => hIgnore.inv x (a j) (h j).1 (h j).2
  have go : ∀ j, g j ∈ μ.O (o.pr x) := fun j => (Submodule.span_le (p := (μ.O _).toSubmodule)).2
    (by rintro _ ⟨f, p, rfl⟩; exact image_mem_local_ring hIgnore hL ⟨f, (hL f).2 p⟩) (g1 j)
  have s : ∀ j : Option κ, j.elim 1 a * ∏ i, g i ∈ Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) := fun j => by
    rw [hSpanEqAdjoin] at g1 hComp10 ⊢
    cases j with
    | none => exact Subalgebra.mul_mem _ (one_mem _) (Subalgebra.prod_mem _ fun i _ => g1 i)
    | some j =>
      rw [← mul_prod_erase _ _ (mem_univ j), ← mul_assoc]
      exact Subalgebra.mul_mem _ (hComp10 j) (Subalgebra.prod_mem _ fun i _ => g1 i)
  choose r cf v e using fun j => Submodule.mem_span_set'.1 (s j)
  choose f f1 f2 using fun j l => (v j l).2
  have hPreimageExists : ∀ q : AlgNumbers, ∃ f : L, ψ f = complexScalarMap q := fun q => by
    obtain ⟨f, p⟩ := (T.mem_const_range_iff _).2 ⟨0, algebraMap AlgNumbers _ q, algebraMap AlgNumbers _ 1, homogeneous_algebraMap _, homogeneous_algebraMap _, rfl⟩
    have : ∀ x, Val m.Γ x f q := fun x => ⟨0, _, fun g _ => (T.ρ g).commutes q, _, fun g _ => (T.ρ g).commutes 1, homogeneous_algebraMap _,
      homogeneous_algebraMap _, by simp, by simp [p], by simp⟩
    refine ⟨⟨f, (hL f).2 ⟨_, this x⟩⟩, (eq_of_specializations fun y p _ => ?_).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge p
    exact (consistentBlockSum.const (μ := μ) p _).2.symm ▸ (hIgnore.val _ _ _).1 (val_bot4 (this x))
  choose u hu using hPreimageExists
  let W := Submodule.span AlgNumbers (Set.range fun p : Σ j, Fin (r j) => cf p.1 p.2)
  have : Module.Finite AlgNumbers W := .span_of_finite _ (Set.finite_range _)
  let β := Module.finBasis AlgNumbers W
  have q : ∀ j, j.elim 1 a * ∏ i, g i = ∑ i, (β i).1 • ψ (∑ l, u (β.repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩ i) *
      ⟨f j l, (hL _).2 (f1 j l)⟩ : L) := fun j => by
    simp only [← e, AddSubmonoidClass.coe_finset_sum, Subring.coe_mul, map_sum, map_mul, hu, f2, smul_sum, ← Algebra.smul_def,
      smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_smul]
    refine congrArg (· • _) ((congrArg Subtype.val (β.sum_repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩)).symm.trans ?_)
    rw [AddSubmonoidClass.coe_finset_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨_, _, _, fun i j => _, β.linearIndependent.map' W.subtype W.ker_subtype, not_forall.1 fun z => ?_,
    fun j => (congrArg _ ((q none).symm.trans (one_mul _))).trans (q (some j))⟩
  refine prod_ne_zero_iff.2 (fun i _ => g2 i) ((consistentBlockSum.abelianProd hy (fun i => ⟨go i, rfl⟩) univ).2.symm.trans ?_)
  rw [← one_mul (∏ i, g i), show 1 * ∏ i, g i = _ from q none]
  simpa using (consistentBlockSum.sum2 hy (fun i => consistentBlockSum.smul hy (β i).1 ⟨image_mem_local_ring hIgnore hL _, z i⟩) univ).2

end PureShimura2.matrixSubring2.P
